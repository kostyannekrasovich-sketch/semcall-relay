import http from 'node:http';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { WebSocketServer } from 'ws';

const PORT = Number(process.env.PORT || 7860);
const REGION = process.env.SEMCALL_REGION || 'EU-Global';
const STORE_PATH = process.env.SEMCALL_STORE_PATH || path.join(process.env.TMPDIR || '/tmp', 'semcall_relay_store.json');
const MAX_QUEUE_PER_USER = 250;
const QUEUE_TTL_MS = 7 * 24 * 60 * 60 * 1000; // 7 days
const INACTIVE_TTL_MS = 7 * 24 * 60 * 60 * 1000; // 7 days: auto-prune abandoned groups & inactive profiles
const FCM_TOKEN_TTL_MS = 90 * 24 * 60 * 60 * 1000; // 90 days: keep push tokens for quiet contacts unless FCM says UNREGISTERED
const FCM_RESERVED_KEYS = new Set(['from', 'message_type', 'collapse_key', 'notification']);
const VOICE_FRAME_MAGIC = 0xA1;
const GROUP_VOICE_FRAME_MAGIC = 0xA2;
const VIDEO_FRAME_MAGIC = 0xA3;
const VOICE_HEADER_LEN = 17; // 1 byte magic + 16 bytes callId ASCII/hex
const MAX_VOICE_FRAME_BYTES = 1024;
const MAX_VIDEO_FRAME_BYTES = 28 * 1024; // JPEG E2EE relay frame cap (Egypt/Africa DPI bypass)
const MAX_VIDEO_PEER_BUFFER_BYTES = 128 * 1024; // drop video if peer WS is backed up to protect audio!
const AI_PROXY_RATE_LIMIT_PER_MIN = 25;
const WS_JSON_RATE_LIMIT_PER_MIN = 240;
const MAX_WS_PER_IP = 25;                       // stops socket flood while allowing home Wi-Fi / CG-NAT
const MAX_NEW_PROFILES_PER_IP_PER_HOUR = 8;     // limits fake account creation; existing profiles never blocked
const MAX_CHAT_CIPHERTEXT_LEN = 24 * 1024;      // blocks bloated messages from filling Firestore 750 KB doc
const MAX_CALL_STARTS_PER_MIN = 20;             // stops FCM call-wake spam while allowing normal redials
const MAX_INVITES_PER_MIN = 20;                 // stops friend_invite push spam
const SERVER_VERSION = '2.4.8';

// Optional server-side AI key so ZERO API keys ever need to be embedded inside SemCall.apk!
const SERVER_AI_API_KEY = String(process.env.GROQ_API_KEY || process.env.DEFAULT_AI_API_KEY || '').trim();

// --- E2EE voice notes relay (encrypted blobs only; server never sees keys) ---
const MEDIA_MAX_BYTES = 256 * 1024;                 // 2 min Opus 12 kbps ~ 190 KB + GCM
const MEDIA_TTL_MS = 7 * 24 * 60 * 60 * 1000;       // undelivered voice notes expire after 7 days
const MEDIA_TOTAL_CAP_BYTES = 150 * 1024 * 1024;    // hard cap of Firestore storage for voice notes (of 1 GB free)
const MEDIA_USER_HOURLY_COUNT = 60;
const MEDIA_USER_DAILY_BYTES = 20 * 1024 * 1024;
const MEDIA_CACHE_MAX_BYTES = 8 * 1024 * 1024;      // tiny RAM LRU so fresh notes skip Firestore reads
const MEDIA_INDEX_MAX = 2500;
const MEDIA_ID_RE = /^[a-f0-9]{16,32}$/;

// --- Admin panel ---
const ADMIN_PASSWORD_HASH = String(process.env.ADMIN_PASSWORD_HASH || '').trim(); // pbkdf2-sha256$iter$saltB64$hashB64
const ADMIN_USER_ID_ENV = String(process.env.ADMIN_USER_ID || '').trim();
const ADMIN_PWD_FP = ADMIN_PASSWORD_HASH
  ? crypto.createHash('sha256').update(ADMIN_PASSWORD_HASH, 'utf8').digest('hex').slice(0, 12)
  : '';
const ADMIN_SESSION_MS = 180 * 24 * 60 * 60 * 1000; // 180 days persisted, invalidated if password changes!
const ADMIN_MAX_FAILS = 5;
const ADMIN_LOCK_MS = 15 * 60 * 1000;
const RENDER_MONTHLY_LIMIT_BYTES = 100 * 1024 * 1024 * 1024;

const aiRateBuckets = new Map(); // ip -> { count, resetAt }
const ipRegBuckets = new Map();  // ip -> { count, resetAt }
const ipWsCounts = new Map();    // ip -> active WS connection count

function checkNewProfileRateLimit(ip) {
  if (!ip) return true;
  const now = Date.now();
  const bucket = ipRegBuckets.get(ip);
  if (!bucket || now > bucket.resetAt) {
    ipRegBuckets.set(ip, { count: 1, resetAt: now + 60 * 60 * 1000 });
    return true;
  }
  if (bucket.count >= MAX_NEW_PROFILES_PER_IP_PER_HOUR) return false;
  bucket.count++;
  return true;
}

function checkAiRateLimit(ip) {
  const now = Date.now();
  const bucket = aiRateBuckets.get(ip);
  if (!bucket || now > bucket.resetAt) {
    aiRateBuckets.set(ip, { count: 1, resetAt: now + 60_000 });
    return true;
  }
  if (bucket.count >= AI_PROXY_RATE_LIMIT_PER_MIN) return false;
  bucket.count++;
  return true;
}

const ALLOWED_AI_HOSTS = new Set([
  'api.groq.com',
  'openrouter.ai',
  'api.x.ai',
  'api.deepseek.com',
  'api.openai.com',
  'dashscope-intl.aliyuncs.com',
  'dashscope.aliyuncs.com',
  'generativelanguage.googleapis.com',
  'api.cerebras.ai',
  'api.together.xyz',
]);

// --- Zero-dependency Firebase Cloud Messaging (HTTP v1) + Cloud Firestore Persistence ---
let fcmServiceAccount = null;
let fcmAccessToken = null;
let fcmAccessTokenExp = 0;
let cloudStoreOk = false;
let cloudSaveInFlight = false;
let cloudSavePending = false;

function loadFcmServiceAccount() {
  try {
    const rawJson = process.env.FIREBASE_SERVICE_ACCOUNT_JSON;
    const rawB64 = process.env.FIREBASE_SERVICE_ACCOUNT_B64;
    const text = rawJson
      ? rawJson.trim()
      : rawB64
        ? Buffer.from(rawB64.trim(), 'base64').toString('utf8')
        : '';
    if (!text) return null;
    const parsed = JSON.parse(text);
    if (parsed?.client_email && parsed?.private_key && parsed?.project_id) {
      return {
        projectId: String(parsed.project_id),
        clientEmail: String(parsed.client_email),
        privateKey: String(parsed.private_key).replace(/\\n/g, '\n'),
      };
    }
  } catch (err) {
    console.error('FCM service account parse error:', err?.message);
  }
  return null;
}

fcmServiceAccount = loadFcmServiceAccount();

function base64UrlEncode(input) {
  const buf = Buffer.isBuffer(input) ? input : Buffer.from(String(input), 'utf8');
  return buf.toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
}

async function getFcmAccessToken() {
  if (!fcmServiceAccount) return null;
  const nowSec = Math.floor(Date.now() / 1000);
  if (fcmAccessToken && nowSec < fcmAccessTokenExp - 120) {
    return fcmAccessToken;
  }
  try {
    const header = base64UrlEncode(JSON.stringify({ alg: 'RS256', typ: 'JWT' }));
    const claims = base64UrlEncode(JSON.stringify({
      iss: fcmServiceAccount.clientEmail,
      scope: 'https://www.googleapis.com/auth/firebase.messaging https://www.googleapis.com/auth/datastore',
      aud: 'https://oauth2.googleapis.com/token',
      iat: nowSec,
      exp: nowSec + 3600,
    }));
    const signingInput = `${header}.${claims}`;
    const signer = crypto.createSign('RSA-SHA256');
    signer.update(signingInput);
    signer.end();
    const signature = base64UrlEncode(signer.sign(fcmServiceAccount.privateKey));
    const jwt = `${signingInput}.${signature}`;

    const resp = await fetch('https://oauth2.googleapis.com/token', {
      method: 'POST',
      headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: `grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Ajwt-bearer&assertion=${encodeURIComponent(jwt)}`,
    });
    if (!resp.ok) return null;
    const json = await resp.json();
    if (json?.access_token) {
      fcmAccessToken = json.access_token;
      fcmAccessTokenExp = nowSec + Number(json.expires_in || 3600);
      return fcmAccessToken;
    }
  } catch (err) {
    console.error('FCM OAuth2 error:', err?.message);
  }
  return null;
}

function firestoreDocUrl(docName) {
  return `https://firestore.googleapis.com/v1/projects/${fcmServiceAccount.projectId}/databases/(default)/documents/semcall_state/${docName}`;
}

async function fetchWithTimeout(url, options = {}, timeoutMs = 5000) {
  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(), timeoutMs);
  try {
    return await fetch(url, { ...options, signal: controller.signal });
  } finally {
    clearTimeout(timer);
  }
}

async function firestoreReadJsonDoc(docName, accessToken) {
  const resp = await fetchWithTimeout(firestoreDocUrl(docName), {
    method: 'GET',
    headers: { Authorization: `Bearer ${accessToken}` },
  }, 5000);
  if (resp.status === 404) return { exists: false, data: null };
  if (!resp.ok) throw new Error(`Firestore GET ${docName} HTTP ${resp.status}`);
  const doc = await resp.json();
  const rawStr = doc?.fields?.json?.stringValue;
  if (!rawStr) return { exists: true, data: null };
  return { exists: true, data: JSON.parse(rawStr) };
}

function firestoreMediaUrl(mediaId) {
  return `https://firestore.googleapis.com/v1/projects/${fcmServiceAccount.projectId}/databases/(default)/documents/semcall_media/${mediaId}`;
}

async function firestorePutMedia(mediaId, buf, owner, accessToken) {
  const resp = await fetchWithTimeout(firestoreMediaUrl(mediaId), {
    method: 'PATCH',
    headers: { Authorization: `Bearer ${accessToken}`, 'Content-Type': 'application/json' },
    body: JSON.stringify({
      fields: {
        data: { bytesValue: buf.toString('base64') },
        owner: { stringValue: owner },
        createdAt: { integerValue: String(Date.now()) },
      },
    }),
  }, 10000);
  if (!resp.ok) throw new Error(`Firestore media PUT HTTP ${resp.status}`);
}

async function firestoreGetMedia(mediaId, accessToken) {
  const resp = await fetchWithTimeout(firestoreMediaUrl(mediaId), {
    method: 'GET',
    headers: { Authorization: `Bearer ${accessToken}` },
  }, 10000);
  if (resp.status === 404) return null;
  if (!resp.ok) throw new Error(`Firestore media GET HTTP ${resp.status}`);
  const doc = await resp.json();
  const b64 = doc?.fields?.data?.bytesValue;
  return b64 ? Buffer.from(b64, 'base64') : null;
}

async function firestoreDeleteMedia(mediaId, accessToken) {
  const resp = await fetchWithTimeout(firestoreMediaUrl(mediaId), {
    method: 'DELETE',
    headers: { Authorization: `Bearer ${accessToken}` },
  }, 8000);
  if (!resp.ok && resp.status !== 404) throw new Error(`Firestore media DELETE HTTP ${resp.status}`);
}

async function firestoreWriteJsonDoc(docName, obj, accessToken) {
  const jsonStr = JSON.stringify(obj);
  if (Buffer.byteLength(jsonStr, 'utf8') > 750 * 1024) {
    throw new Error(`Firestore doc ${docName} exceeds 750 KB safety cap`);
  }
  const resp = await fetchWithTimeout(firestoreDocUrl(docName), {
    method: 'PATCH',
    headers: {
      Authorization: `Bearer ${accessToken}`,
      'Content-Type': 'application/json',
    },
    body: JSON.stringify({
      fields: {
        json: { stringValue: jsonStr },
        updatedAt: { integerValue: String(Date.now()) },
      },
    }),
  }, 6000);
  if (!resp.ok) throw new Error(`Firestore PATCH ${docName} HTTP ${resp.status}`);
}

function sanitizeFcmData(dataMap) {
  const clean = {};
  for (const [rawKey, v] of Object.entries(dataMap || {})) {
    if (v === undefined || v === null) continue;
    // CRITICAL: Google FCM HTTP v1 rejects reserved key "from" with HTTP 400 INVALID_ARGUMENT!
    const key = rawKey === 'from' ? 'senderId' : rawKey;
    const lower = key.toLowerCase();
    if (FCM_RESERVED_KEYS.has(lower) || lower.startsWith('google.') || lower.startsWith('gcm.')) {
      continue;
    }
    clean[key] = typeof v === 'string' ? v : JSON.stringify(v);
  }
  return clean;
}

function fitFcmDataPayload(cleanData, maxBytes) {
  if (Buffer.byteLength(JSON.stringify(cleanData), 'utf8') <= maxBytes) {
    return cleanData;
  }
  // Exceeds FCM limit (4096B token / 2048B topic): strip ciphertext/nonce and signal client to pull from queue
  const slim = { ...cleanData, truncated: '1' };
  delete slim.ciphertext;
  delete slim.nonce;
  delete slim.ephemeralPub;
  delete slim.ephemeralSig;
  return slim;
}

async function sendFcmPayload(messageBody, accessToken) {
  const url = `https://fcm.googleapis.com/v1/projects/${fcmServiceAccount.projectId}/messages:send`;
  const resp = await fetchWithTimeout(url, {
    method: 'POST',
    headers: {
      'Content-Type': 'application/json',
      Authorization: `Bearer ${accessToken}`,
    },
    body: JSON.stringify({ message: messageBody }),
  }, 6000);
  if (resp.ok) return { ok: true, invalidToken: false, status: resp.status };
  const txt = await resp.text().catch(() => '');
  const targetKind = messageBody.token ? 'token' : `topic:${messageBody.topic}`;
  console.error(`[FCM ERROR] status=${resp.status} target=${targetKind} event=${messageBody?.data?.event || '?'} body=${txt.slice(0, 400)}`);
  // ONLY delete a stored token on genuine unregistered/invalid-token errors, NEVER on generic payload INVALID_ARGUMENT!
  const isUnregistered = resp.status === 404 && txt.includes('UNREGISTERED');
  const isBadToken = resp.status === 400 && txt.toLowerCase().includes('registration token');
  return { ok: false, invalidToken: isUnregistered || isBadToken, status: resp.status, errorText: txt };
}

async function sendFcmDataPush(targetUserId, dataMap, ttlSec = 60) {
  if (!fcmServiceAccount) return false;
  if (bannedUsers.has(targetUserId)) return false;
  const accessToken = await getFcmAccessToken();
  if (!accessToken) return false;

  const cleanData = sanitizeFcmData(dataMap);
  const androidCfg = {
    priority: 'HIGH',
    ttl: `${ttlSec}s`,
  };

  try {
    const token = fcmTokens.get(targetUserId);
    if (token) {
      const tokenData = fitFcmDataPayload(cleanData, 3400);
      const res = await sendFcmPayload({ token, data: tokenData, android: androidCfg }, accessToken);
      if (res.ok) return true;
      if (res.invalidToken) {
        console.warn(`[FCM] Deleting unregistered token for user=${targetUserId}`);
        fcmTokens.delete(targetUserId);
        scheduleSave();
      }
    }
    // Topic fallback (limit 2048 bytes): delivers even if direct registration token was rotated
    const topicData = fitFcmDataPayload(cleanData, 1700);
    const topicRes = await sendFcmPayload({
      topic: `sc_u_${targetUserId}`,
      data: topicData,
      android: androidCfg,
    }, accessToken);
    return topicRes.ok;
  } catch (err) {
    console.error(`[FCM EXCEPTION] user=${targetUserId} event=${cleanData.event || '?'}:`, err?.message || err);
    return false;
  }
}

// --- Runtime state ---
const clients = new Map();          // userId -> { ws, userId, x25519Pub, ed25519Pub, displayName, countryCode, lastSeen }
const profiles = new Map();         // userId -> { userId, x25519Pub, ed25519Pub, displayName, countryCode, updatedAt }
const fcmTokens = new Map();        // userId -> fcmTokenString
const offlineQueue = new Map();     // userId -> Array<{ id, ts, payload }>
const activeCalls = new Map();      // callId16 -> { callId, a, b, accepted, createdAt, lastFrameAt }
const groups = new Map();           // groupId -> { groupId, name, adminId, members: [userId...], createdAt, updatedAt }
const activeGroupCalls = new Map(); // callId16 -> { callId, groupId, msgId, initiatorId, initiatorName, participants: Map(uid -> {userId, displayName, muted}), hadTwoOrMore, createdAt, lastFrameAt }
const CALL_RECONNECT_GRACE_MS = 25_000;
const RING_RECONNECT_GRACE_MS = 15_000;
const callDisconnectTimers = new Map();      // "${callId}:${userId}" -> Timeout
const groupCallDisconnectTimers = new Map(); // "${callId}:${userId}" -> Timeout
const pendingDeliveryPushTimers = new Map(); // "${targetUserId}:${msgId}" -> Timeout

// Voice notes: index is persisted (relay_media doc), blobs live in Firestore collection semcall_media
const mediaIndex = new Map();   // mediaId -> { owner, pending: [userId], groupId, size, createdAt }
const mediaCache = new Map();   // mediaId -> Buffer (insertion-ordered LRU, RAM only)
const mediaMemStore = new Map(); // mediaId -> Buffer (only when Firestore is not configured, e.g. local tests)
const mediaQuota = new Map();   // userId -> { hourStart, hourCount, dayStart, dayBytes }
let mediaCacheBytes = 0;
let mediaIndexDirty = false;

// Admin: bans, closed mode, per-device traffic usage (persisted in relay_admin doc)
const bannedUsers = new Map();    // userId -> { displayName, at }
const approvedUsers = new Set();  // used only when closedMode = true
const pendingDevices = new Map(); // userId -> { userId, displayName, countryCode, deviceModel, osVersion, appVersion, lastIp, at }
const adminSessions = new Map();  // token -> { userId, expiresAt }
const PUBLIC_SELF_URL = String(process.env.RENDER_EXTERNAL_URL || '').trim().replace(/\/+$/, '');
const SELF_PING_INTERVAL_MS = 10 * 60 * 1000;
let pingSchedule = {
  enabled: true,
  startHour: 10,     // 10:00 Novosibirsk (UTC+7)
  endHour: 3,        // 03:00 Novosibirsk (UTC+7)
  tzOffsetHours: 7,
};
let lastSelfPingAt = 0;
let lastSelfPingOk = false;

function clampHour(v, fallback) {
  const n = Math.floor(Number(v));
  if (!Number.isFinite(n)) return fallback;
  return ((n % 24) + 24) % 24;
}

function isInsidePingWindow(nowMs = Date.now(), sched = pingSchedule) {
  if (!sched || !sched.enabled) return false;
  const tz = Math.max(-12, Math.min(14, Math.floor(Number(sched.tzOffsetHours ?? 7))));
  const start = clampHour(sched.startHour, 10);
  const end = clampHour(sched.endHour, 3);
  if (start === end) return true; // 24/7
  const utcHour = new Date(nowMs).getUTCHours();
  const localHour = ((utcHour + tz) % 24 + 24) % 24;
  return start < end
    ? (localHour >= start && localHour < end)
    : (localHour >= start || localHour < end);
}
const usage = new Map();          // userId -> { mo, dy, call, chat, media, day }
const serverTraffic = { mo: '', outBytes: 0, inBytes: 0, dy: '', dayOut: 0 };
const adminFails = new Map();     // key (userId / ip) -> { count, until }
let closedMode = false;           // OFF by default per owner choice
let adminUserId = ADMIN_USER_ID_ENV;
let adminDirty = false;
let usageDirty = false;
let lastUsageSaveAt = Date.now();
let curMonth = '';
let curDay = '';

function refreshDateKeys(now = Date.now()) {
  const iso = new Date(now).toISOString();
  curMonth = iso.slice(0, 7);
  curDay = iso.slice(0, 10);
  if (serverTraffic.mo !== curMonth) {
    serverTraffic.mo = curMonth;
    serverTraffic.outBytes = 0;
    serverTraffic.inBytes = 0;
  }
  if (serverTraffic.dy !== curDay) {
    serverTraffic.dy = curDay;
    serverTraffic.dayOut = 0;
  }
}
refreshDateKeys();

/** Cheap O(1) traffic accounting per user; kind = 'call' | 'chat' | 'media'. */
function addUsage(userId, kind, bytes) {
  if (!userId || !bytes) return;
  let u = usage.get(userId);
  if (!u) {
    u = { mo: curMonth, dy: curDay, call: 0, chat: 0, media: 0, day: 0 };
    usage.set(userId, u);
  }
  if (u.mo !== curMonth) {
    u.mo = curMonth;
    u.call = 0;
    u.chat = 0;
    u.media = 0;
  }
  if (u.dy !== curDay) {
    u.dy = curDay;
    u.day = 0;
  }
  u[kind] = (u[kind] || 0) + bytes;
  u.day += bytes;
  usageDirty = true;
}

function addServerOut(bytes) {
  serverTraffic.outBytes += bytes;
  serverTraffic.dayOut += bytes;
}

function isAccessAllowed(userId) {
  if (!userId || bannedUsers.has(userId)) return false;
  if (!closedMode) return true;
  return userId === adminUserId || approvedUsers.has(userId);
}

function mediaCachePut(mediaId, buf) {
  if (mediaCache.has(mediaId)) return;
  mediaCache.set(mediaId, buf);
  mediaCacheBytes += buf.length;
  while (mediaCacheBytes > MEDIA_CACHE_MAX_BYTES && mediaCache.size > 0) {
    const [oldId, oldBuf] = mediaCache.entries().next().value;
    mediaCache.delete(oldId);
    mediaCacheBytes -= oldBuf.length;
  }
}

function mediaCacheDrop(mediaId) {
  const buf = mediaCache.get(mediaId);
  if (buf) {
    mediaCache.delete(mediaId);
    mediaCacheBytes -= buf.length;
  }
}

function mediaTotalBytes() {
  let total = 0;
  for (const m of mediaIndex.values()) total += m.size || 0;
  return total;
}

async function mediaStore(mediaId, buf, owner) {
  if (fcmServiceAccount) {
    const accessToken = await getFcmAccessToken();
    if (!accessToken) throw new Error('No Firestore token');
    await firestorePutMedia(mediaId, buf, owner, accessToken);
  } else {
    mediaMemStore.set(mediaId, buf);
  }
  mediaCachePut(mediaId, buf);
}

async function mediaLoad(mediaId) {
  const cached = mediaCache.get(mediaId);
  if (cached) {
    // refresh LRU position
    mediaCache.delete(mediaId);
    mediaCache.set(mediaId, cached);
    return cached;
  }
  const mem = mediaMemStore.get(mediaId);
  if (mem) return mem;
  if (!fcmServiceAccount) return null;
  const accessToken = await getFcmAccessToken();
  if (!accessToken) return null;
  const buf = await firestoreGetMedia(mediaId, accessToken);
  if (buf) mediaCachePut(mediaId, buf);
  return buf;
}

function mediaRemove(mediaId, reason = '') {
  const existed = mediaIndex.delete(mediaId);
  mediaCacheDrop(mediaId);
  mediaMemStore.delete(mediaId);
  if (existed) mediaIndexDirty = true;
  if (fcmServiceAccount) {
    getFcmAccessToken()
      .then((tok) => (tok ? firestoreDeleteMedia(mediaId, tok) : null))
      .catch((e) => console.error(`[MEDIA] delete ${mediaId} (${reason}) failed:`, e?.message));
  }
}

function checkMediaQuota(userId, size, now = Date.now()) {
  let q = mediaQuota.get(userId);
  if (!q) {
    q = { hourStart: now, hourCount: 0, dayStart: now, dayBytes: 0 };
    mediaQuota.set(userId, q);
  }
  if (now - q.hourStart > 60 * 60 * 1000) { q.hourStart = now; q.hourCount = 0; }
  if (now - q.dayStart > 24 * 60 * 60 * 1000) { q.dayStart = now; q.dayBytes = 0; }
  if (q.hourCount >= MEDIA_USER_HOURLY_COUNT) return 'Лимит: не более 60 голосовых в час';
  if (q.dayBytes + size > MEDIA_USER_DAILY_BYTES) return 'Лимит: не более 20 МБ голосовых в сутки';
  q.hourCount++;
  q.dayBytes += size;
  return '';
}

function makeRoomForMedia(size) {
  let total = mediaTotalBytes();
  if (total + size <= MEDIA_TOTAL_CAP_BYTES && mediaIndex.size < MEDIA_INDEX_MAX) return;
  const oldestFirst = Array.from(mediaIndex.entries()).sort((a, b) => (a[1].createdAt || 0) - (b[1].createdAt || 0));
  for (const [id, m] of oldestFirst) {
    if (total + size <= MEDIA_TOTAL_CAP_BYTES && mediaIndex.size < MEDIA_INDEX_MAX) break;
    total -= m.size || 0;
    mediaRemove(id, 'cap');
  }
}

function verifyUserSignature(userId, message, signatureB64) {
  const edPub = profiles.get(userId)?.ed25519Pub || clients.get(userId)?.ed25519Pub || '';
  if (!edPub || !signatureB64) return false;
  return verifyEd25519Signature(edPub, message, signatureB64);
}

function readRawBody(req, maxBytes) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on('data', (chunk) => {
      size += chunk.length;
      if (size > maxBytes) {
        reject(new Error('Body too large'));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => resolve(Buffer.concat(chunks)));
    req.on('error', reject);
  });
}

function sendHttpJson(res, status, obj) {
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(JSON.stringify(obj));
}

// --- Admin helpers ---
function verifyAdminPassword(password) {
  return new Promise((resolve) => {
    try {
      const parts = ADMIN_PASSWORD_HASH.split('$');
      if (parts.length !== 4 || parts[0] !== 'pbkdf2-sha256') return resolve(false);
      const iterations = Number(parts[1]);
      const salt = Buffer.from(parts[2], 'base64');
      const expected = Buffer.from(parts[3], 'base64');
      if (!iterations || iterations < 10000 || !salt.length || !expected.length) return resolve(false);
      crypto.pbkdf2(String(password || ''), salt, iterations, expected.length, 'sha256', (err, derived) => {
        if (err) return resolve(false);
        resolve(derived.length === expected.length && crypto.timingSafeEqual(derived, expected));
      });
    } catch {
      resolve(false);
    }
  });
}

function isAdminLocked(key, now = Date.now()) {
  const f = adminFails.get(key);
  return Boolean(f && f.count >= ADMIN_MAX_FAILS && now < f.until);
}

function registerAdminFail(key, now = Date.now()) {
  const f = adminFails.get(key);
  if (!f || now > f.until) {
    adminFails.set(key, { count: 1, until: now + ADMIN_LOCK_MS });
  } else {
    f.count++;
  }
}

/** Bans a user: closes the socket, ends calls, drops queues/media. Data is restored only by unban. */
function banUser(userId) {
  if (!userId || userId === adminUserId) return false;
  const prof = profiles.get(userId) || pendingDevices.get(userId);
  bannedUsers.set(userId, { displayName: prof?.displayName || 'Устройство', at: Date.now() });
  approvedUsers.delete(userId);
  pendingDevices.delete(userId);
  offlineQueue.delete(userId);
  for (const [cid, session] of Array.from(activeCalls.entries())) {
    if (session.a !== userId && session.b !== userId) continue;
    const peerId = session.a === userId ? session.b : session.a;
    clearAllTimersForCall(cid);
    activeCalls.delete(cid);
    enqueueOrDeliver(peerId, { type: 'call_hangup', callId: cid, from: userId, reason: 'peer_disconnected', ts: Date.now() }, false);
  }
  for (const gc of Array.from(activeGroupCalls.values())) {
    if (gc.participants.has(userId)) removeUserFromGroupCall(gc, userId);
  }
  for (const [mid, m] of Array.from(mediaIndex.entries())) {
    if (m.owner === userId) {
      mediaRemove(mid, 'ban');
    } else if (m.pending.includes(userId)) {
      m.pending = m.pending.filter((p) => p !== userId);
      mediaIndexDirty = true;
      if (m.pending.length === 0) mediaRemove(mid, 'ban');
    }
  }
  const live = clients.get(userId);
  if (live) {
    sendJson(live.ws, { type: 'auth_error', code: 'BANNED', error: 'Доступ закрыт администратором' });
    try { live.ws.close(4010, 'Banned'); } catch {}
  }
  adminDirty = true;
  scheduleSave();
  return true;
}

function isPrivateOrLocalIp(ip) {
  if (!ip) return true;
  const low = ip.toLowerCase();
  return (
    low === '::1' ||
    low.startsWith('127.') ||
    low.startsWith('10.') ||
    low.startsWith('192.168.') ||
    /^172\.(1[6-9]|2\d|3[01])\./.test(low) ||
    low.startsWith('fc') ||
    low.startsWith('fd') ||
    low.startsWith('fe80:')
  );
}

function getClientIp(req) {
  const directProxyIp = String(
    req?.headers?.['cf-connecting-ip'] ||
    req?.headers?.['true-client-ip'] ||
    req?.headers?.['x-render-client-ip'] ||
    ''
  ).trim().replace(/^::ffff:/, '').slice(0, 64);
  if (directProxyIp) return directProxyIp;

  const xff = String(req?.headers?.['x-forwarded-for'] || '');
  if (xff) {
    const entries = xff.split(',').map((s) => s.trim().replace(/^::ffff:/, '')).filter(Boolean);
    for (let i = entries.length - 1; i >= 0; i--) {
      if (!isPrivateOrLocalIp(entries[i])) return entries[i].slice(0, 64);
    }
    if (entries.length > 0) return entries[entries.length - 1].slice(0, 64);
  }
  return String(req?.socket?.remoteAddress || '').trim().replace(/^::ffff:/, '').slice(0, 64);
}

function hashAdminToken(raw) {
  return 'h:' + crypto.createHash('sha256').update(String(raw || ''), 'utf8').digest('hex');
}

function isKnownRecipient(uid) {
  return Boolean(uid && (profiles.has(uid) || clients.has(uid) || fcmTokens.has(uid)));
}

function createAdminSession(userId) {
  const token = crypto.randomBytes(24).toString('hex');
  adminSessions.set(hashAdminToken(token), { userId, expiresAt: Date.now() + ADMIN_SESSION_MS, pwdFp: ADMIN_PWD_FP });
  // Keep at most 10 active admin sessions
  if (adminSessions.size > 10) {
    const oldestKey = adminSessions.keys().next().value;
    if (oldestKey) adminSessions.delete(oldestKey);
  }
  adminDirty = true;
  scheduleSave();
  return token;
}

function isValidAdminSession(req) {
  const tok = String(req.headers['x-admin-token'] || '').trim();
  if (!tok) return false;
  const key = hashAdminToken(tok);
  const s = adminSessions.get(key);
  if (!s) return false;
  if (Date.now() > s.expiresAt || (ADMIN_PWD_FP && s.pwdFp !== ADMIN_PWD_FP)) {
    adminSessions.delete(key);
    adminDirty = true;
    scheduleSave();
    return false;
  }
  return s.userId === adminUserId;
}

function buildAdminStats() {
  const now = Date.now();
  refreshDateKeys(now);
  const ids = new Set([...profiles.keys(), ...bannedUsers.keys()]);
  const devices = [];
  for (const uid of ids) {
    const prof = profiles.get(uid) || {};
    const live = clients.get(uid);
    const u = usage.get(uid);
    const sameMonth = u && u.mo === curMonth;
    const call = sameMonth ? u.call : 0;
    const chat = sameMonth ? u.chat : 0;
    const media = sameMonth ? u.media : 0;
    devices.push({
      userId: uid,
      displayName: prof.displayName || bannedUsers.get(uid)?.displayName || 'Устройство',
      countryCode: prof.countryCode || '',
      deviceModel: prof.deviceModel || '',
      osVersion: prof.osVersion || '',
      appVersion: prof.appVersion || '',
      lastIp: live?.lastIp || prof.lastIp || '',
      online: Boolean(live && live.ws.readyState === 1),
      lastSeenAt: live ? now : Number(prof.updatedAt || 0),
      banned: bannedUsers.has(uid),
      approved: !closedMode || uid === adminUserId || approvedUsers.has(uid),
      isAdmin: uid === adminUserId,
      monthBytes: call + chat + media,
      callBytes: call,
      chatBytes: chat,
      mediaBytes: media,
      todayBytes: u && u.dy === curDay ? u.day : 0,
    });
  }
  devices.sort((a, b) => (b.online - a.online) || (b.monthBytes - a.monthBytes));
  return {
    ok: true,
    type: 'admin_stats',
    server: {
      version: SERVER_VERSION,
      region: REGION,
      uptimeSec: Math.floor(process.uptime()),
      month: curMonth,
      monthOutBytes: serverTraffic.outBytes,
      monthInBytes: serverTraffic.inBytes,
      todayOutBytes: serverTraffic.dayOut,
      monthlyLimitBytes: RENDER_MONTHLY_LIMIT_BYTES,
      onlineUsers: clients.size,
      devicesTotal: profiles.size,
      groups: groups.size,
      activeCalls: activeCalls.size,
      activeGroupCalls: activeGroupCalls.size,
      mediaCount: mediaIndex.size,
      mediaBytes: mediaTotalBytes(),
      mediaCapBytes: MEDIA_TOTAL_CAP_BYTES,
      fcmConfigured: Boolean(fcmServiceAccount),
      cloudStoreOk,
      closedMode,
      pingSchedule: {
        enabled: Boolean(pingSchedule.enabled),
        startHour: clampHour(pingSchedule.startHour, 10),
        endHour: clampHour(pingSchedule.endHour, 3),
        tzOffsetHours: Math.max(-12, Math.min(14, Math.floor(Number(pingSchedule.tzOffsetHours ?? 7)))),
        inWindowNow: isInsidePingWindow(now, pingSchedule),
        lastPingAt: lastSelfPingAt,
        lastPingOk: lastSelfPingOk,
        hasPublicUrl: Boolean(PUBLIC_SELF_URL),
      },
    },
    devices: devices.slice(0, 300),
    pending: Array.from(pendingDevices.values()).sort((a, b) => b.at - a.at).slice(0, 50),
    ts: now,
  };
}

function cancelPendingDeliveryPush(targetUserId, msgId) {
  if (!targetUserId || !msgId) return;
  const key = `${targetUserId}:${msgId}`;
  const t = pendingDeliveryPushTimers.get(key);
  if (t) {
    clearTimeout(t);
    pendingDeliveryPushTimers.delete(key);
  }
}

function scheduleFallbackFcmPush(targetUserId, msgId, fcmData, ttlSec = 86400, delayMs = 3500) {
  const key = `${targetUserId}:${msgId}`;
  cancelPendingDeliveryPush(targetUserId, msgId);
  const t = setTimeout(() => {
    pendingDeliveryPushTimers.delete(key);
    // Still unacked in offlineQueue -> socket was likely half-open / sleeping; fire FCM push now!
    const q = offlineQueue.get(targetUserId) || [];
    const stillWaiting = q.some((item) => item?.payload?.msgId === msgId);
    if (stillWaiting) {
      sendFcmDataPush(targetUserId, fcmData, ttlSec).catch((err) => {
        console.error('[FCM fallback error]:', err?.message || err);
      });
    }
  }, delayMs);
  pendingDeliveryPushTimers.set(key, t);
}

function clearAllTimersForCall(callId) {
  const prefix = `${callId}:`;
  for (const [k, t] of callDisconnectTimers.entries()) {
    if (k.startsWith(prefix)) {
      clearTimeout(t);
      callDisconnectTimers.delete(k);
    }
  }
}

function clearGroupCallTimer(callId, userId) {
  const key = `${callId}:${userId}`;
  const t = groupCallDisconnectTimers.get(key);
  if (t) {
    clearTimeout(t);
    groupCallDisconnectTimers.delete(key);
  }
}

function clearAllTimersForGroupCall(callId) {
  const prefix = `${callId}:`;
  for (const [k, t] of groupCallDisconnectTimers.entries()) {
    if (k.startsWith(prefix)) {
      clearTimeout(t);
      groupCallDisconnectTimers.delete(k);
    }
  }
}

function resumeCallsForUser(userId, ws) {
  const suffix = `:${userId}`;
  for (const [k, t] of callDisconnectTimers.entries()) {
    if (k.endsWith(suffix)) {
      clearTimeout(t);
      callDisconnectTimers.delete(k);
    }
  }
  const now = Date.now();
  for (const [cid, session] of activeCalls.entries()) {
    if (session.a === userId || session.b === userId) {
      session.lastFrameAt = now;
      const peerId = session.a === userId ? session.b : session.a;
      const peerReconnecting = callDisconnectTimers.has(`${cid}:${peerId}`);
      sendJson(ws, { type: 'call_resumed', callId: cid, peerReconnecting, ts: now });
      const peer = clients.get(peerId);
      if (peer && peer.ws.readyState === 1) {
        sendJson(peer.ws, { type: 'call_resumed', callId: cid, from: userId, peerReconnecting: false, ts: now });
      }
    }
  }
  for (const [k, t] of groupCallDisconnectTimers.entries()) {
    if (k.endsWith(suffix)) {
      clearTimeout(t);
      groupCallDisconnectTimers.delete(k);
    }
  }
}

function applyStoreData(raw) {
  if (!raw || typeof raw !== 'object') return;
  if (Array.isArray(raw.profiles)) {
    for (const p of raw.profiles) {
      if (p?.userId) {
        const prev = profiles.get(p.userId);
        if (!prev || (p.updatedAt || 0) >= (prev.updatedAt || 0)) {
          profiles.set(p.userId, p);
        }
      }
    }
  }
  if (raw.fcmTokens && typeof raw.fcmTokens === 'object') {
    for (const [uid, tok] of Object.entries(raw.fcmTokens)) {
      if (uid && typeof tok === 'string' && tok.length > 10) fcmTokens.set(uid, tok);
    }
  }
  if (Array.isArray(raw.groups)) {
    for (const g of raw.groups) {
      if (g?.groupId && Array.isArray(g.members)) {
        const prev = groups.get(g.groupId);
        if (!prev || (g.updatedAt || 0) >= (prev.updatedAt || 0)) {
          groups.set(g.groupId, g);
        }
      }
    }
  }
  const now = Date.now();
  if (raw.offlineQueue && typeof raw.offlineQueue === 'object') {
    for (const [uid, items] of Object.entries(raw.offlineQueue)) {
      if (!Array.isArray(items)) continue;
      const existing = offlineQueue.get(uid) || [];
      const seenIds = new Set(existing.map((it) => it?.id).filter(Boolean));
      const merged = [...existing];
      for (const item of items) {
        if (!item || now - (item.ts || 0) >= QUEUE_TTL_MS) continue;
        if (item.id && seenIds.has(item.id)) continue;
        if (item.id) seenIds.add(item.id);
        merged.push(item);
      }
      merged.sort((a, b) => (a.ts || 0) - (b.ts || 0));
      if (merged.length > 0) offlineQueue.set(uid, merged.slice(-MAX_QUEUE_PER_USER));
    }
  }
  if (raw.mediaIndex && typeof raw.mediaIndex === 'object') {
    for (const [mid, m] of Object.entries(raw.mediaIndex)) {
      if (MEDIA_ID_RE.test(mid) && m && Array.isArray(m.pending) && now - (m.createdAt || 0) < MEDIA_TTL_MS) {
        if (!mediaIndex.has(mid)) mediaIndex.set(mid, m);
      }
    }
  }
  if (raw.admin && typeof raw.admin === 'object') {
    const a = raw.admin;
    if (typeof a.closedMode === 'boolean') closedMode = a.closedMode;
    if (a.bannedUsers && typeof a.bannedUsers === 'object') {
      for (const [uid, info] of Object.entries(a.bannedUsers)) {
        if (uid) bannedUsers.set(uid, info || { displayName: 'Устройство', at: now });
      }
    }
    if (Array.isArray(a.approvedUsers)) {
      for (const uid of a.approvedUsers) if (uid) approvedUsers.add(String(uid));
    }
    if (Array.isArray(a.pendingDevices)) {
      for (const d of a.pendingDevices) if (d?.userId) pendingDevices.set(d.userId, d);
    }
    if (a.serverTraffic && typeof a.serverTraffic === 'object') {
      if (a.serverTraffic.mo === curMonth) {
        serverTraffic.outBytes = Math.max(serverTraffic.outBytes, Number(a.serverTraffic.outBytes || 0));
        serverTraffic.inBytes = Math.max(serverTraffic.inBytes, Number(a.serverTraffic.inBytes || 0));
      }
      if (a.serverTraffic.dy === curDay) {
        serverTraffic.dayOut = Math.max(serverTraffic.dayOut, Number(a.serverTraffic.dayOut || 0));
      }
    }
    if (a.usage && typeof a.usage === 'object') {
      for (const [uid, u] of Object.entries(a.usage)) {
        if (uid && u && typeof u === 'object') usage.set(uid, u);
      }
    }
    if (a.pingSchedule && typeof a.pingSchedule === 'object') {
      pingSchedule = {
        enabled: Boolean(a.pingSchedule.enabled),
        startHour: clampHour(a.pingSchedule.startHour, 10),
        endHour: clampHour(a.pingSchedule.endHour, 3),
        tzOffsetHours: Math.max(-12, Math.min(14, Math.floor(Number(a.pingSchedule.tzOffsetHours ?? 7)))),
      };
    }
    if (a.adminSessions && typeof a.adminSessions === 'object') {
      for (const [tok, s] of Object.entries(a.adminSessions)) {
        if (tok && s && s.userId && Number(s.expiresAt || 0) > now && (!ADMIN_PWD_FP || s.pwdFp === ADMIN_PWD_FP)) {
          if (tok.startsWith('h:')) {
            adminSessions.set(tok, s);
          } else {
            // Seamlessly migrate legacy plaintext session tokens to SHA-256 hash without logging owner out
            adminSessions.set(hashAdminToken(tok), s);
            adminDirty = true;
          }
        }
      }
    }
  }
}

function touchProfile(userId) {
  const prof = profiles.get(userId);
  if (prof) prof.updatedAt = Date.now();
}

function touchGroup(group) {
  if (group) group.updatedAt = Date.now();
}

/**
 * Auto-prunes abandoned accounts & groups inactive for > INACTIVE_TTL_MS (7 days).
 * Also expires undelivered voice note blobs > MEDIA_TTL_MS (7 days).
 * Safe for returning friends: devices keep E2EE keys locally and automatically
 * re-register profile/FCM and sync groups on next open.
 */
function pruneInactiveEntities(now = Date.now()) {
  let prunedAccounts = 0;
  let prunedGroups = 0;
  let prunedMedia = 0;

  // 0. Expire old undelivered voice notes (> 7 days)
  for (const [mid, m] of Array.from(mediaIndex.entries())) {
    if (!m || m.pending.length === 0 || now - Number(m.createdAt || 0) > MEDIA_TTL_MS) {
      mediaRemove(mid, 'ttl');
      prunedMedia++;
    }
  }
  for (const [uid, q] of mediaQuota.entries()) {
    if (now - q.dayStart > 2 * 24 * 60 * 60 * 1000) mediaQuota.delete(uid);
  }
  for (const [tok, s] of adminSessions.entries()) {
    if (now > s.expiresAt) adminSessions.delete(tok);
  }
  for (const [k, f] of adminFails.entries()) {
    if (now > f.until) adminFails.delete(k);
  }

  // 1. Prune inactive offline accounts (> 7 days since last activity & no pending offline queue)
  for (const [uid, prof] of Array.from(profiles.entries())) {
    if (clients.has(uid)) continue;
    if (uid === adminUserId || bannedUsers.has(uid)) continue;
    const lastActive = Number(prof?.updatedAt || 0);
    if (lastActive <= 0 || now - lastActive <= INACTIVE_TTL_MS) continue;
    if (offlineQueue.has(uid)) continue;

    profiles.delete(uid);
    // Keep FCM tokens longer (90 days) so quiet relatives still receive push notifications!
    if (now - lastActive > FCM_TOKEN_TTL_MS) {
      fcmTokens.delete(uid);
    }
    prunedAccounts++;

    // Remove pruned user from any groups they left abandoned
    for (const [gid, g] of Array.from(groups.entries())) {
      if (!g.members.includes(uid)) continue;
      g.members = g.members.filter((m) => m !== uid);
      if (g.members.length === 0) {
        if (!findActiveCallForGroup(gid)) {
          groups.delete(gid);
          prunedGroups++;
        }
      } else if (g.adminId === uid) {
        g.adminId = g.members[0];
      }
    }
  }

  // 2. Prune groups inactive for > 7 days (zero messages/edits/calls)
  for (const [gid, g] of Array.from(groups.entries())) {
    if (findActiveCallForGroup(gid)) continue;
    const lastActive = Number(g.updatedAt || g.createdAt || 0);
    if (g.members.length === 0 || (lastActive > 0 && now - lastActive > INACTIVE_TTL_MS)) {
      groups.delete(gid);
      prunedGroups++;
    }
  }

  if (prunedAccounts > 0 || prunedGroups > 0 || prunedMedia > 0) {
    console.log(`Auto-pruned (>7d): accounts=${prunedAccounts}, groups=${prunedGroups}, media=${prunedMedia}`);
    scheduleSave();
  }
  return { prunedAccounts, prunedGroups, prunedMedia };
}

function loadStore() {
  try {
    if (!fs.existsSync(STORE_PATH)) return;
    const raw = JSON.parse(fs.readFileSync(STORE_PATH, 'utf8'));
    applyStoreData(raw);
  } catch {
    // Ignore corrupt store on fresh start
  }
}

async function loadCloudStore() {
  if (!fcmServiceAccount) return;
  try {
    const accessToken = await getFcmAccessToken();
    if (!accessToken) {
      cloudStoreOk = false;
      return;
    }
    const coreRes = await firestoreReadJsonDoc('relay_core', accessToken);
    if (coreRes.data) applyStoreData(coreRes.data);
    const queueRes = await firestoreReadJsonDoc('relay_queue', accessToken);
    if (queueRes.data) applyStoreData(queueRes.data);
    const mediaRes = await firestoreReadJsonDoc('relay_media', accessToken);
    if (mediaRes.data) applyStoreData({ mediaIndex: mediaRes.data.mediaIndex });
    const adminRes = await firestoreReadJsonDoc('relay_admin', accessToken);
    if (adminRes.data) applyStoreData({ admin: adminRes.data });
    cloudStoreOk = true;
    console.log(`Cloud Firestore loaded: profiles=${profiles.size}, fcmTokens=${fcmTokens.size}, groups=${groups.size}, queuedUsers=${offlineQueue.size}, media=${mediaIndex.size}, banned=${bannedUsers.size}`);
  } catch (err) {
    cloudStoreOk = false;
    console.error('Cloud Firestore load warning:', err?.message);
  }
}

async function saveCloudStore() {
  if (!fcmServiceAccount) return;
  if (cloudSaveInFlight) {
    cloudSavePending = true;
    return;
  }
  cloudSaveInFlight = true;
  try {
    const accessToken = await getFcmAccessToken();
    if (!accessToken) {
      cloudStoreOk = false;
      return;
    }
    const now = Date.now();
    const coreObj = {
      profiles: Array.from(profiles.values()).slice(-2000),
      fcmTokens: Object.fromEntries(fcmTokens.entries()),
      groups: Array.from(groups.values()).slice(-500),
    };
    const prunedQueue = {};
    for (const [uid, items] of offlineQueue.entries()) {
      const fresh = items.filter((item) => item && now - (item.ts || 0) < QUEUE_TTL_MS).slice(-100);
      if (fresh.length > 0) prunedQueue[uid] = fresh;
    }
    // Safety cap: keep relay_queue well below Firestore's 750 KB write limit
    while (Buffer.byteLength(JSON.stringify({ offlineQueue: prunedQueue }), 'utf8') > 650 * 1024) {
      let largestUid = '';
      let largestLen = 0;
      for (const [uid, arr] of Object.entries(prunedQueue)) {
        if (arr.length > largestLen) {
          largestLen = arr.length;
          largestUid = uid;
        }
      }
      if (!largestUid) break;
      prunedQueue[largestUid].shift();
      if (prunedQueue[largestUid].length === 0) {
        delete prunedQueue[largestUid];
      }
    }
    await firestoreWriteJsonDoc('relay_core', coreObj, accessToken);
    await firestoreWriteJsonDoc('relay_queue', { offlineQueue: prunedQueue }, accessToken);
    if (mediaIndexDirty) {
      mediaIndexDirty = false;
      try {
        await firestoreWriteJsonDoc('relay_media', { mediaIndex: Object.fromEntries(mediaIndex.entries()) }, accessToken);
      } catch (e) {
        mediaIndexDirty = true;
        throw e;
      }
    }
    if (adminDirty || (usageDirty && now - lastUsageSaveAt > 60_000)) {
      const prevAdminDirty = adminDirty;
      const prevUsageDirty = usageDirty;
      adminDirty = false;
      usageDirty = false;
      lastUsageSaveAt = now;
      try {
        await firestoreWriteJsonDoc('relay_admin', {
          closedMode,
          bannedUsers: Object.fromEntries(bannedUsers.entries()),
          approvedUsers: Array.from(approvedUsers).slice(-500),
          pendingDevices: Array.from(pendingDevices.values()).slice(-100),
          adminSessions: Object.fromEntries(Array.from(adminSessions.entries()).slice(-10)),
          serverTraffic,
          usage: Object.fromEntries(Array.from(usage.entries()).slice(-500)),
          pingSchedule,
        }, accessToken);
      } catch (e) {
        adminDirty = prevAdminDirty || adminDirty;
        usageDirty = prevUsageDirty || usageDirty;
        throw e;
      }
    }
    cloudStoreOk = true;
  } catch (err) {
    cloudStoreOk = false;
    console.error('Cloud Firestore save warning:', err?.message);
  } finally {
    cloudSaveInFlight = false;
    if (cloudSavePending) {
      cloudSavePending = false;
      scheduleSave();
    }
  }
}

let saveTimer = null;
function scheduleSave() {
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    try {
      const data = {
        profiles: Array.from(profiles.values()).slice(-2000),
        fcmTokens: Object.fromEntries(fcmTokens.entries()),
        groups: Array.from(groups.values()).slice(-500),
        offlineQueue: Object.fromEntries(offlineQueue.entries()),
        mediaIndex: Object.fromEntries(mediaIndex.entries()),
        admin: {
          closedMode,
          bannedUsers: Object.fromEntries(bannedUsers.entries()),
          approvedUsers: Array.from(approvedUsers).slice(-500),
          pendingDevices: Array.from(pendingDevices.values()).slice(-100),
          adminSessions: Object.fromEntries(Array.from(adminSessions.entries()).slice(-10)),
          serverTraffic,
          usage: Object.fromEntries(Array.from(usage.entries()).slice(-500)),
          pingSchedule,
        },
      };
      fs.writeFileSync(STORE_PATH, JSON.stringify(data), 'utf8');
    } catch {
      // Ephemeral container filesystem may restrict writes; Cloud Firestore still persists
    }
    saveCloudStore().catch(() => {});
  }, 2500);
}

function computeExpectedUserId(x25519PubB64, ed25519PubB64) {
  return crypto
    .createHash('sha256')
    .update(`${x25519PubB64}:${ed25519PubB64}`, 'utf8')
    .digest('hex')
    .slice(0, 16);
}

function verifyEd25519Signature(ed25519PubB64, messageStr, signatureB64) {
  try {
    const rawPub = Buffer.from(ed25519PubB64, 'base64');
    let keyObject;
    if (rawPub.length === 32) {
      const spkiPrefix = Buffer.from('302a300506032b6570032100', 'hex');
      keyObject = crypto.createPublicKey({
        key: Buffer.concat([spkiPrefix, rawPub]),
        format: 'der',
        type: 'spki',
      });
    } else {
      keyObject = crypto.createPublicKey({
        key: rawPub,
        format: 'der',
        type: 'spki',
      });
    }
    const sigBuf = Buffer.from(signatureB64, 'base64');
    return crypto.verify(null, Buffer.from(messageStr, 'utf8'), keyObject, sigBuf);
  } catch {
    return false;
  }
}

function sendJson(ws, obj) {
  if (ws && ws.readyState === 1) {
    const str = JSON.stringify(obj);
    ws.send(str);
    const bytes = Buffer.byteLength(str, 'utf8');
    addServerOut(bytes);
    if (ws.semcallUserId) addUsage(ws.semcallUserId, 'chat', bytes);
    return true;
  }
  return false;
}

function enqueueOrDeliver(targetUserId, eventObj, queueable = true) {
  const peer = clients.get(targetUserId);
  if (peer && sendJson(peer.ws, eventObj)) {
    return { deliveredOnline: true };
  }
  if (!queueable) return { deliveredOnline: false };
  const q = offlineQueue.get(targetUserId) || [];
  // Deduplicate queued messages by msgId (and type) so outbox retries never duplicate notifications
  if (eventObj.msgId) {
    const existing = q.find((item) =>
      item?.payload?.msgId === eventObj.msgId && item?.payload?.type === eventObj.type
    );
    if (existing) {
      return { deliveredOnline: false, queueId: existing.id, alreadyQueued: true };
    }
  }
  const queueId = eventObj.queueId || crypto.randomBytes(8).toString('hex');
  const wrapped = { ...eventObj, queueId };
  q.push({ id: queueId, ts: Date.now(), payload: wrapped });
  if (q.length > MAX_QUEUE_PER_USER) {
    q.splice(0, q.length - MAX_QUEUE_PER_USER);
  }
  offlineQueue.set(targetUserId, q);
  scheduleSave();
  return { deliveredOnline: false, queueId, alreadyQueued: false };
}

function flushOfflineQueue(userId, ws) {
  const q = offlineQueue.get(userId);
  if (!q || q.length === 0) return;
  const now = Date.now();
  const valid = q.filter((item) => now - item.ts < QUEUE_TTL_MS);
  offlineQueue.set(userId, valid);
  for (const item of valid) {
    sendJson(ws, item.payload);
  }
}

/**
 * Guaranteed delivery helper for chat & group messages:
 * ALWAYS persists into offlineQueue first (deduplicated by msgId) and ALSO attempts
 * immediate WebSocket delivery with queueId attached. If the socket was half-open /
 * zombie behind Cloudflare/Render, the message stays safe in offlineQueue until ACK!
 */
function enqueueGuaranteed(targetUserId, eventObj) {
  const q = offlineQueue.get(targetUserId) || [];
  let queueId = '';
  let alreadyQueued = false;
  let wrapped = null;

  if (eventObj.msgId) {
    const existing = q.find((item) =>
      item?.payload?.msgId === eventObj.msgId && item?.payload?.type === eventObj.type
    );
    if (existing) {
      queueId = existing.id;
      alreadyQueued = true;
      wrapped = existing.payload;
    }
  }
  if (!wrapped) {
    queueId = eventObj.queueId || crypto.randomBytes(8).toString('hex');
    wrapped = { ...eventObj, queueId };
    q.push({ id: queueId, ts: Date.now(), payload: wrapped });
    if (q.length > MAX_QUEUE_PER_USER) {
      q.splice(0, q.length - MAX_QUEUE_PER_USER);
    }
    offlineQueue.set(targetUserId, q);
    scheduleSave();
  }

  const peer = clients.get(targetUserId);
  const deliveredOnline = Boolean(peer && sendJson(peer.ws, wrapped));
  return { deliveredOnline, queueId, alreadyQueued };
}

function ackQueuedItem(userId, queueId, msgId = '') {
  const q = offlineQueue.get(userId);
  if (!q) {
    if (msgId) cancelPendingDeliveryPush(userId, msgId);
    return;
  }
  const next = q.filter((item) => {
    const matchQueue = Boolean(queueId && item.id === queueId);
    const matchMsg = Boolean(msgId && item.payload?.msgId === msgId);
    if (matchQueue || matchMsg) {
      if (item.payload?.msgId) {
        cancelPendingDeliveryPush(userId, item.payload.msgId);
      }
      return false;
    }
    return true;
  });
  if (msgId) cancelPendingDeliveryPush(userId, msgId);
  if (next.length === 0) {
    offlineQueue.delete(userId);
  } else {
    offlineQueue.set(userId, next);
  }
  scheduleSave();
}

function buildGroupMemberDetails(memberIds) {
  return memberIds.map((uid) => {
    const online = clients.get(uid);
    const prof = profiles.get(uid);
    return {
      userId: uid,
      displayName: online?.displayName || prof?.displayName || 'Участник',
      countryCode: online?.countryCode || prof?.countryCode || 'RU',
      online: Boolean(online && online.ws.readyState === 1),
    };
  });
}

function findActiveCallForGroup(groupId) {
  for (const gc of activeGroupCalls.values()) {
    if (gc.groupId === groupId) return gc;
  }
  return null;
}

function serializeGroupCallState(gc, status = 'active') {
  return {
    type: 'group_call_state',
    status,
    callId: gc.callId,
    groupId: gc.groupId,
    msgId: gc.msgId,
    initiatorId: gc.initiatorId,
    initiatorName: gc.initiatorName,
    participants: Array.from(gc.participants.values()),
    participantCount: gc.participants.size,
    hadTwoOrMore: gc.hadTwoOrMore,
    startedAt: gc.createdAt,
    ts: Date.now(),
  };
}

function broadcastGroupCallState(gc, status = 'active', sendPush = false) {
  const group = groups.get(gc.groupId);
  if (!group) return;
  const payload = serializeGroupCallState(gc, status);
  for (const memberId of group.members) {
    const res = enqueueOrDeliver(memberId, payload, status === 'active' || status === 'ended');
    if (sendPush && !res.deliveredOnline && memberId !== gc.initiatorId) {
      sendFcmDataPush(memberId, {
        event: 'group_call_started',
        groupId: gc.groupId,
        groupName: group.name,
        callId: gc.callId,
        initiatorName: gc.initiatorName,
        participantCount: String(gc.participants.size),
      }, 45).catch(() => {});
    }
  }
}

function removeUserFromGroupCall(gc, userId) {
  clearGroupCallTimer(gc.callId, userId);
  if (!gc.participants.has(userId)) return;
  gc.participants.delete(userId);

  // Rule: if initiator leaves, call continues as long as >= 2 participants remain.
  // Once call had >= 2 participants and drops below 2, or reaches 0 participants -> end call.
  const shouldEnd = gc.participants.size === 0 || (gc.hadTwoOrMore && gc.participants.size < 2);
  if (shouldEnd) {
    clearAllTimersForGroupCall(gc.callId);
    activeGroupCalls.delete(gc.callId);
    broadcastGroupCallState(gc, 'ended', false);
  } else {
    broadcastGroupCallState(gc, 'active', false);
  }
}

function readJsonBody(req, maxBytes = 256 * 1024) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on('data', (chunk) => {
      size += chunk.length;
      if (size > maxBytes) {
        reject(new Error('Body too large'));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => {
      try {
        const text = Buffer.concat(chunks).toString('utf8');
        resolve(text ? JSON.parse(text) : {});
      } catch {
        reject(new Error('Invalid JSON'));
      }
    });
    req.on('error', reject);
  });
}

function setCorsHeaders(res) {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Cache-Control', 'no-store');
}

const server = http.createServer(async (req, res) => {
  setCorsHeaders(res);
  if (req.method === 'OPTIONS') {
    res.writeHead(204);
    res.end();
    return;
  }

  const urlObj = new URL(req.url || '/', `http://${req.headers.host || 'localhost'}`);
  const pathname = urlObj.pathname;

  if (req.method === 'GET' && (pathname === '/' || pathname === '/health')) {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({
      ok: true,
      service: 'semcall-relay',
      version: SERVER_VERSION,
      region: REGION,
      uptimeSec: Math.floor(process.uptime()),
      fcmConfigured: Boolean(fcmServiceAccount),
      cloudStoreOk,
      supportsMedia: true,
      supportsAdmin: Boolean(adminUserId && ADMIN_PASSWORD_HASH),
      supportsServerAiKey: Boolean(SERVER_AI_API_KEY),
    }));
    return;
  }

  if (req.method === 'GET' && pathname === '/api/probe') {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({
      ok: true,
      version: SERVER_VERSION,
      serverTimeMs: Date.now(),
      region: REGION,
      wsPath: '/ws',
      supportsBinaryVoice: true,
      supportsGroupCalls: true,
      supportsMedia: true,
      supportsAdmin: Boolean(adminUserId && ADMIN_PASSWORD_HASH),
      supportsServerAiKey: Boolean(SERVER_AI_API_KEY),
      supportsFcm: Boolean(fcmServiceAccount),
      cloudStoreOk,
      supportsAiProxy: true,
    }));
    return;
  }

  // --- E2EE Voice Notes HTTP Relay (encrypted blobs only) ---
  if (req.method === 'POST' && pathname === '/api/media/upload') {
    try {
      const userId = String(req.headers['x-user-id'] || '').trim();
      const mediaId = String(req.headers['x-media-id'] || '').trim().toLowerCase();
      const ts = Number(req.headers['x-ts'] || 0);
      const signature = String(req.headers['x-signature'] || '').trim();
      const toPeer = String(req.headers['x-to'] || '').trim();
      const groupId = String(req.headers['x-group-id'] || '').trim();

      if (!userId || !MEDIA_ID_RE.test(mediaId) || !ts || !signature || (!toPeer && !groupId)) {
        return sendHttpJson(res, 400, { ok: false, error: 'Missing media upload headers' });
      }
      if (!isAccessAllowed(userId)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Access denied' });
      }
      if (Math.abs(Date.now() - ts) > 5 * 60 * 1000) {
        return sendHttpJson(res, 400, { ok: false, error: 'Timestamp expired' });
      }
      const buf = await readRawBody(req, MEDIA_MAX_BYTES);
      if (buf.length < 32) {
        return sendHttpJson(res, 400, { ok: false, error: 'Empty media blob' });
      }
      const sigMsg = `semcall-media-up:${userId}:${mediaId}:${ts}:${buf.length}`;
      if (!verifyUserSignature(userId, sigMsg, signature)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Invalid upload signature' });
      }
      const existing = mediaIndex.get(mediaId);
      if (existing && existing.owner !== userId) {
        return sendHttpJson(res, 409, { ok: false, error: 'Media ID conflict' });
      }
      if (existing) {
        return sendHttpJson(res, 200, { ok: true, mediaId, size: existing.size, duplicate: true });
      }

      let pending = [];
      let safeGroupId = '';
      if (groupId) {
        const g = groups.get(groupId);
        if (!g || !g.members.includes(userId)) {
          return sendHttpJson(res, 403, { ok: false, error: 'Not a group member' });
        }
        pending = g.members.filter((m) => m !== userId && !bannedUsers.has(m));
        safeGroupId = groupId;
      } else {
        if (toPeer === userId || bannedUsers.has(toPeer)) {
          return sendHttpJson(res, 400, { ok: false, error: 'Invalid recipient' });
        }
        // Anti-spam: refuse storing voice blobs addressed to completely nonexistent random IDs
        if (!profiles.has(toPeer) && !clients.has(toPeer) && !fcmTokens.has(toPeer)) {
          return sendHttpJson(res, 404, { ok: false, error: 'Recipient not found' });
        }
        pending = [toPeer];
      }
      if (pending.length === 0) {
        return sendHttpJson(res, 400, { ok: false, error: 'No recipients' });
      }

      const quotaErr = checkMediaQuota(userId, buf.length);
      if (quotaErr) {
        return sendHttpJson(res, 429, { ok: false, error: quotaErr });
      }
      makeRoomForMedia(buf.length);
      await mediaStore(mediaId, buf, userId);
      mediaIndex.set(mediaId, {
        owner: userId,
        pending,
        groupId: safeGroupId,
        size: buf.length,
        createdAt: Date.now(),
      });
      mediaIndexDirty = true;
      serverTraffic.inBytes += buf.length;
      addUsage(userId, 'media', buf.length);
      scheduleSave();
      return sendHttpJson(res, 200, { ok: true, mediaId, size: buf.length });
    } catch (err) {
      const tooBig = err?.message === 'Body too large';
      return sendHttpJson(res, tooBig ? 413 : 500, { ok: false, error: err?.message || 'Upload error' });
    }
  }

  const mediaAckMatch = pathname.match(/^\/api\/media\/([a-f0-9]{16,32})\/ack$/);
  if (req.method === 'POST' && mediaAckMatch) {
    try {
      const mediaId = mediaAckMatch[1];
      const body = await readJsonBody(req, 8 * 1024);
      const userId = String(body.userId || '').trim();
      const ts = Number(body.ts || 0);
      const signature = String(body.signature || '').trim();
      if (!userId || !ts || !signature) {
        return sendHttpJson(res, 400, { ok: false, error: 'Missing ack fields' });
      }
      if (!isAccessAllowed(userId)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Access denied' });
      }
      if (Math.abs(Date.now() - ts) > 5 * 60 * 1000) {
        return sendHttpJson(res, 400, { ok: false, error: 'Timestamp expired' });
      }
      if (!verifyUserSignature(userId, `semcall-media-ack:${userId}:${mediaId}:${ts}`, signature)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Invalid ack signature' });
      }
      const entry = mediaIndex.get(mediaId);
      if (entry && entry.pending.includes(userId)) {
        entry.pending = entry.pending.filter((p) => p !== userId);
        mediaIndexDirty = true;
        if (entry.pending.length === 0) {
          mediaRemove(mediaId, 'delivered');
        }
        scheduleSave();
      }
      return sendHttpJson(res, 200, { ok: true, deleted: !mediaIndex.has(mediaId) });
    } catch (err) {
      return sendHttpJson(res, 400, { ok: false, error: err?.message || 'Bad request' });
    }
  }

  const mediaGetMatch = pathname.match(/^\/api\/media\/([a-f0-9]{16,32})$/);
  if (req.method === 'GET' && mediaGetMatch) {
    try {
      const mediaId = mediaGetMatch[1];
      const userId = String(req.headers['x-user-id'] || '').trim();
      const ts = Number(req.headers['x-ts'] || 0);
      const signature = String(req.headers['x-signature'] || '').trim();
      if (!userId || !ts || !signature) {
        return sendHttpJson(res, 400, { ok: false, error: 'Missing auth headers' });
      }
      if (!isAccessAllowed(userId)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Access denied' });
      }
      if (Math.abs(Date.now() - ts) > 5 * 60 * 1000) {
        return sendHttpJson(res, 400, { ok: false, error: 'Timestamp expired' });
      }
      const entry = mediaIndex.get(mediaId);
      if (!entry) {
        return sendHttpJson(res, 404, { ok: false, error: 'Media not found or expired' });
      }
      const isGroupMember = entry.groupId && groups.get(entry.groupId)?.members.includes(userId);
      if (entry.owner !== userId && !entry.pending.includes(userId) && !isGroupMember) {
        return sendHttpJson(res, 403, { ok: false, error: 'Forbidden' });
      }
      if (!verifyUserSignature(userId, `semcall-media-get:${userId}:${mediaId}:${ts}`, signature)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Invalid signature' });
      }
      const buf = await mediaLoad(mediaId);
      if (!buf) {
        return sendHttpJson(res, 404, { ok: false, error: 'Media blob missing' });
      }
      addServerOut(buf.length);
      addUsage(userId, 'media', buf.length);
      res.writeHead(200, {
        'Content-Type': 'application/octet-stream',
        'Content-Length': String(buf.length),
      });
      res.end(buf);
      return;
    } catch (err) {
      return sendHttpJson(res, 500, { ok: false, error: err?.message || 'Download error' });
    }
  }

  // --- Admin Panel HTTP API (Ed25519 device key + PBKDF2 password) ---
  if (req.method === 'POST' && pathname === '/api/admin/login') {
    const ip = getClientIp(req);
    try {
      if (!adminUserId || !ADMIN_PASSWORD_HASH) {
        return sendHttpJson(res, 503, { ok: false, error: 'Админка не настроена (ADMIN_USER_ID / ADMIN_PASSWORD_HASH)' });
      }
      if (isAdminLocked(ip)) {
        return sendHttpJson(res, 429, { ok: false, error: 'Слишком много попыток. Подождите 15 минут.' });
      }
      const body = await readJsonBody(req, 8 * 1024);
      const userId = String(body.userId || '').trim();
      const ts = Number(body.ts || 0);
      const signature = String(body.signature || '').trim();
      const password = String(body.password || '');

      if (userId !== adminUserId) {
        registerAdminFail(ip);
        return sendHttpJson(res, 403, { ok: false, error: 'Доступ разрешён только с устройства владельца' });
      }
      if (!ts || Math.abs(Date.now() - ts) > 5 * 60 * 1000) {
        return sendHttpJson(res, 400, { ok: false, error: 'Время запроса истекло' });
      }
      if (!verifyUserSignature(userId, `semcall-admin:${userId}:${ts}`, signature)) {
        registerAdminFail(ip);
        return sendHttpJson(res, 403, { ok: false, error: 'Неверная подпись устройства' });
      }
      if (isAdminLocked(userId)) {
        return sendHttpJson(res, 429, { ok: false, error: 'Слишком много попыток. Подождите 15 минут.' });
      }
      const okPwd = await verifyAdminPassword(password);
      if (!okPwd) {
        registerAdminFail(ip);
        registerAdminFail(userId);
        return sendHttpJson(res, 403, { ok: false, error: 'Неверный пароль' });
      }
      adminFails.delete(ip);
      adminFails.delete(userId);
      const token = createAdminSession(userId);
      return sendHttpJson(res, 200, { ok: true, token, expiresInMs: ADMIN_SESSION_MS, stats: buildAdminStats() });
    } catch (err) {
      return sendHttpJson(res, 400, { ok: false, error: err?.message || 'Bad request' });
    }
  }

  if (req.method === 'POST' && pathname === '/api/admin/logout') {
    const tok = String(req.headers['x-admin-token'] || '').trim();
    if (tok && adminSessions.delete(hashAdminToken(tok))) {
      adminDirty = true;
      scheduleSave();
    }
    return sendHttpJson(res, 200, { ok: true });
  }

  if (req.method === 'GET' && pathname === '/api/admin/stats') {
    if (!isValidAdminSession(req)) {
      return sendHttpJson(res, 401, { ok: false, error: 'Сессия истекла' });
    }
    return sendHttpJson(res, 200, buildAdminStats());
  }

  if (req.method === 'POST' && pathname === '/api/admin/action') {
    if (!isValidAdminSession(req)) {
      return sendHttpJson(res, 401, { ok: false, error: 'Сессия истекла' });
    }
    try {
      const body = await readJsonBody(req, 8 * 1024);
      const action = String(body.action || '').trim();
      const targetId = String(body.userId || '').trim();

      if (action === 'ban' && targetId) {
        banUser(targetId);
      } else if (action === 'unban' && targetId) {
        bannedUsers.delete(targetId);
        adminDirty = true;
        scheduleSave();
      } else if (action === 'kick' && targetId) {
        const live = clients.get(targetId);
        if (live) {
          sendJson(live.ws, { type: 'auth_error', code: 'KICKED', error: 'Соединение сброшено администратором' });
          try { live.ws.close(4012, 'Kicked'); } catch {}
        }
      } else if (action === 'approve' && targetId) {
        approvedUsers.add(targetId);
        pendingDevices.delete(targetId);
        adminDirty = true;
        scheduleSave();
      } else if (action === 'reject_pending' && targetId) {
        pendingDevices.delete(targetId);
        adminDirty = true;
        scheduleSave();
      } else if (action === 'set_closed_mode') {
        closedMode = Boolean(body.enabled);
        if (closedMode) {
          // Auto-approve currently registered non-banned users so toggling closedMode won't lock out friends!
          for (const uid of profiles.keys()) {
            if (!bannedUsers.has(uid)) approvedUsers.add(uid);
          }
          if (adminUserId) approvedUsers.add(adminUserId);
        }
        adminDirty = true;
        scheduleSave();
      } else if (action === 'set_ping_schedule') {
        const nextEnabled = body.enabled !== undefined ? Boolean(body.enabled) : Boolean(pingSchedule.enabled);
        const nextStart = body.startHour !== undefined ? clampHour(body.startHour, pingSchedule.startHour) : pingSchedule.startHour;
        const nextEnd = body.endHour !== undefined ? clampHour(body.endHour, pingSchedule.endHour) : pingSchedule.endHour;
        const nextTz = body.tzOffsetHours !== undefined
          ? Math.max(-12, Math.min(14, Math.floor(Number(body.tzOffsetHours))))
          : pingSchedule.tzOffsetHours;
        pingSchedule = {
          enabled: nextEnabled,
          startHour: nextStart,
          endHour: nextEnd,
          tzOffsetHours: Number.isFinite(nextTz) ? nextTz : 7,
        };
        adminDirty = true;
        scheduleSave();
      } else {
        return sendHttpJson(res, 400, { ok: false, error: 'Неизвестное действие' });
      }
      return sendHttpJson(res, 200, buildAdminStats());
    } catch (err) {
      return sendHttpJson(res, 400, { ok: false, error: err?.message || 'Bad request' });
    }
  }

  // Signed HTTP background delivery ack (sent by a sleeping phone woken by FCM)
  if (req.method === 'POST' && pathname === '/api/ack-delivered') {
    try {
      const body = await readJsonBody(req, 16 * 1024);
      const userId = String(body.userId || '').trim();
      const fromPeerId = String(body.fromPeerId || '').trim();
      const msgId = String(body.msgId || '').trim();
      const queueId = String(body.queueId || '').trim();
      const ts = Number(body.ts || 0);
      const signature = String(body.signature || '').trim();

      if (!userId || !msgId || !signature || !ts) {
        res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Missing ack fields' }));
        return;
      }
      if (Math.abs(Date.now() - ts) > 5 * 60 * 1000) {
        res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Ack timestamp expired' }));
        return;
      }

      let edPub = profiles.get(userId)?.ed25519Pub || '';
      if (!edPub && body.ed25519Pub && body.x25519Pub) {
        if (computeExpectedUserId(String(body.x25519Pub), String(body.ed25519Pub)) === userId) {
          edPub = String(body.ed25519Pub);
        }
      }
      if (bannedUsers.has(userId)) {
        return sendHttpJson(res, 403, { ok: false, error: 'Banned' });
      }
      if (!edPub || !verifyEd25519Signature(edPub, `semcall-ack:${userId}:${msgId}:${ts}`, signature)) {
        res.writeHead(403, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Invalid ack signature' }));
        return;
      }

      ackQueuedItem(userId, queueId, msgId);
      if (fromPeerId) {
        enqueueOrDeliver(fromPeerId, {
          type: 'chat_delivered',
          from: userId,
          msgId,
          ts: Date.now(),
        }, true);
      }
      res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
      res.end(JSON.stringify({ ok: true }));
    } catch (err) {
      res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
      res.end(JSON.stringify({ ok: false, error: err?.message || 'Bad request' }));
    }
    return;
  }

  if (req.method === 'POST' && pathname === '/api/ai-proxy') {
    const clientIp = getClientIp(req) || 'unknown';
    if (!checkAiRateLimit(clientIp)) {
      res.writeHead(429, { 'Content-Type': 'application/json; charset=utf-8' });
      res.end(JSON.stringify({ ok: false, error: 'Rate limit exceeded' }));
      return;
    }
    const userId = String(req.headers['x-user-id'] || '').trim();
    const ts = Number(req.headers['x-ts'] || 0);
    const signature = String(req.headers['x-signature'] || '').trim();
    if (!userId || !ts || !signature) {
      return sendHttpJson(res, 401, { ok: false, error: 'Missing AI proxy auth headers' });
    }
    if (!isAccessAllowed(userId)) {
      return sendHttpJson(res, 403, { ok: false, error: 'Access denied' });
    }
    if (Math.abs(Date.now() - ts) > 5 * 60 * 1000) {
      return sendHttpJson(res, 401, { ok: false, error: 'Timestamp expired' });
    }
    if (!verifyUserSignature(userId, `semcall-ai:${userId}:${ts}`, signature)) {
      return sendHttpJson(res, 403, { ok: false, error: 'Invalid AI proxy signature' });
    }
    try {
      const body = await readJsonBody(req, 32 * 1024);
      const targetUrlStr = String(body.providerUrl || '').trim();
      const clientApiKey = String(req.headers['x-ai-api-key'] || '').trim();

      if (!targetUrlStr) {
        res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Missing providerUrl' }));
        return;
      }

      let parsedTarget;
      try {
        parsedTarget = new URL(targetUrlStr);
      } catch {
        res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Invalid providerUrl' }));
        return;
      }

      if (parsedTarget.protocol !== 'https:' || !ALLOWED_AI_HOSTS.has(parsedTarget.hostname)) {
        res.writeHead(403, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: `Host not allowed: ${parsedTarget.hostname}` }));
        return;
      }

      // Host-pin SERVER_AI_API_KEY strictly to api.groq.com so it can never be forwarded elsewhere!
      let apiKey = clientApiKey;
      if (!apiKey) {
        if (parsedTarget.hostname !== 'api.groq.com') {
          return sendHttpJson(res, 400, { ok: false, error: 'Missing X-AI-Api-Key for this host' });
        }
        apiKey = SERVER_AI_API_KEY;
      }
      if (!apiKey) {
        res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Missing API key (neither client nor server key configured)' }));
        return;
      }

      const clampedMaxTokens = Math.min(Math.max(Number(body.max_tokens || 700), 64), 800);
      const forwardPayload = {
        model: body.model,
        messages: Array.isArray(body.messages) ? body.messages.slice(0, 10) : [],
        temperature: typeof body.temperature === 'number' ? body.temperature : 0.2,
        max_tokens: clampedMaxTokens,
      };
      if (body.response_format) {
        forwardPayload.response_format = body.response_format;
      }

      const headers = {
        'Content-Type': 'application/json',
        'Authorization': `Bearer ${apiKey}`,
      };
      if (parsedTarget.hostname === 'openrouter.ai') {
        headers['HTTP-Referer'] = 'https://semcall.local';
        headers['X-Title'] = 'SemCall Network Optimizer';
      }

      const controller = new AbortController();
      const timeout = setTimeout(() => controller.abort(), 25000);
      try {
        const upstream = await fetch(parsedTarget.toString(), {
          method: 'POST',
          headers,
          body: JSON.stringify(forwardPayload),
          signal: controller.signal,
        });
        const upstreamText = await upstream.text();
        res.writeHead(upstream.status, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(upstreamText);
      } finally {
        clearTimeout(timeout);
      }
    } catch (err) {
      res.writeHead(502, { 'Content-Type': 'application/json; charset=utf-8' });
      res.end(JSON.stringify({ ok: false, error: err?.message || 'AI proxy error' }));
    }
    return;
  }

  res.writeHead(404, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(JSON.stringify({ ok: false, error: 'Not found' }));
});

const wss = new WebSocketServer({
  server,
  path: '/ws',
  maxPayload: 256 * 1024,
  perMessageDeflate: false,
});

wss.on('connection', (ws, req) => {
  ws.isAlive = true;
  ws.on('pong', () => {
    ws.isAlive = true;
  });
  if (req.socket) {
    req.socket.setNoDelay(true);
    req.socket.setKeepAlive(true, 15000);
  }

  const nonce = crypto.randomBytes(24).toString('hex');
  const clientIp = getClientIp(req);
  if (clientIp) {
    const curIpCount = ipWsCounts.get(clientIp) || 0;
    if (curIpCount >= MAX_WS_PER_IP) {
      try { ws.close(4029, 'Too many connections from IP'); } catch {}
      return;
    }
    ipWsCounts.set(clientIp, curIpCount + 1);
  }
  let authedUserId = null;
  let wsJsonCount = 0;
  let wsCallStartCount = 0;
  let wsInviteCount = 0;
  let wsJsonWindowReset = Date.now() + 60_000;
  let lastDeadCallNoticeAt = 0;
  const lastTypingSentAt = new Map();

  sendJson(ws, {
    type: 'challenge',
    nonce,
    serverTimeMs: Date.now(),
    region: REGION,
  });

  const authTimer = setTimeout(() => {
    if (!authedUserId && ws.readyState === 1) {
      ws.close(4001, 'Auth timeout');
    }
  }, 15000);

  ws.on('message', (data, isBinary) => {
    // Fast-path binary E2EE media relay (1-on-1 audio 0xA1, group audio 0xA2, 1-on-1 bypass video 0xA3)
    if (isBinary) {
      if (!authedUserId) return;
      const buf = Buffer.isBuffer(data) ? data : Buffer.from(data);
      if (buf.length <= VOICE_HEADER_LEN) return;
      const magic = buf[0];
      const callId = buf.subarray(1, VOICE_HEADER_LEN).toString('utf8');

      if (magic === VOICE_FRAME_MAGIC) {
        if (buf.length > MAX_VOICE_FRAME_BYTES) return;
        const session = activeCalls.get(callId);
        if (!session || (session.a !== authedUserId && session.b !== authedUserId)) {
          const now = Date.now();
          if (now - lastDeadCallNoticeAt > 1500) {
            lastDeadCallNoticeAt = now;
            sendJson(ws, { type: 'call_hangup', callId, reason: 'call_not_found', ts: now });
          }
          return;
        }
        const targetId = session.a === authedUserId ? session.b : session.a;
        session.lastFrameAt = Date.now();
        serverTraffic.inBytes += buf.length;
        addUsage(authedUserId, 'call', buf.length);
        const target = clients.get(targetId);
        if (target && target.ws.readyState === 1) {
          target.ws.send(buf, { binary: true, compress: false });
          addServerOut(buf.length);
          addUsage(targetId, 'call', buf.length);
        }
        return;
      }

      if (magic === GROUP_VOICE_FRAME_MAGIC) {
        if (buf.length > MAX_VOICE_FRAME_BYTES) return;
        const gc = activeGroupCalls.get(callId);
        if (!gc || !gc.participants.has(authedUserId)) {
          const now = Date.now();
          if (now - lastDeadCallNoticeAt > 1500) {
            lastDeadCallNoticeAt = now;
            sendJson(ws, { type: 'call_hangup', callId, isGroupCall: true, reason: 'call_not_found', ts: now });
          }
          return;
        }
        gc.lastFrameAt = Date.now();
        serverTraffic.inBytes += buf.length;
        addUsage(authedUserId, 'call', buf.length);
        for (const peerId of gc.participants.keys()) {
          if (peerId === authedUserId) continue;
          const target = clients.get(peerId);
          if (target && target.ws.readyState === 1) {
            target.ws.send(buf, { binary: true, compress: false });
            addServerOut(buf.length);
            addUsage(peerId, 'call', buf.length);
          }
        }
        return;
      }

      if (magic === VIDEO_FRAME_MAGIC) {
        if (buf.length < VOICE_HEADER_LEN + 4 + 12 + 16 || buf.length > MAX_VIDEO_FRAME_BYTES) return;
        const session = activeCalls.get(callId);
        if (!session || !session.accepted || (session.a !== authedUserId && session.b !== authedUserId)) return;
        const targetId = session.a === authedUserId ? session.b : session.a;
        session.lastFrameAt = Date.now();
        serverTraffic.inBytes += buf.length;
        addUsage(authedUserId, 'call', buf.length);
        const target = clients.get(targetId);
        if (target && target.ws.readyState === 1 && target.ws.bufferedAmount < MAX_VIDEO_PEER_BUFFER_BYTES) {
          target.ws.send(buf, { binary: true, compress: false });
          addServerOut(buf.length);
          addUsage(targetId, 'call', buf.length);
        }
        return;
      }
      return;
    }

    const nowWindow = Date.now();
    if (nowWindow > wsJsonWindowReset) {
      wsJsonCount = 0;
      wsCallStartCount = 0;
      wsInviteCount = 0;
      wsJsonWindowReset = nowWindow + 60_000;
    }
    wsJsonCount++;
    if (wsJsonCount > WS_JSON_RATE_LIMIT_PER_MIN) return;

    let msg;
    try {
      msg = JSON.parse(data.toString('utf8'));
    } catch {
      return;
    }

    if (msg.type === 'ping') {
      sendJson(ws, { type: 'pong', ts: msg.ts, serverTs: Date.now() });
      return;
    }

    if (!authedUserId) {
      if (msg.type !== 'auth') {
        sendJson(ws, { type: 'error', code: 'UNAUTHENTICATED' });
        return;
      }
      const { userId, x25519Pub, ed25519Pub, displayName, countryCode, signature } = msg;
      if (!userId || !x25519Pub || !ed25519Pub || !signature) {
        sendJson(ws, { type: 'auth_error', error: 'Missing auth fields' });
        ws.close(4002, 'Invalid auth');
        return;
      }
      const expectedId = computeExpectedUserId(x25519Pub, ed25519Pub);
      if (expectedId !== userId) {
        sendJson(ws, { type: 'auth_error', error: 'UserId mismatch' });
        ws.close(4003, 'UserId mismatch');
        return;
      }
      const okSig = verifyEd25519Signature(ed25519Pub, `semcall-auth:${nonce}:${userId}`, signature);
      if (!okSig) {
        sendJson(ws, { type: 'auth_error', error: 'Invalid signature' });
        ws.close(4004, 'Bad signature');
        return;
      }

      const deviceModel = String(msg.deviceModel || '').slice(0, 64);
      const osVersion = String(msg.osVersion || '').slice(0, 32);
      const appVersion = String(msg.appVersion || '').slice(0, 24);

      if (bannedUsers.has(userId)) {
        sendJson(ws, { type: 'auth_error', code: 'BANNED', error: 'Доступ закрыт администратором' });
        ws.close(4010, 'Banned');
        return;
      }
      if (closedMode && userId !== adminUserId && !approvedUsers.has(userId)) {
        pendingDevices.set(userId, {
          userId,
          displayName: String(displayName || 'SemCall User').slice(0, 40),
          countryCode: String(countryCode || 'RU').slice(0, 4).toUpperCase(),
          deviceModel,
          osVersion,
          appVersion,
          lastIp: clientIp,
          at: Date.now(),
        });
        adminDirty = true;
        scheduleSave();
        sendJson(ws, { type: 'auth_error', code: 'PENDING_APPROVAL', error: 'Ожидание одобрения администратора' });
        ws.close(4011, 'Pending approval');
        return;
      }

      if (!profiles.has(userId) && userId !== adminUserId && !checkNewProfileRateLimit(clientIp)) {
        sendJson(ws, { type: 'auth_error', code: 'RATE_LIMITED', error: 'Слишком много новых профилей с этого IP. Попробуйте позже.' });
        ws.close(4029, 'Registration rate limit');
        return;
      }

      clearTimeout(authTimer);
      authedUserId = userId;
      ws.semcallUserId = userId;

      const existing = clients.get(userId);
      if (existing && existing.ws !== ws && existing.ws.readyState === 1) {
        existing.ws.close(4000, 'Replaced by new connection');
      }

      const prevProf = profiles.get(userId) || {};
      const profile = {
        userId,
        x25519Pub,
        ed25519Pub,
        displayName: String(displayName || 'SemCall User').slice(0, 40),
        countryCode: String(countryCode || 'RU').slice(0, 4).toUpperCase(),
        deviceModel: deviceModel || prevProf.deviceModel || '',
        osVersion: osVersion || prevProf.osVersion || '',
        appVersion: appVersion || prevProf.appVersion || '',
        lastIp: clientIp || prevProf.lastIp || '',
        updatedAt: Date.now(),
      };
      profiles.set(userId, profile);
      clients.set(userId, { ws, ...profile, lastSeen: Date.now() });
      scheduleSave();

      sendJson(ws, {
        type: 'auth_ok',
        userId,
        version: SERVER_VERSION,
        region: REGION,
        serverTimeMs: Date.now(),
        fcmConfigured: Boolean(fcmServiceAccount),
        fcmTokenRegistered: fcmTokens.has(userId),
        cloudStoreOk,
        supportsMedia: true,
        isAdmin: Boolean(adminUserId && userId === adminUserId),
      });

      resumeCallsForUser(userId, ws);

      flushOfflineQueue(userId, ws);

      // Push any currently active group calls for this user's groups
      for (const gc of activeGroupCalls.values()) {
        const g = groups.get(gc.groupId);
        if (g && g.members.includes(userId)) {
          sendJson(ws, serializeGroupCallState(gc, 'active'));
        }
      }
      return;
    }

    const rawJsonBytes = Buffer.byteLength(data.toString('utf8'), 'utf8');
    serverTraffic.inBytes += rawJsonBytes;
    addUsage(authedUserId, 'chat', rawJsonBytes);

    const me = clients.get(authedUserId);
    if (me) {
      me.lastSeen = Date.now();
      touchProfile(authedUserId);
    }

    switch (msg.type) {
      case 'fcm_register': {
        const tok = String(msg.token || '').trim();
        if (tok.length > 10) {
          fcmTokens.set(authedUserId, tok);
        } else {
          fcmTokens.delete(authedUserId);
        }
        scheduleSave();
        sendJson(ws, {
          type: 'fcm_registered',
          ok: true,
          enabled: tok.length > 10,
          fcmTokenRegistered: fcmTokens.has(authedUserId),
          fcmConfigured: Boolean(fcmServiceAccount),
          cloudStoreOk,
        });
        break;
      }

      case 'fcm_test': {
        sendFcmDataPush(authedUserId, {
          event: 'fcm_test',
          ts: String(Date.now()),
        }, 30).then((pushOk) => {
          sendJson(ws, {
            type: 'fcm_test_result',
            ok: pushOk,
            hasToken: fcmTokens.has(authedUserId),
            fcmConfigured: Boolean(fcmServiceAccount),
            cloudStoreOk,
          });
        }).catch(() => {
          sendJson(ws, {
            type: 'fcm_test_result',
            ok: false,
            hasToken: fcmTokens.has(authedUserId),
            fcmConfigured: Boolean(fcmServiceAccount),
            cloudStoreOk,
          });
        });
        break;
      }

      case 'group_sync': {
        const list = Array.isArray(msg.groups) ? msg.groups.slice(0, 64) : [];
        let restored = 0;
        for (const item of list) {
          if (groups.size >= 2000) break;
          const gid = String(item?.groupId || '').trim().slice(0, 24);
          if (!gid || !/^grp_[a-zA-Z0-9_-]{6,20}$/.test(gid)) continue;
          if (groups.has(gid)) continue;
          const rawMembers = Array.isArray(item.members) ? item.members.slice(0, 32).map(String) : [];
          if (!rawMembers.includes(authedUserId)) continue;
          groups.set(gid, {
            groupId: gid,
            name: String(item.name || 'Группа').trim().slice(0, 50),
            adminId: String(item.adminId || authedUserId).slice(0, 24),
            members: Array.from(new Set(rawMembers)),
            createdAt: Date.now(),
            updatedAt: Date.now(),
          });
          restored++;
        }
        if (restored > 0) scheduleSave();
        sendJson(ws, { type: 'group_sync_ok', restored });
        break;
      }

      case 'profile_update': {
        if (!me) break;
        if (typeof msg.displayName === 'string') {
          me.displayName = msg.displayName.slice(0, 40);
        }
        if (typeof msg.countryCode === 'string') {
          me.countryCode = msg.countryCode.slice(0, 4).toUpperCase();
        }
        const prevProf = profiles.get(authedUserId) || {};
        profiles.set(authedUserId, {
          ...prevProf,
          userId: authedUserId,
          x25519Pub: me.x25519Pub,
          ed25519Pub: me.ed25519Pub,
          displayName: me.displayName,
          countryCode: me.countryCode,
          lastIp: me.lastIp || prevProf.lastIp || '',
          updatedAt: Date.now(),
        });
        scheduleSave();
        sendJson(ws, { type: 'profile_updated', ok: true });
        break;
      }

      case 'presence_query': {
        const peerIds = Array.isArray(msg.peerIds) ? msg.peerIds.slice(0, 50) : [];
        const now = Date.now();
        const statuses = peerIds.map((pid) => {
          const online = clients.get(pid);
          const isOnline = Boolean(online && online.ws.readyState === 1);
          const prof = profiles.get(pid);
          return {
            userId: pid,
            online: isOnline,
            lastSeenAt: isOnline ? now : Number(prof?.updatedAt || 0),
            countryCode: online?.countryCode || prof?.countryCode || null,
            displayName: online?.displayName || prof?.displayName || null,
          };
        });
        sendJson(ws, { type: 'presence_result', statuses });
        break;
      }

      case 'ack': {
        if (msg.queueId) {
          ackQueuedItem(authedUserId, String(msg.queueId));
        }
        break;
      }

      case 'friend_invite': {
        if (++wsInviteCount > MAX_INVITES_PER_MIN) break;
        const to = String(msg.to || '').trim();
        if (!to || to === authedUserId || !me || !isKnownRecipient(to)) break;
        const payload = {
          type: 'friend_invite',
          from: authedUserId,
          fromName: me.displayName,
          fromCountry: me.countryCode,
          fromX25519Pub: me.x25519Pub,
          fromEd25519Pub: me.ed25519Pub,
          inviteId: String(msg.inviteId || crypto.randomBytes(8).toString('hex')),
          ts: Date.now(),
        };
        const resDeliver = enqueueOrDeliver(to, payload, true);
        if (!resDeliver.deliveredOnline) {
          sendFcmDataPush(to, {
            event: 'friend_invite',
            senderId: authedUserId,
            fromName: me.displayName,
            fromCountry: me.countryCode,
            fromX25519Pub: me.x25519Pub,
            fromEd25519Pub: me.ed25519Pub,
            inviteId: payload.inviteId,
            ts: String(payload.ts),
          }, 86400).catch((e) => console.error('[FCM invite err]:', e?.message));
        }
        sendJson(ws, { type: 'invite_sent', to, inviteId: payload.inviteId, online: resDeliver.deliveredOnline });
        break;
      }

      case 'friend_response': {
        const to = String(msg.to || '').trim();
        if (!to || !me) break;
        const payload = {
          type: 'friend_response',
          from: authedUserId,
          fromName: me.displayName,
          fromCountry: me.countryCode,
          fromX25519Pub: me.x25519Pub,
          fromEd25519Pub: me.ed25519Pub,
          inviteId: String(msg.inviteId || ''),
          accepted: Boolean(msg.accepted),
          ts: Date.now(),
        };
        const resDeliver = enqueueOrDeliver(to, payload, true);
        if (!resDeliver.deliveredOnline && payload.accepted) {
          sendFcmDataPush(to, {
            event: 'friend_accepted',
            senderId: authedUserId,
            fromName: me.displayName,
          }, 86400).catch((e) => console.error('[FCM accept err]:', e?.message));
        }
        break;
      }

      case 'chat_msg': {
        const to = String(msg.to || '').trim();
        if (!to || !msg.ciphertext || !msg.nonce || !msg.msgId || !isKnownRecipient(to)) break;
        const ctStr = String(msg.ciphertext);
        const nonceStr = String(msg.nonce);
        if (ctStr.length > MAX_CHAT_CIPHERTEXT_LEN || nonceStr.length > 128) break;
        const mediaHint = msg.mediaHint === 'voice' ? 'voice' : '';
        const payload = {
          type: 'chat_msg',
          from: authedUserId,
          msgId: String(msg.msgId),
          ciphertext: ctStr,
          nonce: nonceStr,
          seq: Number(msg.seq || 0),
          ts: Number(msg.ts || Date.now()),
          ...(mediaHint ? { mediaHint } : {}),
        };
        const resDeliver = enqueueGuaranteed(to, payload);
        const fcmData = {
          event: 'chat_msg',
          senderId: authedUserId,
          fromName: me?.displayName || 'Контакт',
          msgId: payload.msgId,
          ciphertext: payload.ciphertext,
          nonce: payload.nonce,
          seq: String(payload.seq),
          ts: String(payload.ts),
          queueId: resDeliver.queueId || '',
          ...(mediaHint ? { mediaHint } : {}),
        };
        if (!resDeliver.deliveredOnline && !resDeliver.alreadyQueued) {
          sendFcmDataPush(to, fcmData, 86400).catch((e) => console.error('[FCM chat err]:', e?.message));
        } else if (resDeliver.deliveredOnline && !resDeliver.alreadyQueued) {
          // Anti-zombie WebSocket safety: if recipient does not ACK within 3.5s, wake via FCM!
          scheduleFallbackFcmPush(to, payload.msgId, fcmData, 86400, 3500);
        }
        sendJson(ws, {
          type: 'chat_sent',
          msgId: payload.msgId,
          to,
          deliveredOnline: resDeliver.deliveredOnline,
        });
        break;
      }

      case 'chat_delivered': {
        const to = String(msg.to || '').trim();
        if (!to || !msg.msgId) break;
        const mid = String(msg.msgId);
        // Recipient confirmed delivery -> remove from offlineQueue and cancel fallback FCM push
        ackQueuedItem(authedUserId, '', mid);
        enqueueOrDeliver(to, {
          type: 'chat_delivered',
          from: authedUserId,
          msgId: mid,
          ts: Date.now(),
        }, true);
        break;
      }

      case 'chat_read': {
        const to = String(msg.to || '').trim();
        if (!to || !isKnownRecipient(to)) break;
        const msgIds = Array.isArray(msg.msgIds) ? msg.msgIds.slice(0, 100).map(String) : [];
        const upToTs = Number(msg.upToTs || Date.now());
        enqueueOrDeliver(to, {
          type: 'chat_read',
          from: authedUserId,
          msgIds,
          upToTs,
          ts: Date.now(),
        }, true);
        break;
      }

      case 'chat_edit': {
        const to = String(msg.to || '').trim();
        if (!to || !msg.msgId || !msg.ciphertext || !msg.nonce || !isKnownRecipient(to)) break;
        const ctStr = String(msg.ciphertext);
        const nonceStr = String(msg.nonce);
        if (ctStr.length > MAX_CHAT_CIPHERTEXT_LEN || nonceStr.length > 128) break;
        enqueueOrDeliver(to, {
          type: 'chat_edit',
          from: authedUserId,
          msgId: String(msg.msgId),
          ciphertext: ctStr,
          nonce: nonceStr,
          ts: Number(msg.ts || Date.now()),
        }, true);
        sendJson(ws, { type: 'chat_edit_ack', msgId: String(msg.msgId) });
        break;
      }

      case 'chat_delete': {
        const to = String(msg.to || '').trim();
        if (!to || !msg.msgId || !isKnownRecipient(to)) break;
        enqueueOrDeliver(to, {
          type: 'chat_delete',
          from: authedUserId,
          msgId: String(msg.msgId),
          ts: Date.now(),
        }, true);
        sendJson(ws, { type: 'chat_delete_ack', msgId: String(msg.msgId) });
        break;
      }

      // --- E2EE Groups ---
      case 'group_create': {
        const groupId = String(msg.groupId || '').trim().slice(0, 24);
        const name = String(msg.name || 'Группа').trim().slice(0, 50);
        const rawMembers = Array.isArray(msg.members) ? msg.members.slice(0, 32) : [];
        if (!groupId || !/^grp_[a-zA-Z0-9_-]{6,20}$/.test(groupId) || !me) break;

        // Security: never allow overwriting an existing group created by another user!
        const existingGroup = groups.get(groupId);
        if (existingGroup) {
          if (existingGroup.adminId === authedUserId) {
            sendJson(ws, {
              type: 'group_created',
              groupId,
              name: existingGroup.name,
              adminId: existingGroup.adminId,
              members: buildGroupMemberDetails(existingGroup.members),
            });
          } else {
            sendJson(ws, { type: 'error', code: 'GROUP_EXISTS', groupId });
          }
          break;
        }
        if (groups.size >= 2000) {
          sendJson(ws, { type: 'error', code: 'GROUP_LIMIT' });
          break;
        }

        const memberSet = new Set([authedUserId]);
        for (const m of rawMembers) {
          const uid = String(m?.userId || '').trim();
          if (uid && uid.length <= 24) memberSet.add(uid);
        }
        const memberIds = Array.from(memberSet);
        const groupObj = {
          groupId,
          name,
          adminId: authedUserId,
          members: memberIds,
          createdAt: Date.now(),
          updatedAt: Date.now(),
        };
        groups.set(groupId, groupObj);
        scheduleSave();

        const memberDetails = buildGroupMemberDetails(memberIds);
        for (const m of rawMembers) {
          const uid = String(m?.userId || '').trim();
          if (!uid || uid === authedUserId) continue;
          const payload = {
            type: 'group_added',
            groupId,
            name,
            adminId: authedUserId,
            addedBy: authedUserId,
            addedByName: me.displayName,
            members: memberDetails,
            wrappedKeyCt: String(m.wrappedKeyCt || ''),
            wrappedKeyNonce: String(m.wrappedKeyNonce || ''),
            ts: Date.now(),
          };
          const resDeliver = enqueueOrDeliver(uid, payload, true);
          if (!resDeliver.deliveredOnline) {
            sendFcmDataPush(uid, {
              event: 'group_added',
              groupId,
              groupName: name,
              addedByName: me.displayName,
            }, 86400).catch(() => {});
          }
        }
        sendJson(ws, {
          type: 'group_created',
          groupId,
          name,
          adminId: authedUserId,
          members: memberDetails,
        });
        break;
      }

      case 'group_add_member': {
        const groupId = String(msg.groupId || '').trim();
        const newUserId = String(msg.newUserId || '').trim();
        const group = groups.get(groupId);
        // Any existing member can add contacts into the group (up to 32 members)
        if (!group || !me || !newUserId || !group.members.includes(authedUserId)) break;
        if (!group.members.includes(newUserId) && group.members.length >= 32) break;

        if (!group.members.includes(newUserId)) {
          group.members.push(newUserId);
          group.updatedAt = Date.now();
          scheduleSave();
        }
        const memberDetails = buildGroupMemberDetails(group.members);

        // Send wrapped E2EE group key to the newly added member
        const addedPayload = {
          type: 'group_added',
          groupId: group.groupId,
          name: group.name,
          adminId: group.adminId,
          addedBy: authedUserId,
          addedByName: me.displayName,
          members: memberDetails,
          wrappedKeyCt: String(msg.wrappedKeyCt || ''),
          wrappedKeyNonce: String(msg.wrappedKeyNonce || ''),
          ts: Date.now(),
        };
        const resNew = enqueueOrDeliver(newUserId, addedPayload, true);
        if (!resNew.deliveredOnline) {
          sendFcmDataPush(newUserId, {
            event: 'group_added',
            groupId: group.groupId,
            groupName: group.name,
            addedByName: me.displayName,
          }, 86400).catch(() => {});
        }

        // Notify existing members
        const joinEvent = {
          type: 'group_member_updated',
          groupId: group.groupId,
          name: group.name,
          adminId: group.adminId,
          action: 'added',
          targetUserId: newUserId,
          actorUserId: authedUserId,
          actorName: me.displayName,
          members: memberDetails,
          ts: Date.now(),
        };
        for (const uid of group.members) {
          if (uid === newUserId) continue;
          enqueueOrDeliver(uid, joinEvent, true);
        }

        // If a group call is active right now, send its state to the new member
        const activeGc = findActiveCallForGroup(groupId);
        if (activeGc) {
          enqueueOrDeliver(newUserId, serializeGroupCallState(activeGc, 'active'), false);
        }
        break;
      }

      case 'group_leave': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !group.members.includes(authedUserId)) break;

        // Remove from active call if participating
        const activeGc = findActiveCallForGroup(groupId);
        if (activeGc) {
          removeUserFromGroupCall(activeGc, authedUserId);
        }

        group.members = group.members.filter((id) => id !== authedUserId);
        if (group.members.length === 0) {
          groups.delete(groupId);
        } else {
          if (group.adminId === authedUserId) {
            group.adminId = group.members[0];
          }
          group.updatedAt = Date.now();
          const memberDetails = buildGroupMemberDetails(group.members);
          const leaveEvent = {
            type: 'group_member_updated',
            groupId: group.groupId,
            name: group.name,
            adminId: group.adminId,
            action: 'left',
            targetUserId: authedUserId,
            actorUserId: authedUserId,
            actorName: me?.displayName || 'Участник',
            members: memberDetails,
            ts: Date.now(),
          };
          for (const uid of group.members) {
            enqueueOrDeliver(uid, leaveEvent, true);
          }
        }
        scheduleSave();
        sendJson(ws, { type: 'group_left', groupId });
        break;
      }

      case 'group_rename': {
        const groupId = String(msg.groupId || '').trim();
        const newName = String(msg.name || '').trim().slice(0, 50);
        const group = groups.get(groupId);
        if (!group || !newName || !group.members.includes(authedUserId)) break;
        group.name = newName;
        group.updatedAt = Date.now();
        scheduleSave();
        const memberDetails = buildGroupMemberDetails(group.members);
        for (const uid of group.members) {
          enqueueOrDeliver(uid, {
            type: 'group_member_updated',
            groupId,
            name: newName,
            adminId: group.adminId,
            action: 'renamed',
            actorUserId: authedUserId,
            actorName: me?.displayName || 'Участник',
            members: memberDetails,
            ts: Date.now(),
          }, true);
        }
        break;
      }

      case 'group_msg': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !group.members.includes(authedUserId) || !msg.ciphertext || !msg.nonce || !msg.msgId) break;
        const ctStr = String(msg.ciphertext);
        const nonceStr = String(msg.nonce);
        if (ctStr.length > MAX_CHAT_CIPHERTEXT_LEN || nonceStr.length > 128) break;
        touchGroup(group);
        const mediaHint = msg.mediaHint === 'voice' ? 'voice' : '';
        const payload = {
          type: 'group_msg',
          groupId,
          from: authedUserId,
          fromName: me?.displayName || 'Участник',
          msgId: String(msg.msgId),
          ciphertext: ctStr,
          nonce: nonceStr,
          seq: Number(msg.seq || 0),
          ts: Number(msg.ts || Date.now()),
          ...(mediaHint ? { mediaHint } : {}),
        };
        let deliveredAnyOnline = false;
        for (const uid of group.members) {
          if (uid === authedUserId) continue;
          const resDeliver = enqueueGuaranteed(uid, payload);
          const groupFcmData = {
            event: 'group_msg',
            groupId,
            groupName: group.name,
            senderId: authedUserId,
            fromName: payload.fromName,
            msgId: payload.msgId,
            ciphertext: payload.ciphertext,
            nonce: payload.nonce,
            seq: String(payload.seq),
            ts: String(payload.ts),
            queueId: resDeliver.queueId || '',
            ...(mediaHint ? { mediaHint } : {}),
          };
          if (resDeliver.deliveredOnline) {
            deliveredAnyOnline = true;
            if (!resDeliver.alreadyQueued) {
              scheduleFallbackFcmPush(uid, payload.msgId, groupFcmData, 86400, 3500);
            }
          } else if (!resDeliver.alreadyQueued) {
            sendFcmDataPush(uid, groupFcmData, 86400).catch((e) => console.error('[FCM group err]:', e?.message));
          }
        }
        sendJson(ws, {
          type: 'group_msg_sent',
          groupId,
          msgId: payload.msgId,
          deliveredOnline: deliveredAnyOnline,
        });
        break;
      }

      case 'group_read': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !group.members.includes(authedUserId)) break;
        touchGroup(group);
        const upToTs = Number(msg.upToTs || Date.now());
        for (const uid of group.members) {
          if (uid === authedUserId) continue;
          enqueueOrDeliver(uid, {
            type: 'group_read',
            groupId,
            from: authedUserId,
            upToTs,
            ts: Date.now(),
          }, true);
        }
        break;
      }

      case 'group_edit': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !group.members.includes(authedUserId) || !msg.msgId || !msg.ciphertext || !msg.nonce) break;
        const ctStr = String(msg.ciphertext);
        const nonceStr = String(msg.nonce);
        if (ctStr.length > MAX_CHAT_CIPHERTEXT_LEN || nonceStr.length > 128) break;
        for (const uid of group.members) {
          if (uid === authedUserId) continue;
          enqueueOrDeliver(uid, {
            type: 'group_edit',
            groupId,
            from: authedUserId,
            msgId: String(msg.msgId),
            ciphertext: ctStr,
            nonce: nonceStr,
            ts: Number(msg.ts || Date.now()),
          }, true);
        }
        sendJson(ws, { type: 'group_edit_ack', groupId, msgId: String(msg.msgId) });
        break;
      }

      case 'group_delete': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !group.members.includes(authedUserId) || !msg.msgId) break;
        for (const uid of group.members) {
          if (uid === authedUserId) continue;
          enqueueOrDeliver(uid, {
            type: 'group_delete',
            groupId,
            from: authedUserId,
            msgId: String(msg.msgId),
            ts: Date.now(),
          }, true);
        }
        sendJson(ws, { type: 'group_delete_ack', groupId, msgId: String(msg.msgId) });
        break;
      }

      // --- Typing / Recording voice indicator (ephemeral, 0 DB writes, 0 FCM) ---
      case 'typing': {
        if (!me) break;
        const isGroup = Boolean(msg.isGroup);
        const targetId = String(isGroup ? (msg.groupId || msg.to || '') : (msg.to || '')).trim();
        const mode = String(msg.mode || 'typing');
        if (!targetId || targetId === authedUserId) break;
        if (mode !== 'typing' && mode !== 'recording' && mode !== 'idle') break;
        const now = Date.now();
        const rateKey = `${isGroup ? 'g' : 'd'}:${targetId}`;
        const prevTs = lastTypingSentAt.get(rateKey) || 0;
        if (mode !== 'idle' && now - prevTs < 900) break;
        lastTypingSentAt.set(rateKey, now);
        if (lastTypingSentAt.size > 200) lastTypingSentAt.clear();

        if (isGroup) {
          const group = groups.get(targetId);
          if (!group || !group.members.includes(authedUserId)) break;
          const ev = {
            type: 'typing',
            isGroup: true,
            groupId: targetId,
            from: authedUserId,
            fromName: me.displayName,
            mode,
            ts: now,
          };
          for (const memberId of group.members) {
            if (memberId === authedUserId) continue;
            const peer = clients.get(memberId);
            if (peer && peer.ws.readyState === 1) sendJson(peer.ws, ev);
          }
        } else {
          if (!isKnownRecipient(targetId)) break;
          const peer = clients.get(targetId);
          if (peer && peer.ws.readyState === 1) {
            sendJson(peer.ws, {
              type: 'typing',
              isGroup: false,
              from: authedUserId,
              fromName: me.displayName,
              mode,
              ts: now,
            });
          }
        }
        break;
      }

      // --- Group Voice Rooms (Silent Discord-style entry, NO loud FCM ring push) ---
      case 'group_call_start': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !me || !group.members.includes(authedUserId)) break;
        touchGroup(group);

        let gc = findActiveCallForGroup(groupId);
        if (gc) {
          // Join already-active voice room instead of duplicating
          gc.participants.set(authedUserId, { userId: authedUserId, displayName: me.displayName, muted: false });
          if (gc.participants.size >= 2) gc.hadTwoOrMore = true;
          gc.lastFrameAt = Date.now();
          broadcastGroupCallState(gc, 'active', false);
          break;
        }

        let callId = String(msg.callId || crypto.randomBytes(8).toString('hex')).slice(0, 16).padEnd(16, '0');
        // Security: never overwrite an active group call belonging to another group
        if (activeGroupCalls.has(callId)) {
          callId = crypto.randomBytes(8).toString('hex');
        }
        const msgId = String(msg.msgId || `gcall_${callId}`);
        const participants = new Map();
        participants.set(authedUserId, { userId: authedUserId, displayName: me.displayName, muted: false });

        gc = {
          callId,
          groupId,
          msgId,
          initiatorId: authedUserId,
          initiatorName: me.displayName,
          participants,
          hadTwoOrMore: false,
          createdAt: Date.now(),
          lastFrameAt: Date.now(),
        };
        activeGroupCalls.set(callId, gc);
        // Silent voice room: update online members live (green "N в эфире" badge), zero loud ring push!
        broadcastGroupCallState(gc, 'active', false);
        break;
      }

      case 'group_call_join': {
        const callId = String(msg.callId || '').trim();
        const groupId = String(msg.groupId || '').trim();
        const gc = activeGroupCalls.get(callId) || (groupId ? findActiveCallForGroup(groupId) : null);
        if (!gc || !me) break;
        const group = groups.get(gc.groupId);
        if (!group || !group.members.includes(authedUserId)) break;

        gc.participants.set(authedUserId, { userId: authedUserId, displayName: me.displayName, muted: false });
        if (gc.participants.size >= 2) gc.hadTwoOrMore = true;
        gc.lastFrameAt = Date.now();
        broadcastGroupCallState(gc, 'active', false);
        break;
      }

      case 'group_call_mute': {
        const callId = String(msg.callId || '').trim();
        const gc = activeGroupCalls.get(callId);
        if (!gc) break;
        const p = gc.participants.get(authedUserId);
        if (p) {
          p.muted = Boolean(msg.muted);
          broadcastGroupCallState(gc, 'active', false);
        }
        break;
      }

      case 'group_call_leave': {
        const callId = String(msg.callId || '').trim();
        const gc = activeGroupCalls.get(callId);
        if (!gc) break;
        removeUserFromGroupCall(gc, authedUserId);
        break;
      }

      // --- 1-on-1 E2EE Calls ---
      case 'call_start': {
        if (++wsCallStartCount > MAX_CALL_STARTS_PER_MIN) break;
        const to = String(msg.to || '').trim();
        const rawCallId = String(msg.callId || '').slice(0, 16).padEnd(16, '0');
        if (!to || to === authedUserId || !me) break;
        if (!isKnownRecipient(to)) {
          sendJson(ws, { type: 'call_ringing', callId: rawCallId, to, peerOnline: false, pushSent: false });
          break;
        }
        // Security: prevent hijacking/overwriting another user's active callId
        const existingCall = activeCalls.get(rawCallId);
        if (existingCall && (existingCall.a !== authedUserId || existingCall.b !== to)) {
          sendJson(ws, { type: 'error', code: 'CALL_ID_CONFLICT', callId: rawCallId });
          break;
        }
        // Supersede any stale/reconnecting prior call between the same pair so redial never hits "busy"
        for (const [oldCid, oldSess] of activeCalls.entries()) {
          if (oldCid === rawCallId) continue;
          const sameCallerToPeer = oldSess.a === authedUserId && oldSess.b === to;
          const staleReverseCall = oldSess.b === authedUserId && oldSess.a === to &&
            (oldSess.accepted || callDisconnectTimers.has(`${oldCid}:${to}`));
          if (sameCallerToPeer || staleReverseCall) {
            clearAllTimersForCall(oldCid);
            activeCalls.delete(oldCid);
            const peerClient = clients.get(to);
            if (peerClient && peerClient.ws.readyState === 1) {
              sendJson(peerClient.ws, {
                type: 'call_hangup',
                callId: oldCid,
                from: authedUserId,
                reason: 'superseded_by_new_call',
                ts: Date.now(),
              });
            }
          }
        }
        activeCalls.set(rawCallId, {
          callId: rawCallId,
          a: authedUserId,
          b: to,
          accepted: Boolean(existingCall?.accepted),
          createdAt: existingCall?.createdAt || Date.now(),
          lastFrameAt: Date.now(),
        });
        const incomingPayload = {
          type: 'call_incoming',
          callId: rawCallId,
          from: authedUserId,
          fromName: me.displayName,
          fromCountry: me.countryCode,
          ephemeralPub: String(msg.ephemeralPub || ''),
          ephemeralSig: String(msg.ephemeralSig || ''),
          transport: String(msg.transport || 'WSS_E2EE_OPUS'),
          codecProfile: msg.codecProfile || null,
          sdpOffer: msg.sdpOffer || null,
          ts: Date.now(),
        };
        const resDeliver = enqueueOrDeliver(to, incomingPayload, false);
        // Always send high-priority FCM push in parallel for incoming calls (handles zombie WS too; client deduplicates by callId!)
        sendFcmDataPush(to, {
          event: 'call_incoming',
          callId: rawCallId,
          senderId: authedUserId,
          fromName: me.displayName,
          fromCountry: me.countryCode,
          ephemeralPub: incomingPayload.ephemeralPub,
          ephemeralSig: incomingPayload.ephemeralSig,
          codecProfile: incomingPayload.codecProfile ? JSON.stringify(incomingPayload.codecProfile) : '',
          ts: String(incomingPayload.ts),
        }, 35).catch((e) => console.error('[FCM call err]:', e?.message));
        sendJson(ws, {
          type: 'call_ringing',
          callId: rawCallId,
          to,
          peerOnline: resDeliver.deliveredOnline,
          pushSent: fcmTokens.has(to) || Boolean(fcmServiceAccount),
        });
        break;
      }

      case 'call_accept': {
        const callId = String(msg.callId || '');
        const session = activeCalls.get(callId);
        if (!session) {
          sendJson(ws, { type: 'call_hangup', callId, reason: 'call_already_ended', ts: Date.now() });
          break;
        }
        // Security: only the intended callee (session.b) may accept this call
        if (session.b !== authedUserId) break;
        const peerId = session.a;
        session.accepted = true;
        session.lastFrameAt = Date.now();
        enqueueOrDeliver(peerId, {
          type: 'call_accepted',
          callId,
          from: authedUserId,
          ephemeralPub: String(msg.ephemeralPub || ''),
          ephemeralSig: String(msg.ephemeralSig || ''),
          transport: String(msg.transport || 'WSS_E2EE_OPUS'),
          codecProfile: msg.codecProfile || null,
          sdpAnswer: msg.sdpAnswer || null,
          ts: Date.now(),
        }, false);
        break;
      }

      case 'call_ice': {
        const callId = String(msg.callId || '');
        const session = activeCalls.get(callId);
        if (!session || (session.a !== authedUserId && session.b !== authedUserId)) break;
        if (msg.candidate == null) break;
        const candStr = JSON.stringify(msg.candidate);
        if (candStr.length > 65536) break;
        const peerId = session.a === authedUserId ? session.b : session.a;
        addUsage(authedUserId, 'chat', candStr.length);
        enqueueOrDeliver(peerId, {
          type: 'call_ice',
          callId,
          from: authedUserId,
          candidate: msg.candidate,
        }, false);
        break;
      }

      case 'call_switch_transport': {
        const callId = String(msg.callId || '');
        const session = activeCalls.get(callId);
        if (!session || (session.a !== authedUserId && session.b !== authedUserId)) break;
        const peerId = session.a === authedUserId ? session.b : session.a;
        enqueueOrDeliver(peerId, {
          type: 'call_switch_transport',
          callId,
          from: authedUserId,
          transport: String(msg.transport || 'WSS_E2EE_OPUS'),
          codecProfile: msg.codecProfile || null,
        }, false);
        break;
      }

      case 'call_check': {
        const callId = String(msg.callId || '').trim();
        const isGroup = Boolean(msg.isGroupCall);
        if (!callId) break;
        if (isGroup) {
          const gc = activeGroupCalls.get(callId);
          if (gc) {
            const group = groups.get(gc.groupId);
            if (group && group.members.includes(authedUserId)) {
              clearGroupCallTimer(callId, authedUserId);
              if (!gc.participants.has(authedUserId)) {
                gc.participants.set(authedUserId, {
                  userId: authedUserId,
                  displayName: me?.displayName || 'Участник',
                  muted: Boolean(msg.muted),
                });
                if (gc.participants.size >= 2) gc.hadTwoOrMore = true;
                gc.lastFrameAt = Date.now();
                broadcastGroupCallState(gc, 'active', false);
              } else {
                gc.lastFrameAt = Date.now();
                sendJson(ws, serializeGroupCallState(gc, 'active'));
              }
            } else {
              sendJson(ws, { type: 'call_hangup', callId, reason: 'call_not_found', ts: Date.now() });
            }
          } else {
            sendJson(ws, { type: 'call_hangup', callId, reason: 'call_not_found', ts: Date.now() });
          }
          break;
        }
        const session = activeCalls.get(callId);
        if (!session || (session.a !== authedUserId && session.b !== authedUserId)) {
          sendJson(ws, { type: 'call_hangup', callId, reason: 'call_not_found', ts: Date.now() });
          break;
        }
        const peerId = session.a === authedUserId ? session.b : session.a;
        const peerOnline = Boolean(clients.get(peerId)?.ws?.readyState === 1);
        const peerReconnecting = callDisconnectTimers.has(`${callId}:${peerId}`);
        if (session.accepted && !peerOnline && !peerReconnecting) {
          clearAllTimersForCall(callId);
          activeCalls.delete(callId);
          sendJson(ws, { type: 'call_hangup', callId, reason: 'peer_disconnected', ts: Date.now() });
        } else {
          session.lastFrameAt = Date.now();
          sendJson(ws, { type: 'call_alive', callId, peerOnline, peerReconnecting, ts: Date.now() });
        }
        break;
      }

      case 'call_reject':
      case 'call_hangup': {
        const callId = String(msg.callId || '');
        const session = activeCalls.get(callId);
        if (!session || (session.a !== authedUserId && session.b !== authedUserId)) break;
        const peerId = session.a === authedUserId ? session.b : session.a;
        clearAllTimersForCall(callId);
        activeCalls.delete(callId);
        enqueueOrDeliver(peerId, {
          type: msg.type,
          callId,
          from: authedUserId,
          reason: String(msg.reason || ''),
          ts: Date.now(),
        }, false);
        break;
      }

      default:
        break;
    }
  });

  ws.on('close', () => {
    clearTimeout(authTimer);
    if (clientIp) {
      const nextCount = (ipWsCounts.get(clientIp) || 1) - 1;
      if (nextCount <= 0) ipWsCounts.delete(clientIp);
      else ipWsCounts.set(clientIp, nextCount);
    }
    if (!authedUserId) return;
    const current = clients.get(authedUserId);
    if (current && current.ws !== ws) {
      // Newer socket already authenticated for this user; never touch active calls!
      return;
    }
    if (current && current.ws === ws) {
      clients.delete(authedUserId);
      const prof = profiles.get(authedUserId);
      if (prof) {
        prof.updatedAt = Date.now();
        scheduleSave();
      }
    }
    // Give brief reconnect grace period instead of immediately killing active 1-on-1 calls
    const userIdClosed = authedUserId;
    for (const [cid, session] of activeCalls.entries()) {
      if (session.a === userIdClosed || session.b === userIdClosed) {
        const peerId = session.a === userIdClosed ? session.b : session.a;
        const timerKey = `${cid}:${userIdClosed}`;
        if (callDisconnectTimers.has(timerKey)) continue;
        if (session.accepted) {
          enqueueOrDeliver(peerId, {
            type: 'call_reconnecting',
            callId: cid,
            from: userIdClosed,
            graceSec: Math.round(CALL_RECONNECT_GRACE_MS / 1000),
            ts: Date.now(),
          }, false);
        }
        const graceMs = session.accepted ? CALL_RECONNECT_GRACE_MS : RING_RECONNECT_GRACE_MS;
        const t = setTimeout(() => {
          callDisconnectTimers.delete(timerKey);
          if (clients.has(userIdClosed)) return;
          if (!activeCalls.has(cid)) return;
          clearAllTimersForCall(cid);
          activeCalls.delete(cid);
          enqueueOrDeliver(peerId, {
            type: 'call_hangup',
            callId: cid,
            from: userIdClosed,
            reason: 'peer_disconnected',
            ts: Date.now(),
          }, false);
        }, graceMs);
        callDisconnectTimers.set(timerKey, t);
      }
    }
    // Give brief reconnect grace period for active group calls as well
    for (const gc of Array.from(activeGroupCalls.values())) {
      if (gc.participants.has(userIdClosed)) {
        const timerKey = `${gc.callId}:${userIdClosed}`;
        if (groupCallDisconnectTimers.has(timerKey)) continue;
        const t = setTimeout(() => {
          groupCallDisconnectTimers.delete(timerKey);
          if (clients.has(userIdClosed)) return;
          const liveGc = activeGroupCalls.get(gc.callId);
          if (liveGc && liveGc.participants.has(userIdClosed)) {
            removeUserFromGroupCall(liveGc, userIdClosed);
          }
        }, CALL_RECONNECT_GRACE_MS);
        groupCallDisconnectTimers.set(timerKey, t);
      }
    }
  });
});

// Cleanup stale calls, expired rate-limit buckets, and expired offline queues every 30s
setInterval(() => {
  const now = Date.now();
  refreshDateKeys(now);
  for (const [cid, session] of activeCalls.entries()) {
    if (now - session.lastFrameAt > 5 * 60 * 1000) {
      clearAllTimersForCall(cid);
      activeCalls.delete(cid);
      const expiredPayload = { type: 'call_hangup', callId: cid, reason: 'session_expired', ts: now };
      enqueueOrDeliver(session.a, expiredPayload, false);
      enqueueOrDeliver(session.b, expiredPayload, false);
    }
  }
  for (const [cid, gc] of Array.from(activeGroupCalls.entries())) {
    const waitingTooLong = !gc.hadTwoOrMore && (now - gc.createdAt > 2 * 60 * 1000);
    const silentTooLong = now - gc.lastFrameAt > 10 * 60 * 1000;
    if (waitingTooLong || silentTooLong) {
      clearAllTimersForGroupCall(cid);
      activeGroupCalls.delete(cid);
      broadcastGroupCallState(gc, 'ended', false);
    }
  }
  for (const [ip, bucket] of aiRateBuckets.entries()) {
    if (now > bucket.resetAt) aiRateBuckets.delete(ip);
  }
  for (const [ip, bucket] of ipRegBuckets.entries()) {
    if (now > bucket.resetAt) ipRegBuckets.delete(ip);
  }
  let queueDirty = false;
  for (const [uid, items] of offlineQueue.entries()) {
    const fresh = items.filter((item) => item && now - (item.ts || 0) < QUEUE_TTL_MS);
    if (fresh.length === 0) {
      offlineQueue.delete(uid);
      queueDirty = true;
    } else if (fresh.length !== items.length) {
      offlineQueue.set(uid, fresh);
      queueDirty = true;
    }
  }
  if (queueDirty) scheduleSave();
  pruneInactiveEntities(now);
}, 30000);

// Server-side WebSocket heartbeat every 20s to swiftly reap zombie/half-open proxy sockets
setInterval(() => {
  for (const ws of wss.clients) {
    if (ws.isAlive === false) {
      ws.terminate();
      continue;
    }
    ws.isAlive = false;
    try { ws.ping(); } catch {}
  }
}, 20000);

async function flushBeforeExit(signal) {
  console.log(`Received ${signal}: flushing state to Cloud Firestore...`);
  if (saveTimer) {
    clearTimeout(saveTimer);
    saveTimer = null;
  }
  try {
    lastUsageSaveAt = 0; // force persisting admin/usage counters before shutdown
    await saveCloudStore();
  } catch (err) {
    console.error('SIGTERM Firestore flush error:', err?.message || err);
  }
  process.exit(0);
}

process.on('SIGTERM', () => { flushBeforeExit('SIGTERM'); });
process.on('SIGINT', () => { flushBeforeExit('SIGINT'); });

async function startServer() {
  loadStore();
  await loadCloudStore();
  pruneInactiveEntities(Date.now());
  server.listen(PORT, '0.0.0.0', () => {
    console.log(`SemCall Relay v${SERVER_VERSION} listening on :${PORT} (region=${REGION}, fcm=${Boolean(fcmServiceAccount)}, cloudStore=${cloudStoreOk}, admin=${Boolean(adminUserId && ADMIN_PASSWORD_HASH)}, closedMode=${closedMode})`);
    if (PUBLIC_SELF_URL) {
      setInterval(async () => {
        if (!isInsidePingWindow(Date.now(), pingSchedule)) return;
        try {
          const resp = await fetchWithTimeout(`${PUBLIC_SELF_URL}/health`, {}, 5000);
          lastSelfPingAt = Date.now();
          lastSelfPingOk = Boolean(resp && resp.ok);
        } catch {
          lastSelfPingAt = Date.now();
          lastSelfPingOk = false;
        }
      }, SELF_PING_INTERVAL_MS);
    }
  });
}

startServer();
