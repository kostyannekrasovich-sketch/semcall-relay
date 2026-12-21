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
const VOICE_HEADER_LEN = 17; // 1 byte magic + 16 bytes callId ASCII/hex
const MAX_VOICE_FRAME_BYTES = 1024;
const AI_PROXY_RATE_LIMIT_PER_MIN = 25;
const WS_JSON_RATE_LIMIT_PER_MIN = 240;

const aiRateBuckets = new Map(); // ip -> { count, resetAt }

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
 * Safe for returning friends: devices keep E2EE keys locally and automatically
 * re-register profile/FCM and sync groups on next open.
 */
function pruneInactiveEntities(now = Date.now()) {
  let prunedAccounts = 0;
  let prunedGroups = 0;

  // 1. Prune inactive offline accounts (> 7 days since last activity & no pending offline queue)
  for (const [uid, prof] of Array.from(profiles.entries())) {
    if (clients.has(uid)) continue;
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

  if (prunedAccounts > 0 || prunedGroups > 0) {
    console.log(`Auto-pruned inactive entities (>7d): accounts=${prunedAccounts}, groups=${prunedGroups}`);
    scheduleSave();
  }
  return { prunedAccounts, prunedGroups };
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
    cloudStoreOk = true;
    console.log(`Cloud Firestore loaded: profiles=${profiles.size}, fcmTokens=${fcmTokens.size}, groups=${groups.size}, queuedUsers=${offlineQueue.size}`);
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
    await firestoreWriteJsonDoc('relay_core', coreObj, accessToken);
    await firestoreWriteJsonDoc('relay_queue', { offlineQueue: prunedQueue }, accessToken);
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
    ws.send(JSON.stringify(obj));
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
  res.setHeader('Access-Control-Allow-Origin', '*');
  res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
  res.setHeader('Access-Control-Allow-Headers', 'Content-Type, X-AI-Api-Key, Authorization');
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
      version: '2.3.2',
      region: REGION,
      uptimeSec: Math.floor(process.uptime()),
      onlineUsers: clients.size,
      activeCalls: activeCalls.size,
      activeGroupCalls: activeGroupCalls.size,
      groups: groups.size,
      profiles: profiles.size,
      inactiveTtlDays: 7,
      fcmConfigured: Boolean(fcmServiceAccount),
      fcmTokensCount: fcmTokens.size,
      cloudStoreOk,
    }));
    return;
  }

  if (req.method === 'GET' && pathname === '/api/probe') {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({
      ok: true,
      version: '2.3.2',
      serverTimeMs: Date.now(),
      region: REGION,
      wsPath: '/ws',
      supportsBinaryVoice: true,
      supportsGroupCalls: true,
      supportsFcm: Boolean(fcmServiceAccount),
      cloudStoreOk,
      supportsAiProxy: true,
    }));
    return;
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
    const clientIp = String(req.headers['x-forwarded-for'] || req.socket?.remoteAddress || 'unknown').split(',')[0].trim();
    if (!checkAiRateLimit(clientIp)) {
      res.writeHead(429, { 'Content-Type': 'application/json; charset=utf-8' });
      res.end(JSON.stringify({ ok: false, error: 'Rate limit exceeded' }));
      return;
    }
    try {
      const body = await readJsonBody(req, 256 * 1024);
      const targetUrlStr = String(body.providerUrl || '').trim();
      const apiKey = String(req.headers['x-ai-api-key'] || '').trim();

      if (!targetUrlStr || !apiKey) {
        res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
        res.end(JSON.stringify({ ok: false, error: 'Missing providerUrl or X-AI-Api-Key header' }));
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

      const forwardPayload = {
        model: body.model,
        messages: body.messages,
        temperature: typeof body.temperature === 'number' ? body.temperature : 0.2,
        max_tokens: typeof body.max_tokens === 'number' ? body.max_tokens : 700,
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
  let authedUserId = null;
  let wsJsonCount = 0;
  let wsJsonWindowReset = Date.now() + 60_000;
  let lastDeadCallNoticeAt = 0;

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
    // Fast-path binary E2EE voice frame relay (1-on-1 0xA1 & group 0xA2)
    if (isBinary) {
      if (!authedUserId) return;
      const buf = Buffer.isBuffer(data) ? data : Buffer.from(data);
      if (buf.length <= VOICE_HEADER_LEN || buf.length > MAX_VOICE_FRAME_BYTES) return;
      const magic = buf[0];
      const callId = buf.subarray(1, VOICE_HEADER_LEN).toString('utf8');

      if (magic === VOICE_FRAME_MAGIC) {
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
        const target = clients.get(targetId);
        if (target && target.ws.readyState === 1) {
          target.ws.send(buf, { binary: true, compress: false });
        }
        return;
      }

      if (magic === GROUP_VOICE_FRAME_MAGIC) {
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
        for (const peerId of gc.participants.keys()) {
          if (peerId === authedUserId) continue;
          const target = clients.get(peerId);
          if (target && target.ws.readyState === 1) {
            target.ws.send(buf, { binary: true, compress: false });
          }
        }
        return;
      }
      return;
    }

    const nowWindow = Date.now();
    if (nowWindow > wsJsonWindowReset) {
      wsJsonCount = 0;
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

      clearTimeout(authTimer);
      authedUserId = userId;

      const existing = clients.get(userId);
      if (existing && existing.ws !== ws && existing.ws.readyState === 1) {
        existing.ws.close(4000, 'Replaced by new connection');
      }

      const profile = {
        userId,
        x25519Pub,
        ed25519Pub,
        displayName: String(displayName || 'SemCall User').slice(0, 40),
        countryCode: String(countryCode || 'RU').slice(0, 4).toUpperCase(),
        updatedAt: Date.now(),
      };
      profiles.set(userId, profile);
      clients.set(userId, { ws, ...profile, lastSeen: Date.now() });
      scheduleSave();

      sendJson(ws, {
        type: 'auth_ok',
        userId,
        version: '2.3.2',
        region: REGION,
        serverTimeMs: Date.now(),
        fcmConfigured: Boolean(fcmServiceAccount),
        fcmTokenRegistered: fcmTokens.has(userId),
        cloudStoreOk,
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
        profiles.set(authedUserId, {
          userId: authedUserId,
          x25519Pub: me.x25519Pub,
          ed25519Pub: me.ed25519Pub,
          displayName: me.displayName,
          countryCode: me.countryCode,
          updatedAt: Date.now(),
        });
        scheduleSave();
        sendJson(ws, { type: 'profile_updated', ok: true });
        break;
      }

      case 'presence_query': {
        const peerIds = Array.isArray(msg.peerIds) ? msg.peerIds.slice(0, 100) : [];
        const statuses = peerIds.map((pid) => {
          const online = clients.get(pid);
          const prof = profiles.get(pid);
          return {
            userId: pid,
            online: Boolean(online && online.ws.readyState === 1),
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
        const to = String(msg.to || '').trim();
        if (!to || to === authedUserId || !me) break;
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
        if (!to || !msg.ciphertext || !msg.nonce || !msg.msgId) break;
        const payload = {
          type: 'chat_msg',
          from: authedUserId,
          msgId: String(msg.msgId),
          ciphertext: String(msg.ciphertext),
          nonce: String(msg.nonce),
          seq: Number(msg.seq || 0),
          ts: Number(msg.ts || Date.now()),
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
        if (!to) break;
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
        if (!to || !msg.msgId || !msg.ciphertext || !msg.nonce) break;
        enqueueOrDeliver(to, {
          type: 'chat_edit',
          from: authedUserId,
          msgId: String(msg.msgId),
          ciphertext: String(msg.ciphertext),
          nonce: String(msg.nonce),
          ts: Number(msg.ts || Date.now()),
        }, true);
        sendJson(ws, { type: 'chat_edit_ack', msgId: String(msg.msgId) });
        break;
      }

      case 'chat_delete': {
        const to = String(msg.to || '').trim();
        if (!to || !msg.msgId) break;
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
        touchGroup(group);
        const payload = {
          type: 'group_msg',
          groupId,
          from: authedUserId,
          fromName: me?.displayName || 'Участник',
          msgId: String(msg.msgId),
          ciphertext: String(msg.ciphertext),
          nonce: String(msg.nonce),
          seq: Number(msg.seq || 0),
          ts: Number(msg.ts || Date.now()),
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
        for (const uid of group.members) {
          if (uid === authedUserId) continue;
          enqueueOrDeliver(uid, {
            type: 'group_edit',
            groupId,
            from: authedUserId,
            msgId: String(msg.msgId),
            ciphertext: String(msg.ciphertext),
            nonce: String(msg.nonce),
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

      // --- Group Audio Calls (Multi-party E2EE) ---
      case 'group_call_start': {
        const groupId = String(msg.groupId || '').trim();
        const group = groups.get(groupId);
        if (!group || !me || !group.members.includes(authedUserId)) break;
        touchGroup(group);

        let gc = findActiveCallForGroup(groupId);
        if (gc) {
          // Join already-active group call instead of duplicating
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
        broadcastGroupCallState(gc, 'active', true);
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
        const to = String(msg.to || '').trim();
        const rawCallId = String(msg.callId || '').slice(0, 16).padEnd(16, '0');
        if (!to || to === authedUserId || !me) break;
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
        const peerId = session.a === authedUserId ? session.b : session.a;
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
    if (!authedUserId) return;
    const current = clients.get(authedUserId);
    if (current && current.ws !== ws) {
      // Newer socket already authenticated for this user; never touch active calls!
      return;
    }
    if (current && current.ws === ws) {
      clients.delete(authedUserId);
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
    console.log(`SemCall Relay v2.3.2 listening on :${PORT} (region=${REGION}, fcm=${Boolean(fcmServiceAccount)}, cloudStore=${cloudStoreOk})`);
  });
}

startServer();
