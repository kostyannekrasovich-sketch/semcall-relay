import http from 'node:http';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { WebSocketServer } from 'ws';

const PORT = Number(process.env.PORT || 7860);
const REGION = process.env.SEMCALL_REGION || 'EU-Global';
const STORE_PATH = process.env.SEMCALL_STORE_PATH || path.join(process.env.TMPDIR || '/tmp', 'semcall_relay_store.json');
const MAX_QUEUE_PER_USER = 200;
const QUEUE_TTL_MS = 7 * 24 * 60 * 60 * 1000; // 7 days
const VOICE_FRAME_MAGIC = 0xA1;
const VOICE_HEADER_LEN = 17; // 1 byte magic + 16 bytes callId ASCII/hex
const MAX_VOICE_FRAME_BYTES = 1024;
const AI_PROXY_RATE_LIMIT_PER_MIN = 25;
const WS_JSON_RATE_LIMIT_PER_MIN = 180;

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

// Runtime state
const clients = new Map();       // userId -> { ws, userId, x25519Pub, ed25519Pub, displayName, countryCode, lastSeen }
const profiles = new Map();      // userId -> { userId, x25519Pub, ed25519Pub, displayName, countryCode, updatedAt }
const offlineQueue = new Map();  // userId -> Array<{ id, ts, payload }>
const activeCalls = new Map();   // callId16 -> { callId, a, b, createdAt, lastFrameAt }

function loadStore() {
  try {
    if (!fs.existsSync(STORE_PATH)) return;
    const raw = JSON.parse(fs.readFileSync(STORE_PATH, 'utf8'));
    if (Array.isArray(raw.profiles)) {
      for (const p of raw.profiles) {
        if (p?.userId) profiles.set(p.userId, p);
      }
    }
    const now = Date.now();
    if (raw.offlineQueue && typeof raw.offlineQueue === 'object') {
      for (const [uid, items] of Object.entries(raw.offlineQueue)) {
        if (!Array.isArray(items)) continue;
        const fresh = items.filter((item) => item && now - (item.ts || 0) < QUEUE_TTL_MS);
        if (fresh.length > 0) offlineQueue.set(uid, fresh.slice(-MAX_QUEUE_PER_USER));
      }
    }
  } catch {
    // Ignore corrupt store on fresh start
  }
}

let saveTimer = null;
function scheduleSave() {
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    try {
      const data = {
        profiles: Array.from(profiles.values()).slice(-5000),
        offlineQueue: Object.fromEntries(offlineQueue.entries()),
      };
      fs.writeFileSync(STORE_PATH, JSON.stringify(data), 'utf8');
    } catch {
      // Ephemeral container filesystem may restrict writes; in-memory still works
    }
  }, 1500);
}

loadStore();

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
      // Wrap raw 32-byte Ed25519 public key into SPKI DER header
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
  const queueId = eventObj.queueId || crypto.randomBytes(8).toString('hex');
  const wrapped = { ...eventObj, queueId };
  q.push({ id: queueId, ts: Date.now(), payload: wrapped });
  if (q.length > MAX_QUEUE_PER_USER) {
    q.splice(0, q.length - MAX_QUEUE_PER_USER);
  }
  offlineQueue.set(targetUserId, q);
  scheduleSave();
  return { deliveredOnline: false, queueId };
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

function ackQueuedItem(userId, queueId) {
  const q = offlineQueue.get(userId);
  if (!q) return;
  const next = q.filter((item) => item.id !== queueId);
  if (next.length === 0) {
    offlineQueue.delete(userId);
  } else {
    offlineQueue.set(userId, next);
  }
  scheduleSave();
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
      version: '1.1.0',
      region: REGION,
      uptimeSec: Math.floor(process.uptime()),
      onlineUsers: clients.size,
      activeCalls: activeCalls.size,
    }));
    return;
  }

  if (req.method === 'GET' && pathname === '/api/probe') {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({
      ok: true,
      serverTimeMs: Date.now(),
      region: REGION,
      wsPath: '/ws',
      supportsBinaryVoice: true,
      supportsAiProxy: true,
    }));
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
  perMessageDeflate: false, // Disable compression for lowest voice latency
});

wss.on('connection', (ws, req) => {
  if (req.socket) {
    req.socket.setNoDelay(true);
    req.socket.setKeepAlive(true, 15000);
  }

  const nonce = crypto.randomBytes(24).toString('hex');
  let authedUserId = null;
  let wsJsonCount = 0;
  let wsJsonWindowReset = Date.now() + 60_000;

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
    // Fast-path binary E2EE voice frame relay (zero JSON overhead)
    if (isBinary) {
      if (!authedUserId) return;
      const buf = Buffer.isBuffer(data) ? data : Buffer.from(data);
      if (buf.length <= VOICE_HEADER_LEN || buf.length > MAX_VOICE_FRAME_BYTES || buf[0] !== VOICE_FRAME_MAGIC) return;
      const callId = buf.subarray(1, VOICE_HEADER_LEN).toString('utf8');
      const session = activeCalls.get(callId);
      if (!session) return;
      let targetId = null;
      if (session.a === authedUserId) targetId = session.b;
      else if (session.b === authedUserId) targetId = session.a;
      else return;
      session.lastFrameAt = Date.now();
      const target = clients.get(targetId);
      if (target && target.ws.readyState === 1) {
        target.ws.send(buf, { binary: true, compress: false });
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
        region: REGION,
        serverTimeMs: Date.now(),
      });

      flushOfflineQueue(userId, ws);
      return;
    }

    const me = clients.get(authedUserId);
    if (me) me.lastSeen = Date.now();

    switch (msg.type) {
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
        enqueueOrDeliver(to, payload, true);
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
        const resDeliver = enqueueOrDeliver(to, payload, true);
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
        enqueueOrDeliver(to, {
          type: 'chat_delivered',
          from: authedUserId,
          msgId: String(msg.msgId),
          ts: Date.now(),
        }, false);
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

      case 'call_start': {
        const to = String(msg.to || '').trim();
        const rawCallId = String(msg.callId || '').slice(0, 16).padEnd(16, '0');
        if (!to || !me) break;
        activeCalls.set(rawCallId, {
          callId: rawCallId,
          a: authedUserId,
          b: to,
          createdAt: Date.now(),
          lastFrameAt: Date.now(),
        });
        const resDeliver = enqueueOrDeliver(to, {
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
        }, false);
        sendJson(ws, {
          type: 'call_ringing',
          callId: rawCallId,
          to,
          peerOnline: resDeliver.deliveredOnline,
        });
        break;
      }

      case 'call_accept': {
        const callId = String(msg.callId || '');
        const session = activeCalls.get(callId);
        if (!session) break;
        const peerId = session.a === authedUserId ? session.b : session.a;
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
        if (!session) break;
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
        if (!session) break;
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

      case 'call_reject':
      case 'call_hangup': {
        const callId = String(msg.callId || '');
        const session = activeCalls.get(callId);
        if (!session) break;
        const peerId = session.a === authedUserId ? session.b : session.a;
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
    if (current && current.ws === ws) {
      clients.delete(authedUserId);
    }
    // Terminate any active call where this user disconnected
    for (const [cid, session] of activeCalls.entries()) {
      if (session.a === authedUserId || session.b === authedUserId) {
        const peerId = session.a === authedUserId ? session.b : session.a;
        activeCalls.delete(cid);
        enqueueOrDeliver(peerId, {
          type: 'call_hangup',
          callId: cid,
          from: authedUserId,
          reason: 'peer_disconnected',
          ts: Date.now(),
        }, false);
      }
    }
  });
});

// Cleanup stale calls every 60s
setInterval(() => {
  const now = Date.now();
  for (const [cid, session] of activeCalls.entries()) {
    if (now - session.lastFrameAt > 5 * 60 * 1000) {
      activeCalls.delete(cid);
    }
  }
}, 60000);

server.listen(PORT, '0.0.0.0', () => {
  console.log(`SemCall Relay listening on :${PORT} (region=${REGION})`);
});
