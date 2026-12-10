// 调配台 HTTP 服务：零第三方依赖，Node >= 18 直接运行；容器内监听 0.0.0.0:8080。
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  LIMITS, EXAMPLE, analyzeConfig, validateConfig, computePeriod,
  findRound, findDrain, fireOp, runOps, enabledMask, exampleConfig,
} from './model.js';
import { Store, nowIso } from './store.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
export const PROJECT_ROOT = path.resolve(__dirname, '..');
const PUBLIC_DIR = path.join(PROJECT_ROOT, 'public');
const COQ_DIR = path.join(PROJECT_ROOT, 'coq');
const SAMPLES_DIR = path.join(PROJECT_ROOT, 'samples');
const DATA_DIR = process.env.DATA_DIR ? path.resolve(process.env.DATA_DIR) : path.join(PROJECT_ROOT, 'data');
const PORT = Number(process.env.PORT || 8080);
const HOST = process.env.HOST || '0.0.0.0';
const SWITCH_DEADLINE_MS = 2800; // 切换整体上限 3 秒（留余量）

const store = new Store(DATA_DIR);

// ---------- 样本目录 ----------
function loadSamples() {
  const out = [];
  try {
    for (const name of fs.readdirSync(SAMPLES_DIR)) {
      if (!name.endsWith('.json')) continue;
      try {
        const doc = JSON.parse(fs.readFileSync(path.join(SAMPLES_DIR, name), 'utf8'));
        if (doc && doc.config) out.push({ id: doc.id || name.replace(/\.json$/, ''), name: doc.name || name, description: doc.description || '', config: doc.config, expect: doc.expect || null });
      } catch (e) {
        console.error(`[samples] 跳过 ${name}: ${e.message}`);
      }
    }
  } catch { /* samples 目录可选 */ }
  return out;
}
const SAMPLES = loadSamples();

// ---------- 对外状态视图 ----------
function publicState() {
  const s = store.state;
  const edges = s.config.edges;
  const enabled = enabledMask(s.live.levels, edges, s.config.nodes);
  return {
    schema: s.schema,
    online: s.online,
    seeded: s.seeded,
    createdAt: s.createdAt,
    deployedAt: s.deployedAt,
    updatedAt: s.updatedAt,
    dataDir: DATA_DIR,
    config: s.config,
    period: s.period,
    live: { ...s.live, enabled },
    history: s.history.slice(-LIMITS.historyMax),
    lastSwitch: s.lastSwitch,
    stats: s.stats,
    audit: s.audit.slice(0, 60),
    limits: LIMITS,
    samples: SAMPLES.map(({ id, name, description, expect }) => ({ id, name, description, expect })),
    serverTime: nowIso(),
  };
}

// ---------- HTTP 工具 ----------
function sendJson(res, status, obj, headers = {}) {
  const body = JSON.stringify(obj);
  res.writeHead(status, {
    'content-type': 'application/json; charset=utf-8',
    'cache-control': 'no-store',
    ...headers,
  });
  res.end(body);
}

function readBody(req, maxBytes = 1_048_576) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on('data', (c) => {
      size += c.length;
      if (size > maxBytes) { reject(new Error('body-too-large')); req.destroy(); return; }
      chunks.push(c);
    });
    req.on('end', () => {
      if (!chunks.length) return resolve({});
      try { resolve(JSON.parse(Buffer.concat(chunks).toString('utf8'))); }
      catch (e) { reject(new Error('bad-json')); }
    });
    req.on('error', reject);
  });
}

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.ico': 'image/x-icon',
  '.png': 'image/png',
  '.md': 'text/markdown; charset=utf-8',
  '.v': 'text/plain; charset=utf-8',
  '.log': 'text/plain; charset=utf-8',
  '.sh': 'text/x-shellscript; charset=utf-8',
};

function serveStatic(req, res, urlPath) {
  let rel = decodeURIComponent(urlPath);
  if (rel === '/') rel = '/index.html';
  const filePath = path.normalize(path.join(PUBLIC_DIR, rel));
  if (!filePath.startsWith(PUBLIC_DIR + path.sep) && filePath !== PUBLIC_DIR) {
    res.writeHead(403); return res.end('forbidden');
  }
  fs.readFile(filePath, (err, data) => {
    if (err) { res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' }); return res.end('not found'); }
    res.writeHead(200, { 'content-type': MIME[path.extname(filePath)] || 'application/octet-stream' });
    res.end(data);
  });
}

function serveProofFile(res, name) {
  const allow = new Set(['FifoProof.v', 'verification.log', 'Makefile', 'verify.sh', 'README.md']);
  if (!allow.has(name)) return sendJson(res, 404, { ok: false, error: 'unknown-proof-file' });
  const fp = path.join(COQ_DIR, name);
  fs.readFile(fp, (err, data) => {
    if (err) { res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' }); return res.end(`missing ${name}`); }
    res.writeHead(200, { 'content-type': MIME[path.extname(name)] || 'text/plain; charset=utf-8' });
    res.end(data);
  });
}

function proofStatus() {
  const logPath = path.join(COQ_DIR, 'verification.log');
  let log = '';
  try { log = fs.readFileSync(logPath, 'utf8'); } catch { /* 尚未生成 */ }
  const coqcMatch = log.match(/Coq Proof Assistant[^\n]*version\s+([0-9.]+[^\n]*)/i)
    || log.match(/coqc\s+([0-9][0-9.]*)/i);
  const okMarker = /COQ_VERIFY_OK/.test(log);
  const closed = /Closed under the global context/.test(log);
  const noAxiom = !/Axioms?:\s*(?!none)/i.test(log) && /Closed under the global context/.test(log);
  let source = null;
  try { source = fs.readFileSync(path.join(COQ_DIR, 'FifoProof.v'), 'utf8'); } catch { /* ignore */ }
  return {
    verified: okMarker && closed,
    marker: okMarker ? 'COQ_VERIFY_OK' : null,
    coqVersion: coqcMatch ? coqcMatch[1].trim() : null,
    closedUnderGlobalContext: closed,
    noAxiom: noAxiom,
    logBytes: log.length,
    logTail: log.slice(-4000),
    sourcePresent: !!source,
    sourceLines: source ? source.split('\n').length : 0,
  };
}

// ---------- 业务动作 ----------

function handleDeploy(body) {
  const configInput = body.config ?? body;
  const analyzed = analyzeConfig(configInput, { budgetMs: 2500 });
  if (!analyzed.ok) {
    const entry = store.addAudit('deploy', false, `上线被拒：${analyzed.stage}`, analyzed.detail || analyzed.code, {
      code: analyzed.code, errors: analyzed.errors,
    });
    store.save();
    return { status: 422, body: { ok: false, stage: analyzed.stage, code: analyzed.code, detail: analyzed.detail || null, errors: analyzed.errors || null, auditEntry: entry } };
  }
  const s = store.state;
  s.config = analyzed.config;
  s.period = {
    counts: analyzed.period.counts,
    total: analyzed.period.total,
    ratios: analyzed.period.ratios,
    sequence: analyzed.period.sequence,
    searchMs: analyzed.period.searchMs,
  };
  s.live = { levels: new Array(analyzed.config.edges.length).fill(0), steps: 0, lastOp: null };
  s.history = [];
  s.lastSwitch = null;
  s.online = true;
  s.deployedAt = nowIso();
  s.stats.deploys = (s.stats.deploys || 0) + 1;
  store.addAudit('deploy', true, `配置上线：${analyzed.config.nodes} 算子 / ${analyzed.config.edges.length} FIFO，周期 ${analyzed.period.counts.join('·')}（${analyzed.period.total} 步），单轮序列 ${analyzed.period.sequence.join(',')}`, {
    counts: analyzed.period.counts, sequence: analyzed.period.sequence,
  });
  store.save();
  return { status: 200, body: { ok: true, state: publicState() } };
}

function handleStep(body) {
  const op = body.op ?? body.operator;
  const s = store.state;
  const n = s.config.nodes;
  if (!Number.isInteger(op) || op < 0 || op >= n) {
    return { status: 400, body: { ok: false, code: 'bad-op', detail: `算子编号必须是 0～${n - 1} 的整数` } };
  }
  const res = fireOp(s.live.levels, op, s.config.edges);
  if (!res.ok) {
    return { status: 409, body: { ok: false, code: res.code, detail: res.detail, op, levels: s.live.levels } };
  }
  s.live.levels = res.levels;
  s.live.steps += 1;
  s.live.lastOp = op;
  s.history.push(op);
  if (s.history.length > LIMITS.historyMax) s.history.splice(0, s.history.length - LIMITS.historyMax);
  s.stats.stepFired += 1;
  store.save();
  return { status: 200, body: { ok: true, op, step: { op, levels: res.levels }, state: publicState() } };
}

function handleSequence(body) {
  let ops = body.ops ?? body.sequence ?? body.path;
  if (typeof ops === 'string') ops = ops.split(/[\s,，、]+/).filter(Boolean).map(Number);
  if (!Array.isArray(ops) || ops.length === 0) {
    return { status: 400, body: { ok: false, code: 'bad-sequence', detail: 'ops 必须是非空算子编号数组' } };
  }
  if (ops.length > 1024) return { status: 400, body: { ok: false, code: 'sequence-too-long', detail: '单次序列最多 1024 步' } };
  const n = store.state.config.nodes;
  for (const op of ops) {
    if (!Number.isInteger(op) || op < 0 || op >= n) {
      return { status: 400, body: { ok: false, code: 'bad-op', detail: `序列含非法算子编号 ${String(op)}（合法 0～${n - 1}）` } };
    }
  }
  const s = store.state;
  const result = runOps(s.live.levels, ops, s.config.edges);
  const executedOps = result.executed.map((t) => t.op);
  s.live.levels = result.levels;
  s.live.steps += executedOps.length;
  if (executedOps.length) s.live.lastOp = executedOps[executedOps.length - 1];
  s.history.push(...executedOps);
  if (s.history.length > LIMITS.historyMax) s.history.splice(0, s.history.length - LIMITS.historyMax);
  s.stats.sequenceRuns += 1;
  store.addAudit('sequence', result.completed,
    result.completed ? `执行序列 [${ops.join(',')}] 全部合法` : `序列 [${ops.join(',')}] 在第 ${result.stoppedAt + 1} 步（算子 ${result.op}）被拒：${result.reason?.detail || result.reason?.code}`,
    { requested: ops, executed: executedOps, completed: result.completed, stoppedAt: result.stoppedAt ?? null });
  store.save();
  return {
    status: result.completed ? 200 : 200,
    body: {
      ok: result.completed, completed: result.completed,
      executed: result.executed, executedOps,
      stoppedAt: result.stoppedAt ?? null,
      rejection: result.completed ? null : { op: result.op, code: result.reason?.code, detail: result.reason?.detail },
      finalLevels: result.levels,
      state: publicState(),
    },
  };
}

function handleReset() {
  const s = store.state;
  s.live = { levels: new Array(s.config.edges.length).fill(0), steps: 0, lastOp: null };
  s.history = [];
  store.addAudit('reset', true, '清零：所有 FIFO 回到空态', null);
  store.save();
  return { status: 200, body: { ok: true, state: publicState() } };
}

/**
 * 容量收缩切换协议（严格按题目）：
 *  1) 新容量逐边为 1..256 且 1 <= c'_e <= 现值 c_e（题目“1～现值”）；
 *  2) 新容量下空态必须仍能跑通最小周期的一轮（复用现周期计数）；
 *  3) 旧容量下 BFS 求最少步合法排空，使在途全部 <= 新值；
 *  4) 提交排空轨迹 + 切换容量 + 新单轮序列；任何失败只记审计、不改原态。
 */
function handleCapacity(body) {
  const started = Date.now();
  let caps = body.caps ?? body.capacities ?? body.capacity;
  if (typeof caps === 'string') caps = caps.split(/[\s,，、]+/).filter(Boolean).map(Number);
  const s = store.state;
  const edges = s.config.edges;
  const m = edges.length;

  // 1) 合法性
  if (!Array.isArray(caps) || caps.length !== m) {
    store.addAudit('capacity-reject', false, `容量切换被拒：容量数组长度应为 ${m}`, { caps });
    store.save();
    return { status: 400, body: { ok: false, code: 'invalid-capacity', detail: `caps 必须是长度 ${m} 的数组`, state: publicState() } };
  }
  for (let i = 0; i < m; i++) {
    const c = caps[i];
    const cur = edges[i].c;
    if (!Number.isInteger(c) || c < LIMITS.capMin || c > LIMITS.capMax) {
      store.addAudit('capacity-reject', false, `容量切换被拒：边 ${i} 新容量 ${String(c)} 超出 ${LIMITS.capMin}～${LIMITS.capMax}`, { caps });
      store.save();
      return { status: 422, body: { ok: false, code: 'invalid-capacity', edge: i, detail: `边 ${i} 的新容量必须是 ${LIMITS.capMin}～${LIMITS.capMax} 的整数`, state: publicState() } };
    }
    if (c > cur) {
      store.addAudit('capacity-reject', false, `容量切换被拒：边 ${i} 要求 ${c} 大于现值 ${cur}（本台仅接受 1～现值 的收缩/持平）`, { caps, currentCaps: edges.map((e) => e.c) });
      store.save();
      return { status: 422, body: { ok: false, code: 'capacity-increase-not-allowed', edge: i, detail: `边 ${i} 新容量 ${c} 大于当前容量 ${cur}；按题意新容量范围为 1～现值`, state: publicState() } };
    }
  }

  const same = caps.every((c, i) => c === edges[i].c);
  const deadline = started + SWITCH_DEADLINE_MS;
  const newEdges = edges.map((e, i) => ({ ...e, c: caps[i] }));

  // 2) 新容量空态可行性（周期计数只取决于速率，容量不影响平衡方程）
  const counts = s.period.counts;
  if (!Array.isArray(counts) || counts.length !== s.config.nodes) {
    return { status: 409, body: { ok: false, code: 'no-period', detail: '当前上线配置没有有效周期，不能切换容量', state: publicState() } };
  }
  const admission = findRound(counts, newEdges, { deadline });
  if (admission.status !== 'ok') {
    s.stats.switchesReject += 1;
    const title = admission.status === 'none'
      ? `容量 [${caps.join(',')}] 下空态无法跑通一轮，切换退回原态`
      : `容量 [${caps.join(',')}] 可行性搜索预算耗尽（${admission.status}），切换退回原态`;
    store.addAudit('capacity-reject', false, title, {
      caps, currentCaps: edges.map((e) => e.c), admission: { status: admission.status, nodes: admission.nodes, ms: admission.ms },
      elapsedMs: Date.now() - started,
    });
    store.save();
    return {
      status: 422,
      body: {
        ok: false, code: admission.status === 'none' ? 'round-infeasible' : `search-${admission.status}`,
        stage: 'admission', caps,
        detail: admission.status === 'none'
          ? `新容量 [${caps.join(',')}] 下，按周期计数 (${counts.join(',')}) 穷尽所有顺序都无法从空态跑通一轮（会卡死/超容）；原容量与在途状态保持不变`
          : '新容量可行性在 3 秒预算内未完成，为安全起见退回原态',
        search: { status: admission.status, nodes: admission.nodes, ms: admission.ms },
        elapsedMs: Date.now() - started,
        state: publicState(),
      },
    };
  }

  // 3) 旧容量下最少步排空到在途 <= 新值
  const drain = findDrain(s.live.levels, edges, caps, { deadline });
  if (drain.status !== 'ok') {
    s.stats.switchesReject += 1;
    store.addAudit('capacity-reject', false,
      `容量 [${caps.join(',')}] 排空失败（${drain.status}），切换退回原态`,
      { caps, drain: { status: drain.status, nodes: drain.nodes, ms: drain.ms }, elapsedMs: Date.now() - started });
    store.save();
    return {
      status: 422,
      body: {
        ok: false, code: `drain-${drain.status}`, stage: 'drain', caps,
        detail: `在旧容量下未能在预算内找到排空路径（${drain.status}）；原态不变`,
        drain: { status: drain.status, nodes: drain.nodes, ms: drain.ms },
        elapsedMs: Date.now() - started,
        state: publicState(),
      },
    };
  }

  // 4) 提交（所有计算已完成，此处只做一次状态替换 + 一次落盘）
  const fromCaps = edges.map((e) => e.c);
  const drainOps = drain.sequence;
  s.live.levels = drain.finalLevels;
  s.live.steps += drainOps.length;
  if (drainOps.length) s.live.lastOp = drainOps[drainOps.length - 1];
  s.history.push(...drainOps);
  if (s.history.length > LIMITS.historyMax) s.history.splice(0, s.history.length - LIMITS.historyMax);
  s.config = { nodes: s.config.nodes, edges: newEdges };
  s.period = {
    ...s.period,
    sequence: admission.sequence,
    searchMs: admission.ms,
  };
  const switchRecord = {
    at: nowIso(),
    fromCaps,
    toCaps: caps.slice(),
    sameCapacity: same,
    drainSequence: drainOps,
    drainLength: drain.length,
    drainTrace: drain.trace,
    finalLevels: drain.finalLevels,
    newRoundSequence: admission.sequence,
    drainMs: drain.ms,
    admissionMs: admission.ms,
    elapsedMs: Date.now() - started,
  };
  s.lastSwitch = switchRecord;
  s.stats.switchesOk += 1;
  store.addAudit('capacity-ok', true,
    `容量 ${fromCaps.join(',')} → [${caps.join(',')}]：最少 ${drain.length} 步排空 [${drainOps.join(',') || '（已达标）'}]，停在 (${drain.finalLevels.join(',')})，已切换并生成新单轮序列 [${admission.sequence.join(',')}]`,
    switchRecord,
  );
  store.save();
  return { status: 200, body: { ok: true, switch: switchRecord, state: publicState() } };
}

// ---------- 路由 ----------
const server = http.createServer(async (req, res) => {
  const t0 = Date.now();
  const url = new URL(req.url, 'http://localhost');
  const p = url.pathname;
  try {
    if (req.method === 'GET' && p === '/api/health') {
      return sendJson(res, 200, {
        ok: true, service: 'solo-fifo-console', version: '1.0.0',
        time: nowIso(), uptimeS: Math.round(process.uptime()),
        memoryRssMB: Math.round(process.memoryUsage().rss / 1048576),
        dataDir: DATA_DIR, coq: proofStatus().verified,
      });
    }
    if (req.method === 'GET' && p === '/api/state') return sendJson(res, 200, { ok: true, state: publicState() });
    if (req.method === 'GET' && p === '/api/limits') return sendJson(res, 200, { ok: true, limits: LIMITS });
    if (req.method === 'GET' && p === '/api/samples') return sendJson(res, 200, { ok: true, samples: SAMPLES });
    if (req.method === 'GET' && p === '/api/proof') return sendJson(res, 200, { ok: true, proof: proofStatus() });
    if (req.method === 'GET' && p.startsWith('/api/proof/file/')) {
      return serveProofFile(res, decodeURIComponent(p.slice('/api/proof/file/'.length)));
    }

    if (req.method === 'POST' && p === '/api/analyze') {
      const body = await readBody(req);
      const r = analyzeConfig(body.config ?? body, { budgetMs: 2500 });
      return sendJson(res, r.ok ? 200 : 422, { ok: r.ok, result: r });
    }
    if (req.method === 'POST' && p === '/api/deploy') {
      const body = await readBody(req);
      const r = handleDeploy(body);
      return sendJson(res, r.status, r.body);
    }
    if (req.method === 'POST' && p === '/api/step') {
      const body = await readBody(req);
      const r = handleStep(body);
      return sendJson(res, r.status, r.body);
    }
    if (req.method === 'POST' && p === '/api/sequence') {
      const body = await readBody(req);
      const r = handleSequence(body);
      return sendJson(res, r.status, r.body);
    }
    if (req.method === 'POST' && p === '/api/reset') {
      await readBody(req).catch(() => ({}));
      const r = handleReset();
      return sendJson(res, r.status, r.body);
    }
    if (req.method === 'POST' && p === '/api/capacity') {
      const body = await readBody(req);
      const r = handleCapacity(body);
      return sendJson(res, r.status, r.body);
    }

    if (p.startsWith('/api/')) return sendJson(res, 404, { ok: false, code: 'no-route', path: p });
    if (req.method === 'GET') return serveStatic(req, res, p);
    res.writeHead(405); res.end('method not allowed');
  } catch (err) {
    if (err.message === 'bad-json') return sendJson(res, 400, { ok: false, code: 'bad-json', detail: '请求体不是合法 JSON' });
    if (err.message === 'body-too-large') return sendJson(res, 413, { ok: false, code: 'body-too-large' });
    console.error('[server] handler error:', err);
    if (!res.headersSent) sendJson(res, 500, { ok: false, code: 'internal', detail: String(err && err.message || err) });
  } finally {
    if (p.startsWith('/api/')) console.log(`[api] ${req.method} ${p} ${res.statusCode} ${Date.now() - t0}ms`);
  }
});

server.requestTimeout = 10_000;
server.headersTimeout = 10_000;

const isMain = process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href;
if (isMain || process.env.SOLO_SERVER_ENTRY === '1') {
  server.listen(PORT, HOST, () => {
    console.log(`[solo-fifo-console] listening on http://${HOST}:${PORT} (data=${DATA_DIR}, samples=${SAMPLES.length}, coqVerified=${proofStatus().verified})`);
  });
}

export { server, store, publicState, proofStatus, DATA_DIR, PORT };
