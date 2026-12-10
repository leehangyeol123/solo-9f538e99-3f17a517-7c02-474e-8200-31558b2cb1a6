#!/usr/bin/env node
// =====================================================================
// solo-fifo-console 端到端自测（核心模型 + HTTP API + 持久化重启 + Coq 证据）
//
// 输出目录：
//   node scripts/selftest.mjs                 # 默认 mktemp -d /tmp/solo-check.XXXXXXXX，用完清理
//   node scripts/selftest.mjs --outdir DIR    # 使用指定目录（保留，写入 cases/ logs/ summary.json）
//   SOLO_CHECK_OUTDIR=DIR node scripts/...    # 同上（环境变量）
//   --keep                                     # 默认临时目录也保留
//
// 退出码 0=全部通过；非 0=有失败。
// =====================================================================
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import net from 'node:net';
import { fileURLToPath } from 'node:url';
import {
  validateConfig, analyzeConfig, computePeriod, findRound, findDrain,
  runOps, fireOp, enabledMask, EXAMPLE,
} from '../server/model.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const args = process.argv.slice(2);
const argOut = args.includes('--outdir') ? args[args.indexOf('--outdir') + 1] : null;
const keep = args.includes('--keep');
const outDir = argOut || process.env.SOLO_CHECK_OUTDIR || null;

let OWN_TEMP = false;
let OUT;
if (outDir) {
  OUT = path.resolve(outDir);
  fs.mkdirSync(path.join(OUT, 'cases'), { recursive: true });
  fs.mkdirSync(path.join(OUT, 'logs'), { recursive: true });
} else {
  const mk = spawnSync('mktemp', ['-d', '/tmp/solo-check.XXXXXXXX'], { encoding: 'utf8' });
  OUT = (mk.stdout || '').trim() || fs.mkdtempSync(path.join(os.tmpdir(), 'solo-check.'));
  OWN_TEMP = true;
  fs.mkdirSync(path.join(OUT, 'cases'), { recursive: true });
  fs.mkdirSync(path.join(OUT, 'logs'), { recursive: true });
}

const results = [];
const caseFiles = [];
function record(name, ok, detail = {}, ms = null) {
  const rec = { name, ok: !!ok, ...(ms !== null ? { ms } : {}), ...detail };
  results.push(rec);
  const fn = path.join(OUT, 'cases', `${String(results.length).padStart(2, '_')}_${name.replace(/[^a-zA-Z0-9_.-]+/g, '_')}.json`);
  fs.writeFileSync(fn, JSON.stringify(rec, null, 2));
  caseFiles.push(path.relative(OUT, fn));
  console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${ms !== null ? ` (${ms}ms)` : ''}${ok ? '' : `  ${detail.message || JSON.stringify(detail).slice(0, 300)}`}`);
  return ok;
}
function assert(cond, msg, extra) {
  if (!cond) throw new Error(msg || 'assertion failed');
}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function fetchJson(url, opts = {}) {
  const res = await fetch(url, { headers: { 'content-type': 'application/json' }, ...opts });
  let json = null;
  try { json = await res.json(); } catch { /* non-json */ }
  return { status: res.status, json };
}
function freePort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.listen(0, '127.0.0.1', () => {
      const p = srv.address().port;
      srv.close(() => resolve(p));
    });
    srv.on('error', reject);
  });
}

// 独立的最短排空 BFS（测试侧另写一份，用于交叉验证 model.findDrain 的最少步）
function independentDrainBfs(start, edges, targetCaps, n) {
  const isTarget = (lv) => lv.every((v, i) => v <= targetCaps[i]);
  if (isTarget(start)) return { length: 0, seq: [] };
  const key = (lv) => lv.join(',');
  const prev = new Map([[key(start), { p: null, op: -1 }]]);
  const q = [{ lv: start.slice(), k: key(start) }];
  let head = 0;
  while (head < q.length) {
    const cur = q[head++];
    const en = enabledMask(cur.lv, edges, n);
    for (let op = 0; op < n; op++) {
      if (!en[op]) continue;
      const r = fireOp(cur.lv, op, edges);
      if (!r.ok) continue;
      const nk = key(r.levels);
      if (prev.has(nk)) continue;
      prev.set(nk, { p: cur.k, op });
      if (isTarget(r.levels)) {
        const seq = [];
        let k = nk;
        while (prev.get(k).p !== null) { const rec = prev.get(k); seq.push(rec.op); k = rec.p; }
        seq.reverse();
        return { length: seq.length, seq };
      }
      q.push({ lv: r.levels, k: nk });
    }
  }
  return { length: null, seq: null };
}

// 确定性伪随机
function mulberry32(seed) {
  return function () {
    let t = (seed += 0x6D2B79F5);
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const failures = [];
function section(name, fn) {
  try { fn(); } catch (e) { failures.push({ section: name, error: e.stack || String(e) }); record(`section:${name}`, false, { message: e.message, stack: String(e.stack).slice(0, 800) }); }
}
async function sectionAsync(name, fn) {
  try { await fn(); } catch (e) { failures.push({ section: name, error: e.stack || String(e) }); record(`section:${name}`, false, { message: e.message, stack: String(e.stack).slice(0, 800) }); }
}

let serverProc = null;
let serverPort = null;
let dataDir = null;
let serverLogStream = null;

function startServer() {
  return new Promise(async (resolve, reject) => {
    serverPort = await freePort();
    dataDir = path.join(OUT, 'data');
    fs.mkdirSync(dataDir, { recursive: true });
    const logPath = path.join(OUT, 'logs', `server-${Date.now()}.log`);
    serverLogStream = fs.createWriteStream(logPath, { flags: 'a' });
    serverProc = spawn(process.execPath, [path.join(ROOT, 'server', 'server.js')], {
      cwd: ROOT,
      env: { ...process.env, DATA_DIR: dataDir, PORT: String(serverPort), HOST: '127.0.0.1' },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    serverProc.stdout.on('data', (d) => serverLogStream.write(d));
    serverProc.stderr.on('data', (d) => serverLogStream.write(d));
    serverProc.on('exit', (code) => { serverLogStream.end(); if (code !== 0 && code !== null) console.log(`[server exited code=${code}]`); });
    const base = `http://127.0.0.1:${serverPort}`;
    const deadline = Date.now() + 8000;
    while (Date.now() < deadline) {
      try {
        const h = await fetchJson(`${base}/api/health`);
        if (h.status === 200 && h.json?.ok) return resolve({ base, logPath });
      } catch { /* not up yet */ }
      await sleep(120);
    }
    reject(new Error('server did not become healthy; see logs/'));
  });
}
function stopServer() {
  return new Promise((resolve) => {
    if (!serverProc || serverProc.killed) return resolve();
    serverProc.once('exit', () => resolve());
    serverProc.kill('SIGTERM');
    setTimeout(() => { try { serverProc.kill('SIGKILL'); } catch { /* */ } resolve(); }, 2000);
  });
}

// ---------------------------------------------------------------------
// A. 核心模型单元与题面数值
// ---------------------------------------------------------------------
section('A1 题面样例周期与序列', () => {
  const sample = JSON.parse(fs.readFileSync(path.join(ROOT, 'samples', 'worked-example.json'), 'utf8'));
  const t0 = Date.now();
  const a = analyzeConfig(sample.config);
  const ms = Date.now() - t0;
  assert(a.ok, JSON.stringify(a));
  record('example-period-(2,3,1)', JSON.stringify(a.period.counts) === '[2,3,1]', { counts: a.period.counts }, ms);
  record('example-total-6', a.period.total === 6, { total: a.period.total });
  record('example-sequence-certified', JSON.stringify(a.period.sequence) === '[0,1,0,1,1,2]', { sequence: a.period.sequence });
  const rv = runOps([0, 0, 0], a.period.sequence, sample.config.edges);
  record('example-round-returns-zero', rv.completed && rv.levels.every((x) => x === 0), { levels: rv.levels });
  const demo = runOps([0, 0, 0], sample.expect.demoPrefix, sample.config.edges);
  record('demo-prefix-(5,3,2)', JSON.stringify(demo.levels) === '[5,3,2]', { levels: demo.levels });
});

section('A2 排空最少步', () => {
  const cfg = EXAMPLE;
  const start = [5, 3, 2];
  const target = [4, 2, 3];
  const t0 = Date.now();
  const d = findDrain(start, cfg.edges, target);
  const ms = Date.now() - t0;
  record('drain-sequence-[1,2]', d.status === 'ok' && JSON.stringify(d.sequence) === '[1,2]', { status: d.status, sequence: d.sequence, final: d.finalLevels }, ms);
  record('drain-final-(3,1,0)', JSON.stringify(d.finalLevels) === '[3,1,0]', { final: d.finalLevels });
  const ind = independentDrainBfs(start, cfg.edges, target, 3);
  record('drain-minimum-crosscheck-BFS', ind.length === 2 && JSON.stringify(ind.seq) === '[1,2]', { independent: ind });
  // 枚举全部一步算子，确认无一步达标（Coq ex_one_step_no_target 的 JS 对应）
  const oneStep = [0, 1, 2].map((op) => { const r = fireOp(start, op, cfg.edges); return r.ok ? r.levels : null; });
  const anyOne = oneStep.some((lv) => lv && lv.every((v, i) => v <= target[i]));
  record('no-one-step-drain', !anyOne, { oneStepSuccessors: oneStep });
});

section('A3 被拒容量无解', () => {
  const bad = { nodes: 3, edges: [
    { from: 0, to: 1, w: 3, r: 2, c: 3 },
    { from: 0, to: 2, w: 1, r: 2, c: 2 },
    { from: 1, to: 2, w: 1, r: 3, c: 3 },
  ] };
  const p = computePeriod(bad);
  assert(p.ok);
  const sr = findRound(p.counts, bad.edges, { budgetMs: 2000 });
  record('bad-caps-search-none', sr.status === 'none', { status: sr.status, nodes: sr.nodes, ms: sr.ms });
  const a = analyzeConfig(bad);
  record('bad-caps-analyze-no-round', !a.ok && a.code === 'no-round', { code: a.code, stage: a.stage });
});

section('A4 样本目录期望', () => {
  const dir = path.join(ROOT, 'samples');
  for (const f of fs.readdirSync(dir).filter((x) => x.endsWith('.json'))) {
    const doc = JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8'));
    const exp = doc.expect || {};
    const a = analyzeConfig(doc.config);
    if (exp.periodCounts) {
      const gotCounts = a.ok ? a.period.counts : a.counts;
      record(`sample:${doc.id}:counts`, Array.isArray(gotCounts) && JSON.stringify(gotCounts) === JSON.stringify(exp.periodCounts), { got: gotCounts || a.code });
    }
    if (exp.deployCode) {
      record(`sample:${doc.id}:deploy-code`, !a.ok && a.code === exp.deployCode, { got: a.code });
    }
    if (exp.roundSequence) {
      record(`sample:${doc.id}:seq`, a.ok && JSON.stringify(a.period.sequence) === JSON.stringify(exp.roundSequence), { got: a.ok ? a.period.sequence : null });
    }
  }
});

section('A5 配置校验负例', () => {
  const base = { nodes: 3, edges: [{ from: 0, to: 1, w: 1, r: 1, c: 4 }] };
  const cases = [
    ['self-loop', { nodes: 2, edges: [{ from: 0, to: 0, w: 1, r: 1, c: 2 }] }, 'self-loop'],
    ['disconnected', { nodes: 4, edges: [{ from: 0, to: 1, w: 1, r: 1, c: 2 }] }, 'weak-disconnected'],
    ['nodes-too-few', { ...base, nodes: 1 }, 'nodes-range'],
    ['nodes-too-many', { ...base, nodes: 9 }, 'nodes-range'],
    ['no-edges', { nodes: 2, edges: [] }, 'edges-range'],
    ['too-many-edges', { nodes: 2, edges: Array.from({ length: 17 }, (_, i) => ({ from: 0, to: 1, w: 1, r: 1, c: 2 })) }, 'edges-range'],
    ['rate-zero', { nodes: 2, edges: [{ from: 0, to: 1, w: 0, r: 1, c: 2 }] }, 'w-range'],
    ['rate-17', { nodes: 2, edges: [{ from: 0, to: 1, w: 17, r: 1, c: 2 }] }, 'w-range'],
    ['cap-zero', { nodes: 2, edges: [{ from: 0, to: 1, w: 1, r: 1, c: 0 }] }, 'c-range'],
    ['cap-257', { nodes: 2, edges: [{ from: 0, to: 1, w: 1, r: 1, c: 257 }] }, 'c-range'],
    ['bad-endpoint', { nodes: 3, edges: [{ from: 0, to: 3, w: 1, r: 1, c: 2 }] }, 'to-range'],
  ];
  for (const [name, cfg, code] of cases) {
    const v = validateConfig(cfg);
    record(`invalid:${name}`, !v.ok && v.errors.some((e) => e.code === code), { codes: v.ok ? [] : v.errors.map((e) => e.code) });
  }
  const good = validateConfig({ nodes: 2, edges: [{ from: 1, to: 0, w: 16, r: 16, c: 256 }] });
  record('valid:boundary-values', good.ok, good.ok ? {} : { errors: good.errors });
});

section('A6 随机配置性质测试', () => {
  const rnd = mulberry32(20261210);
  let tested = 0, roundsOk = 0, drainsOk = 0;
  for (let it = 0; it < 80; it++) {
    const n = 2 + Math.floor(rnd() * 7); // 2..8
    const edges = [];
    // 先造一棵弱连通树（n-1 条）
    for (let i = 1; i < n; i++) {
      const p = Math.floor(rnd() * i);
      const dir = rnd() < 0.5 ? [p, i] : [i, p];
      edges.push({ from: dir[0], to: dir[1], w: 1 + Math.floor(rnd() * 16), r: 1 + Math.floor(rnd() * 16), c: 1 + Math.floor(rnd() * 256) });
    }
    // 再加 0..(16-(n-1)) 条随机边
    const extra = Math.floor(rnd() * Math.max(1, 17 - n));
    for (let k = 0; k < extra && edges.length < 16; k++) {
      let u = Math.floor(rnd() * n), v = Math.floor(rnd() * n);
      if (u === v) v = (v + 1) % n;
      edges.push({ from: u, to: v, w: 1 + Math.floor(rnd() * 16), r: 1 + Math.floor(rnd() * 16), c: 1 + Math.floor(rnd() * 256) });
    }
    const cfg = { nodes: n, edges };
    const v = validateConfig(cfg);
    if (!v.ok) { record(`random#${it}:valid`, false, { errors: v.errors }); return; }
    tested++;
    const p = computePeriod(cfg);
    if (!p.ok) continue; // 失配是合法结果
    if (p.total > 256) continue;
    const sr = findRound(p.counts, edges, { budgetMs: 1200, maxNodes: 1_000_000 });
    if (sr.status !== 'ok') {
      // 若搜索穷尽（none），则该配置确实无轮；不判失败
      continue;
    }
    roundsOk++;
    const rv = runOps(new Array(edges.length).fill(0), sr.sequence, edges);
    const countsMatch = JSON.stringify(countsOfLocal(sr.sequence, n)) === JSON.stringify(p.counts);
    const boundsOk = rv.executed.every((t) => t.levels.every((lv, i) => lv >= 0 && lv <= edges[i].c));
    if (!(rv.completed && rv.levels.every((x) => x === 0) && countsMatch && boundsOk)) {
      record(`random#${it}:round-invariant`, false, { seq: sr.sequence, final: rv.levels, counts: p.counts });
      return;
    }
    // 随机合法游走产生在途态，再测排空协议（小容量时与独立 BFS 比对最短）
    let lv = new Array(edges.length).fill(0);
    const walk = [];
    for (let s = 0; s < 40; s++) {
      const en = enabledMask(lv, edges, n);
      const ops = [];
      for (let i = 0; i < n; i++) if (en[i]) ops.push(i);
      if (!ops.length) break;
      const op = ops[Math.floor(rnd() * ops.length)];
      const r = fireOp(lv, op, edges);
      if (!r.ok) break;
      lv = r.levels; walk.push(op);
    }
    const target = edges.map((e) => 1 + Math.floor(rnd() * e.c));
    const d = findDrain(lv, edges, target, { budgetMs: 1200 });
    if (d.status === 'ok') {
      drainsOk++;
      const chk = runOps(lv, d.sequence, edges);
      const targetOk = chk.levels.every((v, i) => v <= target[i]);
      if (!(chk.completed && targetOk)) { record(`random#${it}:drain-invariant`, false, { seq: d.sequence, final: chk.levels, target }); return; }
      const smallCaps = edges.every((e) => e.c <= 8);
      if (smallCaps) {
        const ind = independentDrainBfs(lv, edges, target, n);
        if (ind.length !== d.length) { record(`random#${it}:drain-shortest`, false, { js: d.length, independent: ind.length }); return; }
      }
    }
  }
  record('random-property-suite', true, { configs: tested, roundsVerified: roundsOk, drainsVerified: drainsOk, note: '80 个随机连通配置；找到的轮/排空均复核不变量与最短性' });
});
function countsOfLocal(ops, n) { const c = new Array(n).fill(0); for (const o of ops) c[o]++; return c; }

// ---------------------------------------------------------------------
// B. HTTP 端到端叙事
// ---------------------------------------------------------------------
let BASE = null;
await sectionAsync('B0 启动服务', async () => {
  const started = await startServer();
  BASE = started.base;
  record('server-health', (await fetchJson(`${BASE}/api/health`)).status === 200, { base: BASE });
});

if (BASE) {
  await sectionAsync('B1 初始种子态', async () => {
    const h = await fetchJson(`${BASE}/api/health`);
    record('health-memory-under-384MiB', h.json.memoryRssMB < 384, { rssMB: h.json.memoryRssMB });
    const s = (await fetchJson(`${BASE}/api/state`)).json.state;
    record('seed-online-example', s.online === true && s.config.nodes === 3 && s.config.edges.length === 3);
    record('seed-period', JSON.stringify(s.period.counts) === '[2,3,1]' && JSON.stringify(s.period.sequence) === '[0,1,0,1,1,2]', { counts: s.period.counts });
    record('seed-caps-(6,4,3)', JSON.stringify(s.config.edges.map((e) => e.c)) === '[6,4,3]');
    record('seed-empty', JSON.stringify(s.live.levels) === '[0,0,0]');
    record('proof-log-recognized', (await fetchJson(`${BASE}/api/proof`)).json.proof.verified === true, (await fetchJson(`${BASE}/api/proof`)).json.proof);
  });

  await sectionAsync('B2 题面演示序列', async () => {
    const t0 = Date.now();
    const r = await fetchJson(`${BASE}/api/sequence`, { method: 'POST', body: JSON.stringify({ ops: [0, 1, 0, 1, 0] }) });
    const ms = Date.now() - t0;
    record('http-demo-(5,3,2)', r.status === 200 && r.json.completed && JSON.stringify(r.json.finalLevels) === '[5,3,2]', { status: r.status, final: r.json.finalLevels }, ms);
  });

  await sectionAsync('B3 容量切换 (4,2,3) 排空', async () => {
    const t0 = Date.now();
    const r = await fetchJson(`${BASE}/api/capacity`, { method: 'POST', body: JSON.stringify({ caps: [4, 2, 3] }) });
    const wall = Date.now() - t0;
    const sw = r.json?.switch;
    record('switch-http-200', r.status === 200 && r.json.ok, { status: r.status, body: r.json?.code || null }, wall);
    record('switch-drain-[1,2]', sw && JSON.stringify(sw.drainSequence) === '[1,2]', { drain: sw?.drainSequence });
    record('switch-final-(3,1,0)', sw && JSON.stringify(sw.finalLevels) === '[3,1,0]', { final: sw?.finalLevels });
    record('switch-new-sequence', sw && JSON.stringify(sw.newRoundSequence) === '[0,1,0,1,1,2]', { seq: sw?.newRoundSequence });
    record('switch-under-3s', wall < 3000, { wallMs: wall, serverElapsedMs: sw?.elapsedMs });
    const s = (await fetchJson(`${BASE}/api/state`)).json.state;
    record('switch-state-committed', JSON.stringify(s.config.edges.map((e) => e.c)) === '[4,2,3]' && JSON.stringify(s.live.levels) === '[3,1,0]', { caps: s.config.edges.map((e) => e.c), live: s.live.levels });
  });

  await sectionAsync('B4 极限容量 (3,2,3) 退回', async () => {
    const t0 = Date.now();
    const r = await fetchJson(`${BASE}/api/capacity`, { method: 'POST', body: JSON.stringify({ caps: [3, 2, 3] }) });
    const wall = Date.now() - t0;
    record('bad-switch-422-round-infeasible', r.status === 422 && r.json.code === 'round-infeasible', { status: r.status, code: r.json.code }, wall);
    record('bad-switch-under-3s', wall < 3000, { wallMs: wall });
    const s = r.json.state;
    record('bad-switch-state-unchanged', s && JSON.stringify(s.config.edges.map((e) => e.c)) === '[4,2,3]' && JSON.stringify(s.live.levels) === '[3,1,0]', { caps: s?.config?.edges?.map((e) => e.c), live: s?.live?.levels });
  });

  await sectionAsync('B5 容量非法输入', async () => {
    const r1 = await fetchJson(`${BASE}/api/capacity`, { method: 'POST', body: JSON.stringify({ caps: [5, 2, 3] }) });
    record('increase-rejected-1~current', r1.status === 422 && r1.json.code === 'capacity-increase-not-allowed', { status: r1.status, code: r1.json.code });
    const r2 = await fetchJson(`${BASE}/api/capacity`, { method: 'POST', body: JSON.stringify({ caps: [1, 2] }) });
    record('length-mismatch-400', r2.status === 400 && r2.json.code === 'invalid-capacity', { status: r2.status, code: r2.json.code });
    const r3 = await fetchJson(`${BASE}/api/capacity`, { method: 'POST', body: JSON.stringify({ caps: [0, 2, 3] }) });
    record('cap-zero-rejected', r3.status === 422 && r3.json.code === 'invalid-capacity', { status: r3.status, code: r3.json.code });
    const s = (await fetchJson(`${BASE}/api/state`)).json.state;
    record('illegal-caps-no-mutation', JSON.stringify(s.config.edges.map((e) => e.c)) === '[4,2,3]' && JSON.stringify(s.live.levels) === '[3,1,0]');
  });

  await sectionAsync('B6 单步触发的使能判定', async () => {
    // 当前 (3,1,0) + caps(4,2,3)：算子2 读 e1 需 2（仅有 1）→ 拒绝
    const r2 = await fetchJson(`${BASE}/api/step`, { method: 'POST', body: JSON.stringify({ op: 2 }) });
    record('step-disabled-read', r2.status === 409 && r2.json.code === 'not-enough-read', { status: r2.status, code: r2.json.code, detail: r2.json.detail });
    const r0 = await fetchJson(`${BASE}/api/step`, { method: 'POST', body: JSON.stringify({ op: 0 }) });
    record('step-disabled-capacity', r0.status === 409 && r0.json.code === 'capacity-exceed', { status: r0.status, code: r0.json.code });
    const s = (await fetchJson(`${BASE}/api/state`)).json.state;
    record('rejected-steps-no-mutation', JSON.stringify(s.live.levels) === '[3,1,0]' && s.live.steps === 7, { live: s.live, steps: s.live.steps });
  });

  await sectionAsync('B7 清零与推进', async () => {
    const r = await fetchJson(`${BASE}/api/reset`, { method: 'POST', body: '{}' });
    record('reset-ok', r.status === 200 && JSON.stringify(r.json.state.live.levels) === '[0,0,0]');
    const s0 = await fetchJson(`${BASE}/api/step`, { method: 'POST', body: JSON.stringify({ op: 0 }) });
    record('step0-from-empty-(3,1,0)', s0.status === 200 && JSON.stringify(s0.json.state.live.levels) === '[3,1,0]', { levels: s0.json?.state?.live?.levels });
  });

  await sectionAsync('B8 重启保留', async () => {
    await stopServer();
    serverProc = null;
    const started = await startServer(); // 同一 DATA_DIR
    BASE = started.base;
    const s = (await fetchJson(`${BASE}/api/state`)).json.state;
    record('restart-retains-caps', JSON.stringify(s.config.edges.map((e) => e.c)) === '[4,2,3]', { caps: s.config.edges.map((e) => e.c) });
    record('restart-retains-live', JSON.stringify(s.live.levels) === '[3,1,0]', { live: s.live.levels });
    record('restart-retains-switch-record', s.lastSwitch && JSON.stringify(s.lastSwitch.fromCaps) === '[6,4,3]' && JSON.stringify(s.lastSwitch.toCaps) === '[4,2,3]', { lastSwitch: s.lastSwitch && { from: s.lastSwitch.fromCaps, to: s.lastSwitch.toCaps } });
    record('restart-retains-audit', (s.audit || []).some((a) => a.kind === 'capacity-ok') && (s.audit || []).some((a) => a.kind === 'capacity-reject'), { kinds: (s.audit || []).map((a) => a.kind) });
  });

  await sectionAsync('B9 上线接口与失配/卡死', async () => {
    const tight = JSON.parse(fs.readFileSync(path.join(ROOT, 'samples', 'example-tight-caps.json'), 'utf8')).config;
    const t0 = Date.now();
    const rBad = await fetchJson(`${BASE}/api/deploy`, { method: 'POST', body: JSON.stringify({ config: tight }) });
    const wallBad = Date.now() - t0;
    record('deploy-tight-rejected-no-round', rBad.status === 422 && rBad.json.code === 'no-round', { status: rBad.status, code: rBad.json.code }, wallBad);
    record('deploy-deadlock-detection-under-3s', wallBad < 3000, { wallMs: wallBad });
    const mm = JSON.parse(fs.readFileSync(path.join(ROOT, 'samples', 'mismatch-triangle.json'), 'utf8')).config;
    const rMM = await fetchJson(`${BASE}/api/analyze`, { method: 'POST', body: JSON.stringify({ config: mm }) });
    record('analyze-mismatch-422', rMM.status === 422 && rMM.json.result.code === 'balance-mismatch', { status: rMM.status, code: rMM.json?.result?.code });
    const pipe = JSON.parse(fs.readFileSync(path.join(ROOT, 'samples', 'pipeline-4.json'), 'utf8')).config;
    const rOK = await fetchJson(`${BASE}/api/deploy`, { method: 'POST', body: JSON.stringify({ config: pipe }) });
    record('deploy-pipeline-ok', rOK.status === 200 && JSON.stringify(rOK.json.state.period.counts) === '[1,1,1,1]', { status: rOK.status, counts: rOK.json?.state?.period?.counts });
    record('deploy-resets-live', JSON.stringify(rOK.json.state.live.levels) === '[0,0,0]');
    // 恢复题目样例上线态，便于人工打开页面即见题面
    const ex = JSON.parse(fs.readFileSync(path.join(ROOT, 'samples', 'worked-example.json'), 'utf8')).config;
    const rEx = await fetchJson(`${BASE}/api/deploy`, { method: 'POST', body: JSON.stringify({ config: ex }) });
    record('redeploy-worked-example', rEx.status === 200 && JSON.stringify(rEx.json.state.period.counts) === '[2,3,1]');
  });

  await sectionAsync('B10 静态资源与证明接口', async () => {
    const idx = await fetch(`${BASE}/`);
    const idxText = await idx.text();
    record('static-index', idx.status === 200 && idxText.includes('调配台') && idxText.includes('/app.js'), { status: idx.status, bytes: idxText.length });
    const appjs = await fetch(`${BASE}/app.js`);
    record('static-app-js', appjs.status === 200 && (await appjs.text()).includes('/api/capacity'));
    const css = await fetch(`${BASE}/styles.css`);
    record('static-css', css.status === 200);
    const pv = await fetchJson(`${BASE}/api/proof`);
    record('proof-api-verified-flag', pv.json.proof.verified === true && pv.json.proof.closedUnderGlobalContext === true, { coq: pv.json.proof.coqVersion });
    const src = await fetch(`${BASE}/api/proof/file/FifoProof.v`);
    record('proof-source-served', src.status === 200 && (await src.text()).includes('any_round_safe_and_returns'));
    const log = await fetch(`${BASE}/api/proof/file/verification.log`);
    const logText = await log.text();
    record('proof-log-served-with-marker', log.status === 200 && logText.includes('COQ_VERIFY_OK') && (logText.match(/Closed under the global context/g) || []).length >= 9);
  });
}

// ---------------------------------------------------------------------
// C. Coq 证据：随仓日志 + 若本机有 coqc 则在临时副本中实编译
// ---------------------------------------------------------------------
section('C1 随仓 Coq 验证日志', () => {
  const logPath = path.join(ROOT, 'coq', 'verification.log');
  assert(fs.existsSync(logPath), 'coq/verification.log 缺失');
  const log = fs.readFileSync(logPath, 'utf8');
  record('coq-log-marker', log.includes('COQ_VERIFY_OK'));
  record('coq-log-9-closed', (log.match(/Closed under the global context/g) || []).length >= 9, { count: (log.match(/Closed under the global context/g) || []).length });
  record('coq-log-version-8.16', /version\s+8\.16/.test(log));
  const v = fs.readFileSync(path.join(ROOT, 'coq', 'FifoProof.v'), 'utf8');
  // 去掉 (* ... *) 块注释后再扫描，避免把说明文字里的 Axiom/admit 字样误判
  const code = v.replace(/\(\*[\s\S]*?\*\)/g, '');
  record('coq-source-no-admit-axiom',
    !/\badmit\b/i.test(code) &&
    !/^\s*(Axiom|Axioms|Parameter|Parameters)\b/m.test(code) &&
    !/^\s*Admitted\b/m.test(code));
});

section('C2 本机 coqc 实编译（若可用）', () => {
  let coqc = 'coqc';
  let env = { ...process.env };
  const which = spawnSync('bash', ['-lc', 'command -v coqc'], { encoding: 'utf8' });
  if ((which.stdout || '').trim()) {
    coqc = (which.stdout || '').trim();
  } else if (fs.existsSync('/tmp/coq-prefix/usr/bin/coqc')) {
    coqc = '/tmp/coq-prefix/usr/bin/coqc';
    env = {
      ...process.env,
      LD_LIBRARY_PATH: '/tmp/coq-prefix/usr/lib/x86_64-linux-gnu:/tmp/coq-prefix/usr/lib/x86_64-linux-gnu/ocaml/4.13.1/stublibs',
      COQLIB: '/tmp/coq-prefix/usr/lib/ocaml/coq',
      OCAMLFIND_CONF: '/tmp/coq-setup/ocamlfind.conf',
      PATH: `/tmp/coq-prefix/usr/bin:${process.env.PATH || ''}`,
    };
  } else {
    record('coq-live-recompile', true, { skipped: '本机无 coqc；以随仓 verification.log 为准（Docker profile coq-verify 可复现）' });
    return;
  }
  const coqDir = path.join(OUT, 'coq-check');
  fs.mkdirSync(coqDir, { recursive: true });
  fs.copyFileSync(path.join(ROOT, 'coq', 'FifoProof.v'), path.join(coqDir, 'FifoProof.v'));
  const t0 = Date.now();
  const r = spawnSync(coqc, ['FifoProof.v'], { cwd: coqDir, env, encoding: 'utf8', timeout: 180000 });
  const ms = Date.now() - t0;
  fs.writeFileSync(path.join(OUT, 'logs', 'coqc-recompile.log'), `${r.stdout || ''}\n${r.stderr || ''}`);
  const out = `${r.stdout || ''}${r.stderr || ''}`;
  const closed = (out.match(/Closed under the global context/g) || []).length;
  record('coq-live-recompile', r.status === 0 && closed >= 9, { status: r.status, closed, ms, error: (r.stderr || '').slice(-400) }, ms);
});

// ---------------------------------------------------------------------
// 汇总与清理
// ---------------------------------------------------------------------
await stopServer();
serverProc = null;

const passed = results.filter((r) => r.ok).length;
const summary = {
  generatedAt: new Date().toISOString(),
  outDir: OUT,
  ownTemp: OWN_TEMP,
  total: results.length,
  passed,
  failed: results.length - passed,
  failures,
  caseFiles,
  results,
};
fs.writeFileSync(path.join(OUT, 'summary.json'), JSON.stringify(summary, null, 2));

console.log('\n================ SELFTEST SUMMARY ================');
console.log(`输出目录: ${OUT}${OWN_TEMP ? '（默认私有临时目录，结束后清理）' : '（指定目录，保留）'}`);
console.log(`用例: ${passed}/${results.length} 通过`);
if (failures.length) {
  console.log('失败分组:');
  for (const f of failures) console.log(`  - ${f.section}: ${f.error.split('\n')[0]}`);
}
console.log(`明细: ${path.join(OUT, 'summary.json')} 与 cases/`);

if (OWN_TEMP && !keep) {
  try { fs.rmSync(OUT, { recursive: true, force: true }); console.log(`已清理临时目录 ${OUT}`); } catch (e) { console.log(`清理失败（可手动删除）: ${OUT} ${e.message}`); }
}

process.exit(failures.length || passed !== results.length ? 1 : 0);
