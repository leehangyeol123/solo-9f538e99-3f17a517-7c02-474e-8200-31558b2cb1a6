// 多速率算子片上 FIFO 调配台 —— 纯领域核心（无外部依赖，可被 HTTP 服务与自测脚本复用）
//
// 形式化语义（与 coq/FifoProof.v 一一对应）：
//   * 图：n 个算子，编号 0..n-1；m 条有向跨算子 FIFO 边 e=(from,to)。
//   * 每条边 e 有写批量 w_e（源算子每触发一次写入）、读批量 r_e（目的算子每触发一次读出）、
//     容量 c_e。
//   * 算子 i 的一次触发是原子的：
//       对每条入边 e=(s,i) 要求 level[e] >= r_e（入边够读）；
//       对每条出边 e=(i,d) 要求 level[e] + w_e <= c_e（出边不超容）；
//     全部满足才执行：入边减 r_e，出边加 w_e。
//   * 单轮周期计数向量 cnt：cnt[s]*w_e = cnt[d]*r_e（各边读写相抵），
//     取最小本原正整数解，且总步 sum(cnt) <= 256。
//   * 单轮序列：恰好含 cnt[i] 次算子 i 的一个词，从空态出发每步合法并回到空态。
//   * 容量收缩切换：先在旧容量下 BFS 求最少步合法排空序列，使所有在途 level <= 新容量，
//     再切换；新容量必须仍能从空态跑通完整一轮，否则拒绝且原态不变。

export const LIMITS = Object.freeze({
  nodesMin: 2,
  nodesMax: 8,
  edgesMin: 1,
  edgesMax: 16,
  rateMin: 1,
  rateMax: 16,
  capMin: 1,
  capMax: 256,
  maxPeriodSteps: 256,
  opBudgetMs: 3000,
  searchNodes: 4_000_000,
  drainNodes: 2_000_000,
  historyMax: 1024,
  auditMax: 120,
});

export const EXAMPLE = Object.freeze({
  id: 'worked-example',
  name: '题目样例 (3 算子 / 3 FIFO)',
  nodes: 3,
  edges: [
    { from: 0, to: 1, w: 3, r: 2, c: 6 },
    { from: 0, to: 2, w: 1, r: 2, c: 4 },
    { from: 1, to: 2, w: 1, r: 3, c: 3 },
  ],
});

export const EXAMPLE_DEMO_PREFIX = [0, 1, 0, 1, 0];          // -> (5,3,2)
export const EXAMPLE_SWITCH_CAPS_OK = [4, 2, 3];             // 经 [1,2] -> (3,1,0)
export const EXAMPLE_SWITCH_CAPS_BAD = [3, 2, 3];            // 空态跑不完一轮 -> 退回

const isInt = (v) => typeof v === 'number' && Number.isInteger(v);

/** 宽松读取字段别名，统一为内部边结构；不做范围判定（由 validateConfig 负责） */
export function normalizeConfig(input) {
  if (!input || typeof input !== 'object') return null;
  const nodesRaw = input.nodes ?? input.operators ?? input.nodeCount ?? input.n;
  const nodes = isInt(nodesRaw) ? nodesRaw : Number(nodesRaw);
  const rawEdges = Array.isArray(input.edges) ? input.edges
    : Array.isArray(input.fifos) ? input.fifos : null;
  if (!rawEdges) return { nodes: Number.isFinite(nodes) ? nodes : NaN, edges: [] };
  const edges = rawEdges.map((e, i) => {
    if (!e || typeof e !== 'object') return { id: i, _bad: true };
    const from = e.from ?? e.src ?? e.source ?? e.u;
    const to = e.to ?? e.dst ?? e.dest ?? e.v;
    const w = e.w ?? e.write ?? e.writeRate ?? e.wrate;
    const r = e.r ?? e.read ?? e.readRate ?? e.rrate;
    const c = e.c ?? e.cap ?? e.capacity;
    return {
      id: isInt(e.id) ? e.id : i,
      from: isInt(from) ? from : Number(from),
      to: isInt(to) ? to : Number(to),
      w: isInt(w) ? w : Number(w),
      r: isInt(r) ? r : Number(r),
      c: isInt(c) ? c : Number(c),
    };
  });
  return { nodes: Number.isFinite(nodes) ? nodes : NaN, edges };
}

/**
 * 校验配置。返回 { ok:true, config } 或 { ok:false, errors:[{code,message,path?}] }。
 * 校验项：节点数、边数、取值域、跨算子、弱连通。
 */
export function validateConfig(input) {
  const errors = [];
  const cfg = normalizeConfig(input);
  if (!cfg) return { ok: false, errors: [{ code: 'bad-body', message: '配置必须是 JSON 对象' }] };

  const n = cfg.nodes;
  if (!isInt(n) || n < LIMITS.nodesMin || n > LIMITS.nodesMax) {
    errors.push({ code: 'nodes-range', path: 'nodes', message: `算子数量必须是 ${LIMITS.nodesMin}～${LIMITS.nodesMax} 的整数（收到 ${String(cfg.nodes)}）` });
  }
  const edges = cfg.edges;
  if (!Array.isArray(edges) || edges.length < LIMITS.edgesMin || edges.length > LIMITS.edgesMax) {
    errors.push({ code: 'edges-range', path: 'edges', message: `FIFO 条数必须是 ${LIMITS.edgesMin}～${LIMITS.edgesMax}（收到 ${Array.isArray(edges) ? edges.length : 0}）` });
  }

  const clean = [];
  (edges || []).forEach((e, i) => {
    const p = `edges[${i}]`;
    if (e._bad) { errors.push({ code: 'edge-shape', path: p, message: `第 ${i + 1} 条边不是对象` }); return; }
    let edgeOk = true;
    if (!isInt(e.from) || e.from < 0 || (isInt(n) && e.from >= n)) {
      errors.push({ code: 'from-range', path: `${p}.from`, message: `边 ${i + 1} 的起点 from 必须是 0～${(isInt(n) ? n - 1 : '?')} 的整数` }); edgeOk = false;
    }
    if (!isInt(e.to) || e.to < 0 || (isInt(n) && e.to >= n)) {
      errors.push({ code: 'to-range', path: `${p}.to`, message: `边 ${i + 1} 的终点 to 必须是 0～${(isInt(n) ? n - 1 : '?')} 的整数` }); edgeOk = false;
    }
    if (isInt(e.from) && isInt(e.to) && e.from === e.to) {
      errors.push({ code: 'self-loop', path: p, message: `边 ${i + 1}（${e.from}→${e.to}）是自环；FIFO 必须跨算子` }); edgeOk = false;
    }
    for (const [key, label, lo, hi] of [
      ['w', '写批量', LIMITS.rateMin, LIMITS.rateMax],
      ['r', '读批量', LIMITS.rateMin, LIMITS.rateMax],
      ['c', '容量', LIMITS.capMin, LIMITS.capMax],
    ]) {
      if (!isInt(e[key]) || e[key] < lo || e[key] > hi) {
        errors.push({ code: `${key}-range`, path: `${p}.${key}`, message: `边 ${i + 1} 的${label} ${key} 必须是 ${lo}～${hi} 的整数（收到 ${String(e[key])}）` });
        edgeOk = false;
      }
    }
    if (edgeOk) clean.push({ id: i, from: e.from, to: e.to, w: e.w, r: e.r, c: e.c });
  });

  if (errors.length === 0) {
    // 弱连通：忽略方向的并查集 / BFS
    const adj = Array.from({ length: n }, () => []);
    for (const e of clean) { adj[e.from].push(e.to); adj[e.to].push(e.from); }
    const seen = new Array(n).fill(false);
    const stack = [0]; seen[0] = true; let count = 1;
    while (stack.length) {
      const u = stack.pop();
      for (const v of adj[u]) if (!seen[v]) { seen[v] = true; count++; stack.push(v); }
    }
    if (count !== n) {
      errors.push({ code: 'weak-disconnected', path: 'edges', message: `图弱连通性不满足：仅 ${count}/${n} 个算子连通（基础连通分量多个）` });
    }
  }

  if (errors.length) return { ok: false, errors };
  return { ok: true, config: { nodes: n, edges: clean } };
}

// ---------- 精确有理周期求解 ----------

const gcdBig = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) { [a, b] = [b, a % b]; } return a; };
const lcmBig = (a, b) => (a / gcdBig(a, b)) * b;

/**
 * 求最小本原正整数触发计数向量 cnt，使每条边 cnt[from]*w = cnt[to]*r。
 * 用 BigInt 分数沿弱连通图传播，环上一致性交叉相乘校验。
 * 返回 { ok:true, counts:number[], total, ratios:string[] } 或
 *      { ok:false, code:'balance-mismatch', detail } / { ok:false, code:'period-too-large', total:bigint/number }
 */
export function computePeriod(config) {
  const n = config.nodes;
  const edges = config.edges;
  // 邻接表：{v, e, along}  along=true 表示传播方向与 e.from->e.to 同向
  const adj = Array.from({ length: n }, () => []);
  edges.forEach((e, idx) => {
    adj[e.from].push({ v: e.to, ei: idx, along: true });
    adj[e.to].push({ v: e.from, ei: idx, along: false });
  });

  // q[i] = cnt[i] / cnt[0]，以约分分数 [num, den] 表示
  const qnum = new Array(n).fill(null);
  const qden = new Array(n).fill(null);
  qnum[0] = 1n; qden[0] = 1n;
  const queue = [0];
  for (let head = 0; head < queue.length; head++) {
    const u = queue[head];
    for (const { v, ei, along } of adj[u]) {
      const e = edges[ei];
      // 关系：cnt[e.from]*w = cnt[e.to]*r
      // 若沿边方向 u=from -> v=to：q_v = q_u * w / r
      // 若逆方向 u=to -> v=from：q_v = q_u * r / w
      const mulN = along ? BigInt(e.w) : BigInt(e.r);
      const mulD = along ? BigInt(e.r) : BigInt(e.w);
      const nn = qnum[u] * mulN;
      const dd = qden[u] * mulD;
      const g = gcdBig(nn, dd);
      const fn = nn / g, fd = dd / g;
      if (qnum[v] === null) {
        qnum[v] = fn; qden[v] = fd; queue.push(v);
      } else {
        // 环上一致性：q_from*w == q_to*r
        const qf = (e.from === u) ? [qnum[u], qden[u]] : [qnum[e.from], qden[e.from]];
        const qt = (e.to === u) ? [qnum[u], qden[u]] : [qnum[e.to], qden[e.to]];
        // 直接用两端已赋值分数校验
        const lhs = qnum[e.from] * BigInt(e.w) * qden[e.to];
        const rhs = qnum[e.to] * BigInt(e.r) * qden[e.from];
        if (lhs !== rhs) {
          return {
            ok: false, code: 'balance-mismatch',
            detail: `边 ${ei}（${e.from}→${e.to}, w=${e.w}, r=${e.r}）的速率比与图中其他路径不一致，不存在读写相抵的正周期`,
            edgeIndex: ei,
          };
        }
      }
    }
  }

  let L = 1n;
  for (let i = 0; i < n; i++) L = lcmBig(L, qden[i]);
  const cntBig = qnum.map((qn, i) => L * qn / qden[i]);
  let gAll = 0n;
  for (const c of cntBig) gAll = gcdBig(gAll, c);
  const primitive = cntBig.map((c) => c / gAll);
  const totalBig = primitive.reduce((a, b) => a + b, 0n);

  const ratios = qnum.map((qn, i) => `${qn.toString()}/${qden[i].toString()}`);
  if (totalBig > BigInt(LIMITS.maxPeriodSteps)) {
    return {
      ok: false, code: 'period-too-large',
      total: totalBig.toString(),
      counts: primitive.map((c) => Number(c)),
      detail: `最小正周期总步 ${totalBig.toString()} 超过上限 ${LIMITS.maxPeriodSteps}`,
      ratios,
    };
  }
  const counts = primitive.map((c) => Number(c));
  return { ok: true, counts, total: counts.reduce((a, b) => a + b, 0), ratios };
}

// ---------- 触发判定与步进（与 Coq fire 定义对应） ----------

/** 返回每个算子当前是否可触发（按下标对齐 levels 与 edges） */
export function enabledMask(levels, edges, n = null) {
  const opCount = n ?? (edges.length ? Math.max(...edges.flatMap((e) => [e.from, e.to])) + 1 : 0);
  const en = new Array(opCount).fill(true);
  edges.forEach((e, i) => {
    const lv = levels[i];
    if (lv < e.r) en[e.to] = false;                 // 入边够读
    if (lv + e.w > e.c) en[e.from] = false;         // 出边不超容
  });
  return en;
}

/** 判定单个算子能否触发；返回 {ok, reason?} */
export function checkOp(levels, op, edges) {
  for (let i = 0; i < edges.length; i++) {
    const e = edges[i];
    const lv = levels[i];
    if (e.to === op && lv < e.r) {
      return { ok: false, code: 'not-enough-read', edge: i, detail: `入边 ${i}（${e.from}→${e.to}）在途 ${lv} < 读批量 ${e.r}` };
    }
    if (e.from === op && lv + e.w > e.c) {
      return { ok: false, code: 'capacity-exceed', edge: i, detail: `出边 ${i}（${e.from}→${e.to}）写入后 ${lv + e.w} > 容量 ${e.c}` };
    }
  }
  return { ok: true };
}

/** 执行一次触发，返回新 levels（调用前应先 checkOp） */
export function applyStep(levels, op, edges) {
  const next = levels.slice();
  edges.forEach((e, i) => {
    if (e.to === op) next[i] -= e.r;
    else if (e.from === op) next[i] += e.w;
  });
  return next;
}

export function fireOp(levels, op, edges) {
  const chk = checkOp(levels, op, edges);
  if (!chk.ok) return { ok: false, ...chk, levels };
  return { ok: true, levels: applyStep(levels, op, edges) };
}

/** 顺序执行一串算子；遇第一个非法步停止并返回已执行轨迹 */
export function runOps(levels, ops, edges) {
  let lv = levels.slice();
  const trace = [];
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i];
    const res = fireOp(lv, op, edges);
    if (!res.ok) {
      return { ok: false, completed: false, stoppedAt: i, op, reason: res, executed: trace, levels: lv };
    }
    lv = res.levels;
    trace.push({ op, levels: lv.slice() });
  }
  return { ok: true, completed: true, executed: trace, levels: lv };
}

export function countsOf(ops, n) {
  const c = new Array(n).fill(0);
  for (const op of ops) if (Number.isInteger(op) && op >= 0 && op < n) c[op]++;
  return c;
}

/**
 * 在固定计数向量下搜索一条从空态出发的合法单轮词（DFS + 失败记忆 + 预算）。
 * levels 是剩余计数的确定函数：L[e] = fired[from]*w - fired[to]*r，
 * 因此记忆键只需剩余计数向量。
 *
 * 返回：
 *   { status:'ok', sequence }
 *   { status:'none', nodes }   —— 穷尽所有合法选择，确证不存在
 *   { status:'timeout'|'nodes', nodes } —— 预算耗尽（不宣称无解）
 */
export function findRound(counts, edges, opts = {}) {
  const n = counts.length;
  const deadline = opts.deadline ?? (Date.now() + (opts.budgetMs ?? LIMITS.opBudgetMs));
  const maxNodes = opts.maxNodes ?? LIMITS.searchNodes;

  const w = edges.map((e) => e.w);
  const r = edges.map((e) => e.r);
  const cap = edges.map((e) => e.c);
  const src = edges.map((e) => e.from);
  const dst = edges.map((e) => e.to);
  const m = edges.length;

  const rem = counts.slice();
  const path = [];
  const failed = new Set();
  let nodes = 0;
  let abort = null;

  const levelsFromRem = () => {
    // fired[i] = counts[i] - rem[i]
    const lv = new Array(m);
    for (let e = 0; e < m; e++) {
      const firedFrom = counts[src[e]] - rem[src[e]];
      const firedTo = counts[dst[e]] - rem[dst[e]];
      lv[e] = firedFrom * w[e] - firedTo * r[e];
    }
    return lv;
  };

  const dfs = () => {
    let done = true;
    for (let i = 0; i < n; i++) if (rem[i] !== 0) { done = false; break; }
    if (done) return true;
    nodes++;
    if ((nodes & 8191) === 0) {
      if (Date.now() > deadline) { abort = 'timeout'; return false; }
      if (nodes > maxNodes) { abort = 'nodes'; return false; }
    }
    const key = rem.join(',');
    if (failed.has(key)) return false;

    const lv = levelsFromRem();
    const can = new Array(n).fill(true);
    for (let e = 0; e < m; e++) {
      if (lv[e] < r[e]) can[dst[e]] = false;
      if (lv[e] + w[e] > cap[e]) can[src[e]] = false;
    }
    const cand = [];
    for (let i = 0; i < n; i++) if (rem[i] > 0 && can[i]) cand.push(i);

    // 启发式：优先触发“读侧”算子以排空在途、释放容量；其次优先写后剩余空间最紧的写侧；
    // 同分时按算子编号，保证确定性。仅影响找到解的速度，不影响完备性（所有合法候选都会回溯）。
    cand.sort((a, b) => {
      const ha = heuristic(a, lv);
      const hb = heuristic(b, lv);
      return ha !== hb ? ha - hb : a - b;
    });

    for (const op of cand) {
      path.push(op);
      rem[op]--;
      if (dfs()) return true;
      rem[op]++;
      path.pop();
      if (abort) return false;
    }
    failed.add(key);
    return false;
  };

  // 分数越小越优先：读批量越大越优先（-1000*读字数 主导）；写后剩余空间越小越优先。
  function heuristic(op, lv) {
    let score = 0;
    for (let e = 0; e < m; e++) {
      if (dst[e] === op) score -= 1000 * r[e];
      if (src[e] === op) score += Math.max(0, cap[e] - lv[e] - w[e]);
    }
    return score;
  }

  const t0 = Date.now();
  const found = dfs();
  const ms = Date.now() - t0;
  if (abort) return { status: abort, nodes, ms, sequence: null };
  if (found) return { status: 'ok', sequence: path.slice(), nodes, ms };
  return { status: 'none', nodes, ms, sequence: null };
}

/**
 * BFS 求从 startLevels 到所有分量 <= targetCaps 的最少步合法排空序列（旧容量下）。
 * 状态图有限（合法步保证 0<=level<=旧容量）。返回 {status:'ok', sequence, trace, length, nodes, ms}
 * 或 {status:'no-path'|'timeout'|'nodes'}。
 */
export function findDrain(startLevels, edges, targetCaps, opts = {}) {
  const n = edges.length ? Math.max(...edges.flatMap((e) => [e.from, e.to])) + 1 : 0;
  const deadline = opts.deadline ?? (Date.now() + (opts.budgetMs ?? LIMITS.opBudgetMs));
  const maxStates = opts.maxStates ?? LIMITS.drainNodes;
  const isTarget = (lv) => lv.every((v, i) => v <= targetCaps[i]);
  const t0 = Date.now();

  if (isTarget(startLevels)) {
    return { status: 'ok', sequence: [], trace: [], length: 0, nodes: 1, ms: Date.now() - t0 };
  }

  const keyOf = (lv) => lv.join(',');
  const startKey = keyOf(startLevels);
  const parent = new Map(); // key -> { prev: key|null, op }
  parent.set(startKey, { prev: null, op: -1 });
  const queue = [{ lv: startLevels.slice(), key: startKey }];
  let head = 0;
  let nodes = 0;

  while (head < queue.length) {
    const cur = queue[head++];
    nodes++;
    if ((nodes & 4095) === 0 && Date.now() > deadline) {
      return { status: 'timeout', nodes, ms: Date.now() - t0 };
    }
    if (nodes > maxStates) return { status: 'nodes', nodes, ms: Date.now() - t0 };

    const en = enabledMask(cur.lv, edges, n);
    for (let op = 0; op < n; op++) {
      if (!en[op]) continue;
      const nlv = applyStep(cur.lv, op, edges);
      const nk = keyOf(nlv);
      if (parent.has(nk)) continue;
      parent.set(nk, { prev: cur.key, op });
      if (isTarget(nlv)) {
        // 重建最短序列
        const seq = [];
        let k = nk;
        while (parent.get(k).prev !== null) {
          const rec = parent.get(k);
          seq.push(rec.op);
          k = rec.prev;
        }
        seq.reverse();
        const ran = runOps(startLevels, seq, edges);
        return {
          status: 'ok', sequence: seq, length: seq.length,
          trace: ran.executed, finalLevels: ran.levels, nodes, ms: Date.now() - t0,
        };
      }
      queue.push({ lv: nlv, key: nk });
    }
  }
  return { status: 'no-path', nodes, ms: Date.now() - t0 };
}

/** 完整分析一个配置：校验 -> 周期 -> 空态单轮序列（容量取边内 c） */
export function analyzeConfig(input, opts = {}) {
  const v = validateConfig(input);
  if (!v.ok) return { ok: false, stage: 'validate', errors: v.errors };
  const { config } = v;
  const p = computePeriod(config);
  if (!p.ok) return { ok: false, stage: 'period', code: p.code, detail: p.detail, total: p.total, ratios: p.ratios };
  const sr = findRound(p.counts, config.edges, opts);
  if (sr.status !== 'ok') {
    return {
      ok: false, stage: 'round', code: sr.status === 'none' ? 'no-round' : `search-${sr.status}`,
      counts: p.counts, total: p.total, ratios: p.ratios, search: { status: sr.status, nodes: sr.nodes, ms: sr.ms },
      detail: sr.status === 'none'
        ? '空态起穷尽所有符合周期计数的算子顺序，均无法在容量内跑通完整一轮（必然在某步读不足或写超容而卡死）'
        : `单轮搜索在预算内未完成（${sr.status}）`,
    };
  }
  // 独立复核：找到的序列必须真的从空态回到空态且全程合法
  const ran = runOps(new Array(config.edges.length).fill(0), sr.sequence, config.edges);
  if (!ran.completed || !ran.levels.every((x) => x === 0)) {
    return { ok: false, stage: 'round-verify', code: 'round-invalid', detail: '内部复核失败：序列未合法回到空态' };
  }
  return {
    ok: true, config,
    period: { counts: p.counts, total: p.total, ratios: p.ratios, sequence: sr.sequence, searchNodes: sr.nodes, searchMs: sr.ms },
  };
}

/** 构造题目样例的完整可部署配置（边容量可被覆盖用于切换分析） */
export function exampleConfig(caps = EXAMPLE.edges.map((e) => e.c)) {
  return {
    nodes: EXAMPLE.nodes,
    edges: EXAMPLE.edges.map((e, i) => ({ ...e, c: caps[i] ?? e.c })),
  };
}
