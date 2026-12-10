/* 调配台前端：原生 JS，无构建、无外部依赖。所有计算/校验/持久化均由后端完成。 */
'use strict';

let S = null;          // /api/state
let SAMPLES = [];      // /api/samples
let PROOF = null;      // /api/proof
let capSig = null;     // 容量表单签名（避免刷新冲掉用户输入）
let toastTimer = null;

const $ = (sel, root = document) => root.querySelector(sel);
const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));

function esc(s) {
  return String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
}

async function api(path, options = {}) {
  const res = await fetch(path, { headers: { 'content-type': 'application/json' }, ...options });
  let body = null;
  try { body = await res.json(); } catch { body = null; }
  if (!res.ok) {
    const err = new Error(`HTTP ${res.status}`);
    err.status = res.status; err.body = body;
    throw err;
  }
  return body;
}
async function apiText(path) {
  const res = await fetch(path);
  return await res.text();
}

function toast(msg, kind = '') {
  const el = $('#toast');
  el.textContent = msg;
  el.className = `toast ${kind}`;
  el.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => { el.hidden = true; }, 3600);
}

function setMessage(el, kind, html) {
  el.hidden = false;
  el.className = `message ${kind}`;
  el.innerHTML = html;
}
function clearMessage(el) { el.hidden = true; el.innerHTML = ''; el.className = 'message'; }

/* ---------------- 配置表单 ---------------- */

function nodeOptions(selected, n) {
  let opts = '';
  for (let i = 0; i < n; i++) opts += `<option value="${i}" ${i === selected ? 'selected' : ''}>算子 ${i}</option>`;
  return opts;
}

function buildEdgeRows(edges, n) {
  const tbody = $('#edge-rows');
  tbody.innerHTML = edges.map((e, i) => `
    <tr data-i="${i}">
      <td class="edge-id">e${i}</td>
      <td><select class="f-from" aria-label="源算子">${nodeOptions(e.from, n)}</select></td>
      <td><select class="f-to" aria-label="目的算子">${nodeOptions(e.to, n)}</select></td>
      <td><input class="f-w" type="number" min="1" max="16" step="1" value="${esc(e.w)}" /></td>
      <td><input class="f-r" type="number" min="1" max="16" step="1" value="${esc(e.r)}" /></td>
      <td><input class="f-c" type="number" min="1" max="256" step="1" value="${esc(e.c)}" /></td>
      <td><button type="button" class="icon-btn btn-del-edge" title="删除该 FIFO" aria-label="删除边 ${i}">✕</button></td>
    </tr>`).join('');
  $('#edge-count-hint').textContent = `${edges.length} / 16`;
  $('#btn-add-edge').disabled = edges.length >= 16;
}

function populateForm(config) {
  $('#nodes-input').value = config.nodes;
  buildEdgeRows(config.edges.map((e) => ({ ...e })), config.nodes);
  clearMessage($('#config-message'));
}

function syncNodeOptions() {
  const n = clampInt($('#nodes-input').value, 2, 8, 3);
  $$('#edge-rows tr').forEach((tr) => {
    const from = parseInt($('.f-from', tr).value, 10);
    const to = parseInt($('.f-to', tr).value, 10);
    $('.f-from', tr).innerHTML = nodeOptions(Math.min(from, n - 1), n);
    $('.f-to', tr).innerHTML = nodeOptions(Math.min(to, n - 1), n);
  });
}

function clampInt(v, lo, hi, dflt) {
  const n = parseInt(v, 10);
  if (!Number.isInteger(n)) return dflt;
  return Math.max(lo, Math.min(hi, n));
}

function readFormConfig() {
  const nodes = clampInt($('#nodes-input').value, 2, 8, NaN);
  if (!Number.isInteger(nodes) || $('#nodes-input').value === '') {
    throw new Error('算子数必须是 2～8 的整数');
  }
  const rows = $$('#edge-rows tr');
  if (rows.length < 1) throw new Error('至少需要 1 条 FIFO');
  const edges = rows.map((tr, i) => ({
    from: parseInt($('.f-from', tr).value, 10),
    to: parseInt($('.f-to', tr).value, 10),
    w: parseInt($('.f-w', tr).value, 10),
    r: parseInt($('.f-r', tr).value, 10),
    c: parseInt($('.f-c', tr).value, 10),
    _row: i,
  }));
  return { nodes, edges };
}

function formErrorsHtml(errors) {
  if (!errors || !errors.length) return '';
  return `<ul>${errors.map((e) => `<li><b>[${esc(e.code)}]</b> ${esc(e.message || e.detail || JSON.stringify(e))}</li>`).join('')}</ul>`;
}

/* ---------------- 拓扑图 ---------------- */

const SVG_NS = 'http://www.w3.org/2000/svg';
function svgEl(tag, attrs = {}, parent) {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, v);
  if (parent) parent.appendChild(el);
  return el;
}

function nodePos(n, i) {
  const cx = 320, cy = 290;
  const R = n <= 2 ? 150 : 195;
  const ang = -Math.PI / 2 + (i * 2 * Math.PI) / n;
  return { x: cx + R * Math.cos(ang), y: cy + R * Math.sin(ang) };
}

function renderGraph() {
  const svg = $('#graph-svg');
  svg.innerHTML = '';
  if (!S) return;
  const { nodes: n, edges } = S.config;
  const levels = S.live.levels;
  const enabled = S.live.enabled || [];
  const pos = Array.from({ length: n }, (_, i) => nodePos(n, i));

  // 按无向点对分组，给平行/反向边分配弯曲槽位
  const groups = new Map();
  edges.forEach((e, i) => {
    const key = `${Math.min(e.from, e.to)}-${Math.max(e.from, e.to)}`;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(i);
  });
  const slotOf = new Map();
  for (const list of groups.values()) {
    list.forEach((ei, idx) => slotOf.set(ei, { idx, count: list.length }));
  }

  const edgeLayer = svgEl('g', {}, svg);
  const labelLayer = svgEl('g', {}, svg);
  const nodeLayer = svgEl('g', {}, svg);

  edges.forEach((e, i) => {
    const A = pos[e.from], B = pos[e.to];
    const dx = B.x - A.x, dy = B.y - A.y;
    const dist = Math.hypot(dx, dy) || 1;
    const perp = { x: -dy / dist, y: dx / dist };
    const slot = slotOf.get(i);
    const off = (slot.idx - (slot.count - 1) / 2) * 64;
    const C = { x: (A.x + B.x) / 2 + perp.x * off, y: (A.y + B.y) / 2 + perp.y * off };
    const d = `M ${A.x.toFixed(1)} ${A.y.toFixed(1)} Q ${C.x.toFixed(1)} ${C.y.toFixed(1)} ${B.x.toFixed(1)} ${B.y.toFixed(1)}`;
    const util = levels[i] / e.c;
    svgEl('path', { d, class: `edge-path${util >= 0.8 ? ' hot' : ''}` }, edgeLayer);
    svgEl('path', { d, class: 'edge-hit', 'data-edge': i }, edgeLayer);

    // 曲线 t=0.5 处即标签锚点
    const L = { x: 0.25 * A.x + 0.5 * C.x + 0.25 * B.x, y: 0.25 * A.y + 0.5 * C.y + 0.25 * B.y };
    const g = svgEl('g', { transform: `translate(${L.x.toFixed(1)},${L.y.toFixed(1)})` }, labelLayer);
    svgEl('rect', { x: -52, y: -19, width: 104, height: 38, rx: 7, class: 'edge-label-bg' }, g);
    const t1 = svgEl('text', { y: -4, class: 'edge-label-text' }, g);
    t1.textContent = `e${i}  ${e.from}→${e.to}  ${e.w}/${e.r}·c${e.c}`;
    const t2 = svgEl('text', { y: 12, class: 'edge-level-text' }, g);
    t2.textContent = `在途 ${levels[i]} / ${e.c}`;
  });

  for (let i = 0; i < n; i++) {
    const P = pos[i];
    const g = svgEl('g', { class: `op-node ${enabled[i] ? 'enabled' : 'disabled'}`, 'data-op': i, transform: `translate(${P.x},${P.y})` }, nodeLayer);
    svgEl('circle', { r: 25, class: 'op-circle' }, g);
    const t = svgEl('text', { class: 'op-id', y: 1 }, g);
    t.textContent = String(i);
    const tag = svgEl('text', { class: 'op-tag', y: 42 }, g);
    tag.textContent = `算子 ${i}${enabled[i] ? ' · 可触发' : ' · 等待'}`;
  }
}

function renderLevelsStrip() {
  const wrap = $('#levels-strip');
  wrap.innerHTML = S.config.edges.map((e, i) => {
    const lv = S.live.levels[i];
    const pct = Math.max(0, Math.min(100, Math.round((lv / e.c) * 100)));
    return `<span class="level-pill ${lv > e.c ? 'over' : ''}">
      e${i} ${e.from}→${e.to} <b>${lv}</b>/${e.c}
      <span style="display:inline-block;width:46px;height:7px;background:#1c2c49;border-radius:4px;overflow:hidden;vertical-align:middle;margin-left:6px">
        <span style="display:block;height:100%;width:${pct}%;background:${pct >= 80 ? 'var(--warn)' : 'var(--ok)'}"></span>
      </span>
    </span>`;
  }).join('');
}

/* ---------------- 周期 / 仿真 ---------------- */

function seqChips(seq, { withEnd = true } = {}) {
  if (!seq || !seq.length) return '<span class="muted">（无序列）</span>';
  let html = seq.map((op, i) => `<span class="seq-chip">${op}</span>${i < seq.length - 1 ? '<span class="seq-arrow">→</span>' : ''}`).join('');
  if (withEnd) html += '<span class="seq-arrow">→</span><span class="seq-chip zero">∅</span>';
  return html;
}

function renderPeriod() {
  const p = S.period;
  const body = $('#period-body');
  if (!p) { body.innerHTML = '<div class="muted">尚未上线配置。</div>'; return; }
  const countsHtml = S.config.nodes ? Array.from({ length: S.config.nodes }, (_, i) =>
    `<div class="count-chip"><div class="op-name">算子 ${i} 触发</div><div class="cnt">${p.counts[i] ?? 0}</div></div>`).join('') : '';
  body.innerHTML = `
    <div class="period-counts">${countsHtml}</div>
    <div class="period-meta">
      <span class="meta-pill ok">总步 ${p.total} / ≤ ${S.limits.maxPeriodSteps}</span>
      <span class="meta-pill">边数 ${S.config.edges.length} · 算子 ${S.config.nodes}</span>
      <span class="meta-pill">求解 ${p.searchMs ?? '–'} ms</span>
      <span class="meta-pill" title="q_i = n_i / n_0（精确分数传播）">比率 q：${(p.ratios || []).join(' , ')}</span>
    </div>
    <div class="seq-box">
      <div class="seq-title">单轮序列（恰好含上述计数，从空态合法执行并回到空态；可重复任意正整数轮）</div>
      <div class="seq-chips">${seqChips(p.sequence)}</div>
    </div>`;
}

function opBlockReason(lv, op, edges) {
  for (let i = 0; i < edges.length; i++) {
    const e = edges[i];
    if (e.to === op && lv[i] < e.r) return `入边 e${i} 在途 ${lv[i]} < 读批量 ${e.r}`;
    if (e.from === op && lv[i] + e.w > e.c) return `出边 e${i} 写入后 ${lv[i] + e.w} > 容量 ${e.c}`;
  }
  return null;
}

function renderSim() {
  $('#live-levels').textContent = `(${S.live.levels.join(',')})`;
  $('#live-steps').textContent = `已推进 ${S.live.steps} 步`;
  const wrap = $('#op-buttons');
  wrap.innerHTML = Array.from({ length: S.config.nodes }, (_, i) => {
    const reason = opBlockReason(S.live.levels, i, S.config.edges);
    const en = S.live.enabled[i] && !reason;
    return `<button type="button" class="op-btn" data-op="${i}" ${en ? '' : 'disabled'} title="${en ? `触发算子 ${i}` : esc(reason || '当前不可触发')}">算子 ${i}</button>`;
  }).join('');
}

/* ---------------- 容量切换 ---------------- */

function renderCapPanel() {
  const sig = `${S.config.edges.map((e) => e.c).join(',')}|${S.config.edges.length}`;
  const wrap = $('#cap-rows');
  if (sig !== capSig) {
    capSig = sig;
    wrap.innerHTML = S.config.edges.map((e, i) => `
      <div class="cap-row">
        <div class="cap-desc">
          <b>e${i}</b>：算子 ${e.from} → ${e.to}　写 ${e.w} / 读 ${e.r}
          <span class="cap-now" id="cap-now-${i}">当前容量 ${e.c} · 在途 ${S.live.levels[i]}</span>
        </div>
        <input type="number" class="cap-input" data-i="${i}" min="1" max="${e.c}" step="1" value="${e.c}" aria-label="边 ${i} 新容量" />
        <span class="muted">1～${e.c}</span>
      </div>`).join('');
  } else {
    S.config.edges.forEach((e, i) => {
      const el = $(`#cap-now-${i}`);
      if (el) el.textContent = `当前容量 ${e.c} · 在途 ${S.live.levels[i]}`;
      const inp = $(`.cap-input[data-i="${i}"]`);
      if (inp) { inp.max = e.c; }
    });
  }
}

function readCaps() {
  return $$('.cap-input').map((inp) => {
    const v = parseInt(inp.value, 10);
    if (!Number.isInteger(v)) throw new Error(`边 ${inp.dataset.i} 的新容量必须是整数`);
    return v;
  });
}

function setCapInputs(caps) {
  $$('.cap-input').forEach((inp) => {
    const i = Number(inp.dataset.i);
    if (caps[i] !== undefined) inp.value = caps[i];
  });
}

function renderSwitch() {
  const box = $('#switch-result');
  const sw = S.lastSwitch;
  if (!sw) { box.hidden = true; box.innerHTML = ''; return; }
  box.hidden = false;
  const track = (sw.drainTrace || []).map((t, k) =>
    `<div class="drain-step"><span class="muted">#${k + 1}</span><span class="op-tag-chip">触发算子 ${t.op}</span><span class="lv">→ (${t.levels.join(',')})</span></div>`).join('');
  box.innerHTML = `
    <div class="switch-head">✓ 最近一次切换成功：容量 (${sw.fromCaps.join(',')}) → (${sw.toCaps.join(',')})，排空最少 ${sw.drainLength} 步（耗时 ${sw.elapsedMs} ms）</div>
    <div class="drain-track">
      ${sw.drainLength === 0 ? '<div class="muted">切换前在途已全部不超过新容量，排空 0 步。</div>' : track}
    </div>
    <div class="seq-box">
      <div class="seq-title">切换后新单轮序列（新容量 ${sw.toCaps.join(',')} 下空态验证）</div>
      <div class="seq-chips">${seqChips(sw.newRoundSequence)}</div>
    </div>`;
}

/* ---------------- 审计 / 头部 / 证明 ---------------- */

function fmtTime(iso) {
  try { return new Date(iso).toLocaleTimeString('zh-CN', { hour12: false }) + '.' + String(new Date(iso).getMilliseconds()).padStart(3, '0'); }
  catch { return iso; }
}

function renderAudit() {
  $('#audit-list').innerHTML = (S.audit || []).map((a) => {
    const detail = a.detail ? `<details><summary>明细</summary><div class="audit-detail">${esc(typeof a.detail === 'string' ? a.detail : JSON.stringify(a.detail, null, 2))}${a.caps ? `\ncaps=${JSON.stringify(a.caps)}` : ''}</div></details>` : '';
    return `<div class="audit-entry">
      <span class="audit-time">${esc(fmtTime(a.t))}</span>
      <span class="audit-kind kind-${esc(a.kind)}">${esc(a.kind)}</span>
      <span class="audit-title">${esc(a.title)}${detail}</span>
    </div>`;
  }).join('');
}

function renderBadges() {
  const bo = $('#badge-online');
  if (S.online) { bo.className = 'badge badge-ok'; bo.innerHTML = '<span class="pulse"></span>已上线 · 重启保留'; }
  else { bo.className = 'badge badge-bad'; bo.textContent = '未上线'; }
  const bc = $('#badge-coq');
  if (PROOF && PROOF.verified) { bc.className = 'badge badge-ok'; bc.textContent = `Coq ${PROOF.coqVersion || '8.16'} 验证通过 · 无公理`; }
  else if (PROOF) { bc.className = 'badge badge-warn'; bc.textContent = 'Coq 证明日志未确认'; }
}

async function loadHealth() {
  try {
    const h = await api('/api/health');
    const bm = $('#badge-mem');
    const mb = h.memoryRssMB;
    bm.className = `badge ${mb <= 384 ? 'badge-muted' : 'badge-bad'}`;
    bm.textContent = `RSS ${mb} MiB / 限 384`;
    const bc = $('#badge-coq');
    if (h.coq && !(PROOF && PROOF.verified)) { bc.className = 'badge badge-ok'; bc.textContent = 'Coq 证明已验证'; }
  } catch { /* ignore */ }
}

async function loadSamples() {
  const j = await api('/api/samples');
  SAMPLES = j.samples || [];
  const sel = $('#sample-select');
  sel.innerHTML = '<option value="">— 选择内置样本 —</option>' +
    SAMPLES.map((s) => `<option value="${esc(s.id)}">${esc(s.name)}</option>`).join('');
}

async function loadProof() {
  try { PROOF = (await api('/api/proof')).proof; } catch { PROOF = null; }
  renderBadges();
  const st = $('#proof-status');
  if (PROOF && PROOF.verified) {
    st.innerHTML = `<span class="badge badge-ok">COQ_VERIFY_OK</span>
      <span>coqc ${esc(PROOF.coqVersion || '8.16.1')} 编译 <code>coq/FifoProof.v</code> 通过；</span>
      <span class="badge badge-ok">Print Assumptions: Closed under the global context</span>
      <span class="badge badge-muted">无 Axiom / 无 admit / 无占位</span>
      <span class="muted">源码 ${PROOF.sourceLines} 行 · 日志 ${PROOF.logBytes} B</span>`;
  } else {
    st.innerHTML = `<span class="badge badge-warn">未找到验证成功标记</span><span class="muted">可运行 <code>bash coq/verify.sh</code> 或 <code>docker compose --profile coq up</code> 生成。</span>`;
  }
}

function renderDynamic() {
  renderBadges(); renderGraph(); renderLevelsStrip(); renderPeriod(); renderSim(); renderCapPanel(); renderSwitch(); renderAudit();
}

async function refresh() {
  const j = await api('/api/state');
  S = j.state;
  renderDynamic();
  return S;
}

/* ---------------- 事件绑定 ---------------- */

function bindEvents() {
  $('#nodes-input').addEventListener('change', syncNodeOptions);
  $('#nodes-input').addEventListener('input', syncNodeOptions);

  $('#btn-add-edge').addEventListener('click', () => {
    const cfg = readFormConfigSafe();
    if (!cfg) return;
    if (cfg.edges.length >= 16) return toast('最多 16 条 FIFO', 'err');
    const n = cfg.nodes;
    buildEdgeRows([...cfg.edges, { from: 0, to: Math.min(1, n - 1), w: 1, r: 1, c: 8 }], n);
  });

  $('#edge-rows').addEventListener('click', (ev) => {
    const btn = ev.target.closest('.btn-del-edge');
    if (!btn) return;
    const tr = btn.closest('tr');
    tr.remove();
    const rows = $$('#edge-rows tr');
    rows.forEach((r, i) => { $('.edge-id', r).textContent = `e${i}`; });
    $('#edge-count-hint').textContent = `${rows.length} / 16`;
    $('#btn-add-edge').disabled = rows.length >= 16;
  });

  $('#btn-load-sample').addEventListener('click', () => {
    const id = $('#sample-select').value;
    const doc = SAMPLES.find((s) => s.id === id);
    if (!doc) return toast('请先选择一个样本', 'err');
    populateForm(doc.config);
    toast(`已载入样本「${doc.name}」到表单；确认后点击“校验并上线”`, 'ok');
  });

  $('#btn-analyze').addEventListener('click', async () => {
    const msg = $('#config-message');
    let cfg;
    try { cfg = readFormConfig(); } catch (e) { setMessage(msg, 'err', `表单有误：${esc(e.message)}`); return; }
    clearMessage(msg);
    const btn = $('#btn-analyze'); btn.disabled = true; btn.textContent = '求解中…';
    try {
      const j = await api('/api/analyze', { method: 'POST', body: JSON.stringify(cfg) });
      const r = j.result;
      if (r.ok) {
        setMessage(msg, 'ok', `校验通过：周期计数 <b>(${r.period.counts.join(',')})</b>，总步 ${r.period.total}；单轮序列 <code>[${r.period.sequence.join(',')}]</code>。可点击“校验并上线”。`);
      } else {
        setMessage(msg, 'err', `校验未通过（阶段 ${esc(r.stage)} / ${esc(r.code || '')}）：${esc(r.detail || '')}${formErrorsHtml(r.errors)}`);
      }
    } catch (e) {
      const b = e.body;
      setMessage(msg, 'err', `请求失败：${esc(b?.detail || b?.code || e.message)}${formErrorsHtml(b?.errors)}`);
    } finally { btn.disabled = false; btn.textContent = '校验 / 求周期'; }
  });

  $('#btn-deploy').addEventListener('click', async () => {
    const msg = $('#config-message');
    let cfg;
    try { cfg = readFormConfig(); } catch (e) { setMessage(msg, 'err', `表单有误：${esc(e.message)}`); return; }
    const btn = $('#btn-deploy'); btn.disabled = true; btn.textContent = '上线求解中（≤3s）…';
    clearMessage(msg);
    try {
      const j = await api('/api/deploy', { method: 'POST', body: JSON.stringify(cfg) });
      S = j.state;
      populateForm(S.config);
      renderDynamic();
      setMessage(msg, 'ok', `已上线：周期 (${S.period.counts.join(',')})，单轮 [${S.period.sequence.join(',')}]，空态跑通一轮；状态已持久化。`);
      toast('配置已上线并保留', 'ok');
    } catch (e) {
      const b = e.body || {};
      setMessage(msg, 'err', `上线被拒，原在线态不变：${esc(b.detail || b.code || e.message)}${formErrorsHtml(b.errors)}`);
      await refresh();
    } finally { btn.disabled = false; btn.textContent = '校验并上线'; }
  });

  $('#op-buttons').addEventListener('click', async (ev) => {
    const btn = ev.target.closest('.op-btn');
    if (!btn || btn.disabled) return;
    const op = Number(btn.dataset.op);
    await doStep(op);
  });

  $('#graph-svg').addEventListener('click', async (ev) => {
    const node = ev.target.closest('.op-node');
    if (node) return doStep(Number(node.dataset.op));
  });

  $('#btn-run-sequence').addEventListener('click', () => runCustomSequence());
  $('#sequence-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') runCustomSequence(); });
  $('#btn-demo').addEventListener('click', () => {
    $('#sequence-input').value = '0,1,0,1,0';
    runCustomSequence();
  });
  $('#btn-run-round').addEventListener('click', async () => {
    if (!S?.period?.sequence?.length) return toast('当前没有可用单轮序列', 'err');
    $('#sequence-input').value = S.period.sequence.join(',');
    await runCustomSequence();
  });
  $('#btn-reset').addEventListener('click', async () => {
    try {
      const j = await api('/api/reset', { method: 'POST', body: '{}' });
      S = j.state; renderDynamic();
      toast('已清零：全部 FIFO 回到空态', 'ok');
    } catch (e) { toast(`清零失败：${e.message}`, 'err'); }
  });

  $('#btn-cap-preset-ok').addEventListener('click', () => setCapInputs([4, 2, 3]));
  $('#btn-cap-preset-bad').addEventListener('click', () => setCapInputs([3, 2, 3]));
  $('#btn-cap-apply').addEventListener('click', applyCapacity);

  $('#btn-proof-source').addEventListener('click', async () => {
    const v = $('#proof-view');
    if (!v.hidden && v.dataset.kind === 'source') { v.hidden = true; return; }
    v.hidden = false; v.dataset.kind = 'source'; v.textContent = '加载中…';
    v.textContent = await apiText('/api/proof/file/FifoProof.v');
  });
  $('#btn-proof-log').addEventListener('click', async () => {
    const v = $('#proof-view');
    if (!v.hidden && v.dataset.kind === 'log') { v.hidden = true; return; }
    v.hidden = false; v.dataset.kind = 'log'; v.textContent = '加载中…';
    try { v.textContent = await apiText('/api/proof/file/verification.log'); }
    catch { v.textContent = '（coq/verification.log 尚未生成；请在 coq 目录运行 bash verify.sh）'; }
  });
}

function readFormConfigSafe() {
  try { return readFormConfig(); } catch (e) { toast(e.message, 'err'); return null; }
}

async function doStep(op) {
  const simMsg = $('#sim-message');
  try {
    const j = await api('/api/step', { method: 'POST', body: JSON.stringify({ op }) });
    S = j.state; renderDynamic();
    clearMessage(simMsg);
  } catch (e) {
    const b = e.body || {};
    S = b.state || S;
    if (b.state) renderDynamic();
    setMessage(simMsg, 'err', `算子 ${op} 未触发：${esc(b.detail || b.code || e.message)}（状态不变）`);
    setTimeout(() => clearMessage($('#sim-message')), 5000);
  }
}

async function runCustomSequence() {
  const raw = $('#sequence-input').value.trim();
  if (!raw) return toast('请输入算子序列，例如 0,1,0,1,0', 'err');
  const ops = raw.split(/[\s,，、]+/).filter(Boolean).map(Number);
  if (ops.some((x) => !Number.isInteger(x))) return toast('序列必须是逗号分隔的整数算子编号', 'err');
  const msg = $('#sim-message');
  clearMessage(msg);
  const btn = $('#btn-run-sequence'); btn.disabled = true;
  try {
    const j = await api('/api/sequence', { method: 'POST', body: JSON.stringify({ ops }) });
    S = j.state; renderDynamic();
    if (j.completed) {
      setMessage(msg, 'ok', `序列 [${ops.join(',')}] 全部 ${j.executedOps.length} 步合法，当前在途 (${j.finalLevels.join(',')})。`);
    } else {
      setMessage(msg, 'warn', `执行到第 ${(j.stoppedAt ?? 0) + 1} 步（算子 ${j.rejection?.op}）被拒：${esc(j.rejection?.detail || j.rejection?.code)}；已执行前 ${j.executedOps.length} 步，停在 (${j.finalLevels.join(',')})。`);
    }
  } catch (e) {
    setMessage(msg, 'err', `序列执行失败：${esc(e.body?.detail || e.message)}`);
  } finally { btn.disabled = false; }
}

async function applyCapacity() {
  const msg = $('#cap-message');
  let caps;
  try { caps = readCaps(); } catch (e) { setMessage(msg, 'err', esc(e.message)); return; }
  const btn = $('#btn-cap-apply'); btn.disabled = true; btn.textContent = '排空求解中（≤3s）…';
  clearMessage(msg);
  try {
    const j = await api('/api/capacity', { method: 'POST', body: JSON.stringify({ caps }) });
    S = j.state;
    renderDynamic();
    setMessage(msg, 'ok', `切换成功：经最少 ${j.switch.drainLength} 步排空 [${j.switch.drainSequence.join(',') || '—'}]，在途停在 (${j.switch.finalLevels.join(',')})，新单轮序列 [${j.switch.newRoundSequence.join(',')}]。`);
    toast('容量切换完成', 'ok');
  } catch (e) {
    const b = e.body || {};
    if (b.state) { S = b.state; renderDynamic(); } else { await refresh(); }
    setMessage(msg, 'err', `切换被拒，原态未改：${esc(b.detail || b.code || e.message)}`);
    toast('容量切换被退回', 'err');
  } finally { btn.disabled = false; btn.textContent = '排空并切换容量'; }
}

/* ---------------- 启动 ---------------- */

bindEvents();
(async function init() {
  try {
    await refresh();
    populateForm(S.config);
  } catch (e) {
    $('#config-message').hidden = false;
    $('#config-message').className = 'message err';
    $('#config-message').textContent = `无法连接后端 /api/state：${e.message}`;
  }
  await Promise.all([loadSamples().catch(() => {}), loadProof().catch(() => {}), loadHealth().catch(() => {})]);
  setInterval(loadHealth, 10_000);
})();
