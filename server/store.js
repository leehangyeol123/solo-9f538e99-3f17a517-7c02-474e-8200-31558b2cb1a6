// 单调配台状态的 JSON 持久化：每次变更原子落盘（tmp + rename），重启后保留上线态。
import fs from 'node:fs';
import path from 'node:path';
import { analyzeConfig, EXAMPLE } from './model.js';

const SCHEMA = 1;

function nowIso() {
  return new Date().toISOString();
}

function audit(state, kind, ok, title, detail = null, extra = {}) {
  const entry = { t: nowIso(), kind, ok: !!ok, title, ...(detail ? { detail } : {}), ...extra };
  state.audit.unshift(entry);
  if (state.audit.length > 120) state.audit.length = 120;
  return entry;
}

/** 用题目样例构造首启种子态：样例经核心求解器验证可从空态跑通一轮 */
export function seedState() {
  const analyzed = analyzeConfig({ nodes: EXAMPLE.nodes, edges: EXAMPLE.edges });
  if (!analyzed.ok) throw new Error(`种子样例分析失败: ${JSON.stringify(analyzed)}`);
  const t = nowIso();
  const state = {
    schema: SCHEMA,
    online: true,
    seeded: true,
    createdAt: t,
    updatedAt: t,
    deployedAt: t,
    config: analyzed.config,
    period: {
      counts: analyzed.period.counts,
      total: analyzed.period.total,
      ratios: analyzed.period.ratios,
      sequence: analyzed.period.sequence,
      searchMs: analyzed.period.searchMs,
    },
    live: { levels: new Array(EXAMPLE.edges.length).fill(0), steps: 0, lastOp: null },
    history: [],
    lastSwitch: null,
    stats: { stepFired: 0, sequenceRuns: 0, switchesOk: 0, switchesReject: 0, deploys: 1 },
    audit: [],
  };
  audit(state, 'deploy', true, '系统首启：载入题目样例并空态跑通一轮后上线', {
    counts: state.period.counts,
    sequence: state.period.sequence,
    total: state.period.total,
  });
  return state;
}

export class Store {
  constructor(dataDir) {
    this.dataDir = dataDir;
    this.file = path.join(dataDir, 'state.json');
    this.tmp = this.file + '.tmp';
    fs.mkdirSync(dataDir, { recursive: true });
    this.state = this.#load();
  }

  #load() {
    if (!fs.existsSync(this.file)) {
      const s = seedState();
      this.#write(s);
      return s;
    }
    try {
      const raw = fs.readFileSync(this.file, 'utf8');
      const s = JSON.parse(raw);
      if (!s || s.schema !== SCHEMA || !s.config || !Array.isArray(s.config.edges) || !s.live) {
        throw new Error('state shape mismatch');
      }
      // 重启保留：补全可能缺失的字段
      s.audit = Array.isArray(s.audit) ? s.audit : [];
      s.history = Array.isArray(s.history) ? s.history : [];
      s.stats = s.stats ?? { stepFired: 0, sequenceRuns: 0, switchesOk: 0, switchesReject: 0, deploys: 1 };
      s.lastSwitch = s.lastSwitch ?? null;
      return s;
    } catch (err) {
      const backup = path.join(this.dataDir, `state.corrupt-${Date.now()}.json`);
      try { fs.copyFileSync(this.file, backup); } catch { /* ignore */ }
      console.error(`[store] 状态文件损坏（${err.message}），已备份到 ${backup}，重新播种样例`);
      const s = seedState();
      this.#write(s);
      return s;
    }
  }

  #write(s) {
    const json = JSON.stringify(s, null, 2);
    fs.writeFileSync(this.tmp, json, 'utf8');
    fs.renameSync(this.tmp, this.file);
  }

  /** 变更后调用：刷新时间戳并原子持久化 */
  save() {
    this.state.updatedAt = nowIso();
    this.#write(this.state);
  }

  addAudit(kind, ok, title, detail, extra) {
    return audit(this.state, kind, ok, title, detail, extra);
  }
}

export { nowIso };
