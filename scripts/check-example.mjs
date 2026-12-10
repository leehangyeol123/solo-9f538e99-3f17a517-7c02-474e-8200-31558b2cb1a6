#!/usr/bin/env node
// 题目样例的纯核心快速校验（不启动 HTTP 服务）：
//   npm run check-example
// 断言题面给出的全部关键数值，并交叉验证 Coq 证书词在 JS 模型下成立。
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  analyzeConfig, runOps, findDrain, computePeriod, findRound,
} from '../server/model.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const sample = JSON.parse(fs.readFileSync(path.join(ROOT, 'samples', 'worked-example.json'), 'utf8'));
const cfg = sample.config;
const exp = sample.expect;
let failures = 0;
function check(name, actual, expected) {
  const a = JSON.stringify(actual), e = JSON.stringify(expected);
  const ok = a === e;
  console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${ok ? '' : `  got=${a} expected=${e}`}`);
  if (!ok) failures++;
}

const analyzed = analyzeConfig(cfg);
if (!analyzed.ok) { console.error('样例分析失败', analyzed); process.exit(1); }
check('最小周期计数 (2,3,1)', analyzed.period.counts, exp.periodCounts);
check('总步 6', analyzed.period.total, exp.periodTotal);
check('求解出的单轮序列（确定性）', analyzed.period.sequence, [0, 1, 0, 1, 1, 2]);

const certifiedWord = [0, 1, 0, 1, 1, 2];
const roundRun = runOps(new Array(cfg.edges.length).fill(0), certifiedWord, cfg.edges);
check('Coq 证书词在原容量下合法回空', [roundRun.completed, roundRun.levels], [true, [0, 0, 0]]);

const demo = runOps([0, 0, 0], exp.demoPrefix, cfg.edges);
check('题面演示 0,1,0,1,0 -> (5,3,2)', demo.levels, exp.demoLevels);
check('演示序列全部合法', demo.completed, true);

const drain = findDrain(demo.levels, cfg.edges, exp.switchToCaps);
check('最少排空序列 [1,2]', drain.sequence, exp.drainSequence);
check('排空终点 (3,1,0)', drain.finalLevels, exp.afterDrainLevels);
check('排空步数=2', drain.length, 2);

const newCfg = { ...cfg, edges: cfg.edges.map((e, i) => ({ ...e, c: exp.switchToCaps[i] })) };
const newPeriod = computePeriod(newCfg);
const newRound = findRound(newPeriod.counts, newCfg.edges);
check('新容量 (4,2,3) 单轮序列', newRound.sequence, [0, 1, 0, 1, 1, 2]);

const badCfg = { ...cfg, edges: cfg.edges.map((e, i) => ({ ...e, c: exp.rejectCaps[i] })) };
const badPeriod = computePeriod(badCfg);
const badRound = findRound(badPeriod.counts, badCfg.edges);
check('被拒容量 (3,2,3) 穷尽搜索无解', badRound.status, 'none');

console.log(failures === 0 ? '\nCHECK-EXAMPLE OK' : `\n${failures} 项失败`);
process.exit(failures === 0 ? 0 : 1);
