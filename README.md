# 多速率算子 · 片上 FIFO 调配台（Solo FIFO Console）

面向“多速率算子经片上 FIFO 传字、缓冲浅易背压卡死”场景的网页调配台：
配置 2～8 个编号从 0 起的弱连通算子与 1～16 条跨算子空 FIFO（写/读批量各 1～16、
容量 1～256），求解**各边读写相抵的最小正周期**（总步 ≤ 256）并给出可从空态跑通的
**单轮序列**；支持在途单步/序列推进与清零；容量收缩时执行“新容量空态可行性验证 →
旧容量最少步排空 → 切换并出新单轮序列”的安全协议，非法/失配/卡死一律退回原态；
上线态原子持久化、重启保留；关键性质附 **Coq 8.16 验过、无自设公理与占位**的证明。

纯 Node.js（≥18，零第三方依赖）后端 + 原生 HTML/CSS/JS 前端，Docker Compose 一键启动。

## 题面样例的复现结果

配置 `0→1(3,2,6)`、`0→2(1,2,4)`、`1→2(1,3,3)`（括号为 写w,读r,容量c）：

| 步骤 | 期望 | 本项目结果 |
| --- | --- | --- |
| 最小正周期计数 `(n0,n1,n2)` | `(2,3,1)`，总步 6 | ✅ `(2,3,1)`，总步 6 |
| 单轮序列（Coq 证书词） | `0,1,0,1,1,2` | ✅ 求解器与 Coq 证书均为该词 |
| 执行演示 `0,1,0,1,0` 后在途 | `(5,3,2)` | ✅ `(5,3,2)` |
| 容量改 `(4,2,3)`，最少排空 | 经 `1,2` 停 `(3,1,0)` | ✅ 排空序列 `[1,2]`（BFS 最短，Coq 证最少=2） |
| 切换后新单轮序列 | — | ✅ `[0,1,0,1,1,2]`（新容量下空态验证） |
| 再改容量 `(3,2,3)` | 退回不改原态 | ✅ HTTP 422 `round-infeasible`，原 caps `(4,2,3)`、在途 `(3,1,0)` 不变 |

一键复现：打开页面即已载入该样例并上线；依次点击
**“复现题面演示 0,1,0,1,0” → “题面改 (4,2,3)” → “排空并切换容量” → “尝试 (3,2,3) 应退回”**。
命令行等价校验：`npm run check-example`（11 项断言）。

## 快速启动

### 方式一：Docker Compose（推荐，题目要求方式）

```bash
docker compose up --build
# 浏览器打开 http://localhost:8080
```

- 端口 `8080:8080`；宿主机 `./data` 挂载到容器 `/app/data`，`state.json` 原子落盘，
  **容器重启/重建后上线配置、在途态、审计与最近切换记录均保留**。
- 已设 `mem_limit: 384m`（实测 Node RSS 约 55～70 MiB，满足 ≤384 MiB）。
- 可选：用官方 Coq 镜像复跑形式化证明
  ```bash
  docker compose --profile coq run --rm coq-verify
  ```

### 方式二：本机 Node（≥18，无需 npm install）

```bash
node server/server.js                 # 默认 0.0.0.0:8080，数据目录 ./data
PORT=18080 DATA_DIR=/tmp/fifo-data node server/server.js
# 打开 http://localhost:8080
```

首次启动若 `data/state.json` 不存在，会自动播种题面样例（已通过求解器验证空态可跑一轮）。

## 页面功能

1. **图配置与上线**：算子数 2～8；FIFO 表逐条编辑源/目的（不可自环）、w/r/c；
   增删边（1～16）；内置 5 个样本（题面样例、四级流水线、菱形多速率、极限容量卡死、
   速率失配三角形）；“校验/求周期”只分析不改态，“校验并上线”要求空态能跑通一轮才提交。
2. **拓扑与在途水位**：SVG 环形布局，边标签显示 `e# from→to w/r·c` 与实时 `在途 L/c`，
   水位条与高占用变色；算子节点绿圈=当前可触发，点击节点即触发。
3. **周期与单轮序列**：每算子触发计数芯片、总步（≤256 徽标）、精确有理比率、
   可重复的单轮词芯片。
4. **在途推进/清零**：算子按钮按使能态禁用并悬浮显示阻塞原因（读不足/写超容）；
   自定义序列批量执行（遇非法步停在首个失败并返回已执行轨迹）；一键运行单轮序列；清零回空态。
5. **容量收缩切换**：每行新容量输入（`1～当前容量`，严格按题意“1～现值”）；
   预设题面 `(4,2,3)` 与必拒的 `(3,2,3)`；切换结果展示排空逐步轨迹、终点在途与新单轮序列；
   拒绝时红色原因且原态不变。
6. **审计与持久化**：上线/序列/清零/切换成功/拒绝均入审计（含明细），状态原子写盘。
7. **Coq 证明面板**：显示验证状态、Coq 版本、`Closed under the global context` 与无公理结论，
   可在线查看 `FifoProof.v` 与 `verification.log`。

## HTTP API（JSON）

| 方法路径 | 说明 |
| --- | --- |
| `GET /api/health` | 健康、运行时长、`memoryRssMB`、Coq 证据状态 |
| `GET /api/state` | 完整状态：配置、周期、在途+各算子使能、历史、审计、最近切换、限额、样本摘要 |
| `GET /api/limits` | 全部域约束常量 |
| `GET /api/samples` | 内置样本完整配置与期望 |
| `GET /api/proof` | Coq 验证日志解析结果（verified/版本/Closed/无公理） |
| `GET /api/proof/file/:name` | 白名单读取 `coq/` 下 `FifoProof.v`、`verification.log`、`Makefile`、`verify.sh`、`README.md` |
| `POST /api/analyze` | body 为配置（或 `{config}`）；校验+周期+单轮搜索，**不改状态**；失败 422 |
| `POST /api/deploy` | 校验并上线：成功重置为空态并持久化；非法/失配/无轮/超时返回 422 且原态不变 |
| `POST /api/step` | `{op}` 单步触发；非法返回 409 `disabled` 类错误，状态不变 |
| `POST /api/sequence` | `{ops:[...]}`（或逗号字符串）顺序执行；返回每步轨迹与首个拒绝点 |
| `POST /api/reset` | 清空全部 FIFO（回空态） |
| `POST /api/capacity` | `{caps:[c...]}` 容量切换协议（见下） |

容量切换协议（`POST /api/capacity`）：

1. 逐边校验 `1 ≤ c'_e ≤ c_e`（题面“1～现值”，不接受增大）；长度必须等于边数。
2. 用**新容量**与现周期计数（容量不影响速率平衡方程）做完整单轮搜索；
   穷尽无解 → `422 round-infeasible`；预算超时 → `422 search-timeout`，均不改原态。
3. 用**旧容量**从当前在途做 BFS，求到 `L_e ≤ c'_e` 的**最少步**合法排空序列；
   不可达/超时 → `422 drain-*`，不改原态。
4. 一次性提交排空轨迹、新容量与新单轮序列并原子落盘；返回 `switch` 记录
   （`drainSequence/drainTrace/finalLevels/newRoundSequence/elapsedMs`）。

所有求解共享 3 秒截止预算（部署/切换/卡死检测均在 3 秒内返回；题面场景实测 1～7 ms）。

## 语义与算法

- **触发原子性**：算子 `i` 可触发当且仅当对每条入边 `e=(s,i)` 有 `L_e ≥ r_e`，
  且对每条出边 `e=(i,d)` 有 `L_e + w_e ≤ c_e`；通过后入边减 `r_e`、出边加 `w_e`。
- **最小周期**：平衡方程 `n_s·w_e = n_d·r_e`。在弱连通图上以 `BigInt` 精确分数从算子 0
  传播比率，环上交叉相乘校验一致性（矛盾即 `balance-mismatch`）；取分母最小公倍数消去分母、
  再除最大公约数得本原正整数向量；`Σ n_i > 256` 判 `period-too-large`。
- **单轮序列**：在固定计数向量上 DFS + 失败状态记忆（状态由剩余计数唯一确定），
  候选按“优先读排空、写后余量紧”确定性排序；所有合法候选都会回溯，故 `none` 是完备结论；
  找到后再独立复跑复核“全程合法且回到全零”。
- **最少排空**：有限状态图（合法步保证 `0≤L≤c`）上 BFS + 父指针重建，首次到达目标即最短。
- 规模上界：n≤8、m≤16、计数和≤256；搜索节点/时间双预算保护 3 秒限制。

## Coq 证明

见 [`coq/FifoProof.v`](coq/FifoProof.v) 与 [`coq/README.md`](coq/README.md)。
已用 Coq 8.16.1 编译，9 个核心定理 `Print Assumptions` 均为
`Closed under the global context`（无 Axiom/Parameter/admit/占位），日志见
[`coq/verification.log`](coq/verification.log)（含 `COQ_VERIFY_OK`）。
要点：通用定理 `any_round_safe_and_returns` 证明**任意正整数轮**重复闭环轮始终不越界并回起点；
`ex_drain_minimum_two` 证明题面切换排空最少步为 2；`ex_bad_no_round_any_order` 用内核计算对
729 个长度 6 词的穷尽枚举 + 枚举完备性引理，证明容量 `(3,2,3)` 下空态起任何顺序都跑不完一轮。
复现：`bash coq/verify.sh` 或 `docker compose --profile coq run --rm coq-verify`。

## 自测与验证结果

- `node scripts/check-example.mjs`：题面 11 项关键数值断言全部通过。
- `node scripts/selftest.mjs [--outdir DIR] [--keep]`：79 项用例全过
  （核心模型、80 个随机连通配置的不变量/最短性性质、HTTP 全叙事、非法输入、
  3 秒时限、384 MiB 内存、重启保留、静态资源、Coq 日志与本机 coqc 实编译）。
  默认用 `mktemp -d /tmp/solo-check.XXXXXXXX` 建私有临时目录存放逐例 JSON 与日志，
  结束自动清理；`--outdir` 指定时保留 `summary.json` 与 `cases/`。
- 最近一次结果报告：[`docs/selftest-report.txt`](docs/selftest-report.txt)（79/79）、
  [`docs/ui-smoke-report.txt`](docs/ui-smoke-report.txt)（jsdom 20/20 交互断言、0 控制台错误）。

## 目录结构

```
.
├── server/
│   ├── model.js      # 纯领域核心：校验/精确周期/DFS 单轮/BFS 排空/仿真
│   ├── store.js      # JSON 原子持久化 + 首启样例播种
│   └── server.js     # HTTP API + 静态资源 + 证明文件
├── public/           # 调配台前端（index.html / app.js / styles.css，无构建）
├── samples/          # 5 个内置样本（含期望结果）
├── coq/              # FifoProof.v + verify.sh + Makefile + verification.log + README
├── scripts/          # check-example.mjs / selftest.mjs
├── docs/             # 验证报告
├── data/             # 运行期 state.json（挂载卷，首启自动生成）
├── Dockerfile
├── docker-compose.yml
├── .dockerignore
└── package.json
```

## 约束对照

| 约束 | 实现 |
| --- | --- |
| 算子 2～8、编号 0 起 | 校验 `nodes∈[2,8]`，UI/API 强制 |
| FIFO 1～16、跨算子、w/r 1～16、c 1～256 | 完整域校验 + 弱连通 BFS |
| 最小正周期总步 ≤256 | 本原计数向量求和校验 |
| 空态跑通一轮才上线 | deploy 必须找到并复核单轮序列 |
| 上线/切换/卡死 ≤3 秒 | 搜索共享 3s 截止；自测断言实测毫秒级 |
| 容量 1～现值、在途保护切换 | 严格范围 + 可行性前置 + 最少排空 + 失败回退 |
| 非法/失配/卡死退回不改原态 | 所有提交前计算；失败响应携带原 state；仅追加审计 |
| 重启保留 | `data/state.json` tmp+rename 原子写；compose 卷挂载 |
| Coq 验过、无自设公理与占位 | 8.16.1 编译 + 9× Closed + 随仓日志 |
| 内存 ≤384 MiB | compose `mem_limit: 384m`；health 上报 RSS（约 57 MB） |
| Docker Compose 启动 | `docker compose up --build` |
