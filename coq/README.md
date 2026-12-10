# Coq 形式化证明（`FifoProof.v`）

本目录包含调配台核心语义的 Coq 证明。**无任何自设公理、`Parameter`、`admit` 或占位**：
所有定理在 Coq 8.16.1 下编译通过，`Print Assumptions` 对每个核心定理均输出
`Closed under the global context`（见 `verification.log`，末尾有 `COQ_VERIFY_OK`）。

## 复现验证

```bash
# 方式一：本机已装 Coq（>= 8.16，仅需标准库）
bash verify.sh                 # 生成 verification.log

# 方式二：Docker（无需本机安装 Coq）
docker compose --profile coq run --rm coq-verify

# 方式三：直接编译
coqc FifoProof.v
```

`docker compose --profile coq` 使用 `coqorg/coq:8.16.1` 镜像，把本目录挂载到 `/coq`
并执行 `verify.sh`。

## 模型与 JS 实现的对应

| Coq 定义 | `server/model.js` | 含义 |
| --- | --- | --- |
| `edge { e_from; e_to; e_w; e_r; e_c }` | `{from,to,w,r,c}` | 一条跨算子 FIFO |
| `state := list nat`（按边下标对齐） | `levels[]` | 各 FIFO 在途字数 |
| `applyCell` / `fire` | `checkOp` + `applyStep` / `fireOp` | 原子触发：入边够读（`l >= e_r`）且出边不超容（`l+e_w <= e_c`），否则 `None` |
| `runSeq` | `runOps` | 顺序执行算子词 |
| `traceSeq` | `runOps` 的 `trace` | 每步后状态轨迹 |
| `allLe caps levels` | 排空目标判定 `lv <= cap'` | 在途不超过新容量 |
| `Balanced` | `computePeriod` 的方程 | `cnt[from]*w = cnt[to]*r` |
| `allWords n k` + `allWords_complete` | 穷尽搜索的完备性直觉 | 字母表内长度 k 的全部词 |

## 证明内容与题目要求的对应

1. **任意正整数轮不越界、回起点（通用定理）**
   - `applyCell_bounds`：单次格更新在前置条件成立时不越过容量。
   - `fire_preserves_bounds`：一次完整触发保持 `InBounds`（所有边 `level <= cap`）。
   - `traceSeq_all_bounded`：成功轨迹上的**每个**状态都在界内。
   - `runSeq_app` / `runSeq_repeat_returns`：闭环轮 R（`runSeq es R z = Some z`）
     重复 k 次仍回到 z。
   - 核心定理 **`any_round_safe_and_returns`**：对任意配置 `es`、闭环轮 `R`、
     有界初态 `z` 和任意 `k > 0`，重复 k 轮后回到 `z`，且轨迹中所有状态不越界。
   - 题目样例实例：`ex_old_round_any_positive_round`（容量 (6,4,3)）与
     `ex_new_round_any_positive_round`（切换后容量 (4,2,3)），其闭环词
     `ex_round = [0;1;0;1;1;2]` 由 `vm_compute` 证书
     `ex_round_run` / `ex_new_round_run` 验证从空态回到 `[0;0;0]`。

2. **最小正周期 (2,3,1) 的数论证明**
   - `ex_period_counts_minimal`：任何满足样例三边平衡方程的正整数计数
     `(c0,c1,c2)` 都必有 `c0 = 2*c2`、`c1 = 3*c2`、`c0+c1+c2 >= 6`，
     故本原最小正周期即 `(2,3,1)`、总步 6。

3. **容量切换与“排空最少步”**
   - 题面演示前缀证书 `ex_demo_prefix_run`：`[0;1;0;1;0]` 从空态到 `[5;3;2]`。
   - 排空证书 `ex_drain_run`：`[1;2]` 从 `[5;3;2]`（旧容量 (6,4,3)）到 `[3;1;0]`；
     `ex_drain_target_reached` 证明 `[3;1;0] <= [4;2;3]`。
   - 最少性：`ex_drain_start_not_target`（0 步不达标）、
     `ex_one_step_no_target`（枚举算子 0/1/2 的全部第一步：0 超容被拒、
     1 到 `(3,3,3)` 但 e1=3>新容 2、2 读不足被拒）、
     `ex_no_drain_len_le_1`（任意长度 ≤1 的合法词都到不了目标），
     结合长度 2 的可达序列，定理 **`ex_drain_minimum_two`** 证明最少排空步恰为 2。
   - 切换安全性：`ex_new_end_inbounds` 证明排空终点在新容量 (4,2,3) 内。

4. **被拒容量 (3,2,3)：空态起任何顺序都跑不完一轮（穷尽证明）**
   - `ex_bad_balanced`：该容量下速率方程仍要求计数 `[2;3;1]`。
   - `ex_bad_exhaustive_no_round`：由 Coq 内核 `vm_compute` 对
     `allWords 3 6`（算子字母表 {0,1,2} 上长度 6 的全部 729 个词）逐一计算
     `completesRound`，结果 `existsb ... = false`。
   - `allWords_complete`：任何长度 6、算子均在 0..2 的词都在枚举中；
     `existsb_false_inv` 把布尔穷尽结果转为逐词结论；
     定理 **`ex_bad_no_round_any_order`** 证明这些词没有一个能从空态回到空态。
   - `length_eq_counts3` 与 **`ex_bad_config_cannot_run_one_round`** 进一步覆盖
     所有计数向量恰为 `[2;3;1]` 的词（其长度必为 6、算子必在 0..2），
     与后端对 `(3,2,3)` 返回 `round-infeasible` 并退回原态完全一致。

## 计算证书的性质

`vm_compute; reflexivity` 由 Coq 内核虚拟机执行归约并以 `eq_refl` 出证，
不是调用外部搜索器，也不引入公理；枚举完备性由归纳引理保证，因此
“穷尽所有顺序”是形式化结论而非测试抽样。
