(* =====================================================================
   FifoProof.v —— 多速率算子片上 FIFO 调配台的形式化证明

   与 server/model.js 的语义一一对应：
     * edge = 一条跨算子 FIFO：e_from/e_to 为源/目的算子编号，
       e_w 为源算子每次触发写入字数，e_r 为目的算子每次触发读出字数，
       e_c 为容量。
     * state 为按边下标对齐的在途字数列表。
     * fire op es st：算子 op 一次原子触发。每条边只依赖自己那一格的当前值
       （不同边互不相同），故按对齐列表逐格处理与“先统一判定、再统一更新”
       等价：读侧要求 l >= e_r，写侧要求 l + e_w <= e_c，否则返回 None。
     * runSeq：顺序执行一个算子词；traceSeq：记录每一步后的状态轨迹。

   本文件不使用任何 Axiom / Parameter / admit / 占位：
     - 通用定理（任意配置、任意正整数轮）由归纳法证明；
     - 题目样例的具体事实由 Coq 内核计算（vm_compute/reflexivity）出具证书；
     - 被拒绝容量 (3,2,3) 的“任何顺序都跑不完一轮”由对全部 3^6 个长度 6
       算子词的穷尽计算 + 枚举完备性引理证明。
   编译：coqc FifoProof.v   （Coq 8.16，仅依赖标准库；8.12+ 应可编译）
   ===================================================================== *)

Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
Import ListNotations.

(* --------------------------------------------------------------------- *)
(* 1. 模型定义                                                            *)
(* --------------------------------------------------------------------- *)

Record edge := mkEdge {
  e_from : nat;
  e_to   : nat;
  e_w    : nat;   (* 源算子每触发一次的写批量，1..16 *)
  e_r    : nat;   (* 目的算子每触发一次的读批量，1..16 *)
  e_c    : nat    (* 容量，1..256 *)
}.

Definition state := list nat.

Definition zeros (m : nat) : state := repeat 0 m.

(* allLe caps levels：逐格判断 levels[i] <= caps[i]（用于切换目标谓词） *)
Fixpoint allLe (caps levels : state) : bool :=
  match caps, levels with
  | c :: cs, l :: ls => (l <=? c) && allLe cs ls
  | _, _ => true
  end.

(* InBounds：Prop 版“每条边在途不超过容量”，长度对齐由 Forall2 保证 *)
Definition InBounds (es : list edge) (st : state) : Prop :=
  Forall2 (fun e l => l <= e_c e) es st.

(* 单条边对应格的触发效果；不满足前置条件时返回 None *)
Definition applyCell (op : nat) (e : edge) (l : nat) : option nat :=
  if Nat.eqb (e_from e) op then
    (* op 是该边源算子：出边不超容才写入 e_w *)
    if (l + e_w e) <=? e_c e then Some (l + e_w e) else None
  else if Nat.eqb (e_to e) op then
    (* op 是该边目的算子：入边够读才读出 e_r *)
    if e_r e <=? l then Some (l - e_r e) else None
  else
    (* op 与该边无关：该格不变 *)
    Some l.

(* 算子 op 的一次触发：逐边对齐处理，任一格非法则整体失败 *)
Fixpoint fire (op : nat) (es : list edge) (st : state) : option state :=
  match es, st with
  | [], _ => Some []
  | e :: es', l :: st' =>
      match applyCell op e l with
      | None => None
      | Some l' =>
          match fire op es' st' with
          | None => None
          | Some rest => Some (l' :: rest)
          end
      end
  | _ :: _, [] => None
  end.

(* fire 在 cons/cons 上的定义方程（供证明中精确展开） *)
Lemma fire_cons_unfold :
  forall op e es l st,
    fire op (e :: es) (l :: st) =
      match applyCell op e l with
      | None => None
      | Some l' =>
          match fire op es st with
          | None => None
          | Some rest => Some (l' :: rest)
          end
      end.
Proof. intros; reflexivity. Qed.

(* 顺序执行算子词；任一步失败即返回 None *)
Fixpoint runSeq (es : list edge) (ops : list nat) (st : state) : option state :=
  match ops with
  | [] => Some st
  | op :: ops' =>
      match fire op es st with
      | None => None
      | Some st1 => runSeq es ops' st1
      end
  end.

(* 记录执行轨迹：成功时返回 [初始态; 第一步后; ...; 末态] *)
Fixpoint traceSeq (es : list edge) (ops : list nat) (st : state) : option (list state) :=
  match ops with
  | [] => Some [st]
  | op :: ops' =>
      match fire op es st with
      | None => None
      | Some st1 =>
          match traceSeq es ops' st1 with
          | None => None
          | Some ts => Some (st :: ts)
          end
      end
  end.

(* 排空执行：跑完 w 后检查是否所有在途 <= 目标容量 nc *)
Fixpoint drainRun (es : list edge) (nc : state) (ops : list nat) (st : state) : bool :=
  match ops with
  | [] => allLe nc st
  | op :: ops' =>
      match fire op es st with
      | None => false
      | Some st1 => drainRun es nc ops' st1
      end
  end.

Definition allZero (st : state) : bool := forallb (fun x => Nat.eqb x 0) st.

(* 一个词是否“从空态跑通一轮并回到空态” *)
Definition completesRound (es : list edge) (w : list nat) : bool :=
  match runSeq es w (zeros (length es)) with
  | Some st => allZero st
  | None => false
  end.

(* 计数向量：cnt[i] = 算子 i 在词 w 中出现次数 *)
Fixpoint countOne (op : nat) (w : list nat) : nat :=
  match w with
  | [] => 0
  | o :: t => (if Nat.eqb o op then 1 else 0) + countOne op t
  end.

Definition countsVec (n : nat) (w : list nat) : list nat :=
  map (fun i => countOne i w) (seq 0 n).

(* 读写相抵平衡条件：cnt[from]*w = cnt[to]*r *)
Definition Balanced (es : list edge) (cnt : list nat) : Prop :=
  Forall (fun e => nth (e_from e) cnt 0 * e_w e = nth (e_to e) cnt 0 * e_r e) es.

(* 把词 R 重复 k 次（k 为正整数轮） *)
Fixpoint repeatList (k : nat) (w : list nat) : list nat :=
  match k with
  | 0 => []
  | S k' => w ++ repeatList k' w
  end.

(* 字母表 [0,n) 上长度恰好 k 的全部词（用于穷尽证明） *)
Fixpoint allWords (n : nat) (k : nat) : list (list nat) :=
  match k with
  | 0 => [[]]
  | S k' => flat_map (fun w => map (fun o => o :: w) (seq 0 n)) (allWords n k')
  end.

(* --------------------------------------------------------------------- *)
(* 2. 通用安全定理：任意配置下，合法触发不越界；已验证的闭环轮可重复任意   *)
(*    正整数轮，始终不越界并回到起点。                                    *)
(* --------------------------------------------------------------------- *)

Lemma applyCell_bounds :
  forall op e l l', l <= e_c e -> applyCell op e l = Some l' -> l' <= e_c e.
Proof.
  intros op e l l' Hle H.
  unfold applyCell in H.
  destruct (Nat.eqb (e_from e) op) as [|] eqn:Hf; simpl in H.
  - destruct ((l + e_w e) <=? e_c e) as [|] eqn:Hb; simpl in H; try discriminate.
    inversion H; subst.
    apply Nat.leb_le in Hb. lia.
  - destruct (Nat.eqb (e_to e) op) as [|] eqn:Ht; simpl in H.
    + destruct (e_r e <=? l) as [|] eqn:Hr; simpl in H; try discriminate.
      inversion H; subst.
      apply Nat.leb_le in Hr. lia.
    + inversion H; subst. exact Hle.
Qed.

Lemma fire_preserves_bounds :
  forall op es st st', InBounds es st -> fire op es st = Some st' -> InBounds es st'.
Proof.
  intros op es.
  induction es as [|e es IH]; intros st st' Hinv Hfire.
  { (* es = []：fire 恒返回空状态 *)
    simpl in Hfire.
    destruct st as [|l st]; inversion Hfire; subst; constructor. }
  { (* es = e :: es' *)
    destruct st as [|l st].
    { simpl in Hfire; discriminate. }
    inversion Hinv; subst.
    rewrite fire_cons_unfold in Hfire.
    destruct (applyCell op e l) as [l'|] eqn:HC.
    { simpl in Hfire.
      destruct (fire op es st) as [rest|] eqn:HR.
      { simpl in Hfire; inversion Hfire; subst.
        constructor.
        { apply applyCell_bounds with (op := op) (e := e) (l := l) (l' := l'); assumption. }
        { apply IH with (st := st) (st' := rest); assumption. } }
      { simpl in Hfire; discriminate. } }
    { simpl in Hfire; discriminate. } }
Qed.

Lemma traceSeq_all_bounded :
  forall es ops st ts, InBounds es st -> traceSeq es ops st = Some ts -> Forall (InBounds es) ts.
Proof.
  induction ops as [|op ops IH]; intros st ts Hinv Htr.
  - simpl in Htr; inversion Htr; subst.
    apply Forall_cons; [exact Hinv|apply Forall_nil].
  - simpl in Htr.
    destruct (fire op es st) as [st1|] eqn:Hf; try discriminate.
    destruct (traceSeq es ops st1) as [ts1|] eqn:Ht; try discriminate.
    inversion Htr; subst.
    apply Forall_cons.
    + exact Hinv.
    + apply IH with (st := st1) (ts := ts1).
      { apply fire_preserves_bounds with (op := op) (es := es) (st := st) (st' := st1).
        - exact Hinv.
        - exact Hf. }
      { exact Ht. }
Qed.

Lemma runSeq_app :
  forall es w1 w2 st st1,
    runSeq es w1 st = Some st1 ->
    runSeq es (w1 ++ w2) st = runSeq es w2 st1.
Proof.
  induction w1 as [|op w1 IH]; intros w2 st st1 H.
  - simpl in H; inversion H; subst; reflexivity.
  - simpl.
    simpl in H.
    destruct (fire op es st) as [st'|] eqn:Hf.
    + simpl in H.
      exact (IH w2 st' st1 H).
    + simpl in H; discriminate.
Qed.

Lemma runSeq_repeat_returns :
  forall es R z, runSeq es R z = Some z ->
    forall k, runSeq es (repeatList k R) z = Some z.
Proof.
  intros es R z HR k.
  induction k as [|k IH].
  - simpl; reflexivity.
  - simpl.
    rewrite runSeq_app with (w1 := R) (w2 := repeatList k R) (st := z) (st1 := z).
    + exact IH.
    + exact HR.
Qed.

Lemma runSeq_trace_exists :
  forall es w st st', runSeq es w st = Some st' ->
    exists ts, traceSeq es w st = Some ts.
Proof.
  induction w as [|op w IH]; intros st st' H.
  - exists [st]; reflexivity.
  - simpl in H.
    destruct (fire op es st) as [st1|] eqn:Hf.
    + simpl in H.
      destruct (IH st1 st' H) as [ts Hts].
      exists (st :: ts).
      simpl; rewrite Hf; simpl; rewrite Hts; reflexivity.
    + simpl in H; discriminate.
Qed.

(* 核心通用定理：若 R 是从有界初态 z 出发、合法且回到 z 的一轮，
   则对任意正整数 k，重复 k 轮仍合法、回到 z，且轨迹中每个状态都不越界。 *)
Theorem any_round_safe_and_returns :
  forall es R z, InBounds es z -> runSeq es R z = Some z ->
    forall k, 0 < k ->
      runSeq es (repeatList k R) z = Some z
      /\ exists ts, traceSeq es (repeatList k R) z = Some ts
         /\ Forall (InBounds es) ts.
Proof.
  intros es R z Hb HR k _Hk.
  pose proof (runSeq_repeat_returns es R z HR k) as Hret.
  split; [exact Hret|].
  destruct (runSeq_trace_exists es (repeatList k R) z z Hret) as [ts Hts].
  exists ts.
  split; [exact Hts|].
  exact (traceSeq_all_bounded es (repeatList k R) z ts Hb Hts).
Qed.

(* 穷尽枚举的完备性：字母表内、长度 k 的任意词都在 allWords n k 中 *)
Lemma allWords_complete :
  forall n k w, length w = k -> (forall o, In o w -> o < n) -> In w (allWords n k).
Proof.
  induction k as [|k IH]; intros w Hlen Halph.
  - destruct w as [|o w].
    + simpl; left; reflexivity.
    + simpl in Hlen; discriminate Hlen.
  - destruct w as [|o w].
    + simpl in Hlen; discriminate Hlen.
    + simpl in Hlen.
      assert (Hlw : length w = k) by lia.
      assert (Ho : o < n) by (apply Halph; simpl; left; reflexivity).
      assert (HwAlpha : forall x, In x w -> x < n).
      { intros x Hx; apply Halph; simpl; right; exact Hx. }
      pose proof (IH w Hlw HwAlpha) as HInW.
      simpl.
      apply in_flat_map.
      exists w; split; [exact HInW|].
      apply in_map_iff.
      exists o; split; [reflexivity|].
      rewrite in_seq; lia.
Qed.

Lemma existsb_false_inv :
  forall A (f : A -> bool) l, existsb f l = false ->
    forall x, In x l -> f x = false.
Proof.
  induction l as [|a l IH]; simpl; intros H x Hx.
  - simpl in Hx; contradiction.
  - destruct (f a) eqn:fa; simpl in H.
    + discriminate.
    + destruct Hx as [Hxa|Hx].
      * subst; exact fa.
      * exact (IH H x Hx).
Qed.

(* --------------------------------------------------------------------- *)
(* 3. 题目样例的具体证书（数值与 server/model.js、题面完全一致）          *)
(* --------------------------------------------------------------------- *)

(* 题面配置：0→1(写3,读2,容6)，0→2(写1,读2,容4)，1→2(写1,读3,容3) *)
Definition ex_edges : list edge := [
  mkEdge 0 1 3 2 6;
  mkEdge 0 2 1 2 4;
  mkEdge 1 2 1 3 3
].

(* 最小周期计数 (2,3,1) 对应的一条单轮词（JS 搜索在原容量与 (4,2,3) 下均找到它） *)
Definition ex_round : list nat := [0;1;0;1;1;2].

Lemma ex_zero_inbounds : InBounds ex_edges (zeros 3).
Proof. unfold InBounds, zeros; simpl; repeat constructor; lia. Qed.

(* 证书 1：单轮词从空态合法执行并回到 (0,0,0) *)
Lemma ex_round_run : runSeq ex_edges ex_round (zeros 3) = Some [0;0;0].
Proof. vm_compute. reflexivity. Qed.

Lemma ex_round_completes_bool : completesRound ex_edges ex_round = true.
Proof. vm_compute. reflexivity. Qed.

(* 题面演示前缀 0,1,0,1,0 -> 在途 (5,3,2) *)
Lemma ex_demo_prefix_run : runSeq ex_edges [0;1;0;1;0] [0;0;0] = Some [5;3;2].
Proof. vm_compute. reflexivity. Qed.

(* 容量收缩 (6,4,3)->(4,2,3) 的最少排空序列 [1,2]：(5,3,2)->(3,1,0) *)
Lemma ex_drain_run : runSeq ex_edges [1;2] [5;3;2] = Some [3;1;0].
Proof. vm_compute. reflexivity. Qed.

Lemma ex_drain_target_reached : allLe [4;2;3] [3;1;0] = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ex_drain_start_not_target : allLe [4;2;3] [5;3;2] = false.
Proof. vm_compute. reflexivity. Qed.

(* 逐一枚举 3 个算子在起点 (5,3,2) 的第一步：
   算子 0 写 e0 后 8>6 被拒；算子 2 读 e2 时 2<3 被拒；
   算子 1 成功到 (3,3,3)，但 e1 在途 3 > 新容量 2，未达标。 *)
Lemma ex_one_step_no_target :
  forall o, o < 3 ->
    match fire o ex_edges [5;3;2] with
    | Some s => allLe [4;2;3] s = false
    | None => True
    end.
Proof.
  intros o Ho.
  destruct o as [|o1].
  - exact I.
  - destruct o1 as [|o2].
    + vm_compute. reflexivity.
    + destruct o2 as [|o3].
      * exact I.
      * lia.
Qed.

(* 不存在长度 0 或 1 的合法排空路径到达目标；长度 2 的 [1,2] 可达，
   故排空最少步恰为 2（与后端 BFS 结果一致）。 *)
Lemma ex_no_drain_len_le_1 :
  forall w, length w <= 1 -> (forall o, In o w -> o < 3) ->
    drainRun ex_edges [4;2;3] w [5;3;2] = false.
Proof.
  intros w Hlen Hall.
  destruct w as [|o w'].
  - (* w = []：零步即不达标 *)
    exact ex_drain_start_not_target.
  - destruct w' as [|o' w''].
    + (* w = [o]，长度 1；由 Hall 得 o < 3，对三个算子逐一计算 *)
      assert (Ho : o < 3) by (apply Hall; simpl; left; reflexivity).
      destruct o as [|o1].
      * (* o = 0：写 e0 后 8 > 6，触发被拒，排空失败 *)
        vm_compute; reflexivity.
      * destruct o1 as [|o2].
        -- (* o = 1：成功到 (3,3,3)，但 e1 在途 3 > 新容量 2 *)
           vm_compute; reflexivity.
        -- destruct o2 as [|o3].
           ++ (* o = 2：读 e2 时 2 < 3，触发被拒 *)
              vm_compute; reflexivity.
           ++ (* o >= 3 与 Ho 矛盾 *)
              lia.
    + (* w 至少含两个算子，与 length w <= 1 矛盾 *)
      simpl in Hlen; exfalso; lia.
Qed.

Theorem ex_drain_minimum_two :
  drainRun ex_edges [4;2;3] [1;2] [5;3;2] = true
  /\ runSeq ex_edges [1;2] [5;3;2] = Some [3;1;0]
  /\ allLe [4;2;3] [3;1;0] = true
  /\ (forall w, length w <= 1 -> (forall o, In o w -> o < 3) ->
       drainRun ex_edges [4;2;3] w [5;3;2] = false).
Proof.
  split.
  - vm_compute. reflexivity.
  - split.
    + exact ex_drain_run.
    + split.
      * exact ex_drain_target_reached.
      * exact ex_no_drain_len_le_1.
Qed.

(* 切换后的新容量 (4,2,3)：排空终点 (3,1,0) 在新容量内，且同一轮词仍可空态跑通 *)
Definition ex_new_edges : list edge := [
  mkEdge 0 1 3 2 4;
  mkEdge 0 2 1 2 2;
  mkEdge 1 2 1 3 3
].

Lemma ex_new_zero_inbounds : InBounds ex_new_edges (zeros 3).
Proof. unfold InBounds, zeros; simpl; repeat constructor; lia. Qed.

Lemma ex_new_end_inbounds : InBounds ex_new_edges [3;1;0].
Proof. unfold InBounds; simpl; repeat constructor; lia. Qed.

Lemma ex_new_round_run : runSeq ex_new_edges ex_round (zeros 3) = Some [0;0;0].
Proof. vm_compute. reflexivity. Qed.

(* 旧容量与新容量下，样例轮对任意正整数 k 都安全回起点（通用定理的具体实例） *)
Theorem ex_old_round_any_positive_round :
  forall k, 0 < k ->
    runSeq ex_edges (repeatList k ex_round) (zeros 3) = Some (zeros 3)
    /\ exists ts, traceSeq ex_edges (repeatList k ex_round) (zeros 3) = Some ts
       /\ Forall (InBounds ex_edges) ts.
Proof.
  intros k Hk.
  exact (any_round_safe_and_returns ex_edges ex_round (zeros 3)
          ex_zero_inbounds ex_round_run k Hk).
Qed.

Theorem ex_new_round_any_positive_round :
  forall k, 0 < k ->
    runSeq ex_new_edges (repeatList k ex_round) (zeros 3) = Some (zeros 3)
    /\ exists ts, traceSeq ex_new_edges (repeatList k ex_round) (zeros 3) = Some ts
       /\ Forall (InBounds ex_new_edges) ts.
Proof.
  intros k Hk.
  exact (any_round_safe_and_returns ex_new_edges ex_round (zeros 3)
          ex_new_zero_inbounds ex_new_round_run k Hk).
Qed.

(* --------------------------------------------------------------------- *)
(* 4. 最小正周期计数 (2,3,1) 的数论证明：任意正整数平衡向量都是 (2k,3k,k)  *)
(* --------------------------------------------------------------------- *)

Theorem ex_period_counts_minimal :
  forall c0 c1 c2, 0 < c0 -> 0 < c1 -> 0 < c2 ->
    c0 * 3 = c1 * 2 ->
    c0 * 1 = c2 * 2 ->
    c1 * 1 = c2 * 3 ->
    c0 = 2 * c2 /\ c1 = 3 * c2 /\ 6 <= c0 + c1 + c2.
Proof. intros; lia. Qed.

Lemma ex_bad_balanced : Balanced
  [ mkEdge 0 1 3 2 3; mkEdge 0 2 1 2 2; mkEdge 1 2 1 3 3 ] [2;3;1].
Proof. unfold Balanced; simpl; repeat constructor; simpl; lia. Qed.

(* --------------------------------------------------------------------- *)
(* 5. 被拒容量 (3,2,3)：穷尽证明空态起任何长度 6 的顺序都跑不完一轮        *)
(*    最小周期计数 (2,3,1) 恰含 6 次触发且算子均在 0..2，故该结论覆盖      *)
(*    “何种顺序都跑不完一轮”。                                            *)
(* --------------------------------------------------------------------- *)

Definition ex_bad_edges : list edge := [
  mkEdge 0 1 3 2 3;
  mkEdge 0 2 1 2 2;
  mkEdge 1 2 1 3 3
].

(* 对 3^6 = 729 个长度 6 的算子词逐一计算：没有一个能从空态合法回到空态。
   该计算由 Coq 内核虚拟机执行并以 reflexivity 出证，不是外部搜索结果。 *)
Lemma ex_bad_exhaustive_no_round :
  existsb (completesRound ex_bad_edges) (allWords 3 6) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem ex_bad_no_round_any_order :
  forall w, length w = 6 -> (forall o, In o w -> o < 3) ->
    runSeq ex_bad_edges w (zeros 3) <> Some (zeros 3).
Proof.
  intros w Hlen Halph.
  pose proof (allWords_complete 3 6 w Hlen Halph) as Hin.
  pose proof (existsb_false_inv (list nat) (completesRound ex_bad_edges)
               (allWords 3 6) ex_bad_exhaustive_no_round w Hin) as Hf.
  intro Hrun.
  simpl in Hrun.
  unfold completesRound in Hf.
  simpl in Hf.
  rewrite Hrun in Hf.
  vm_compute in Hf.
  discriminate.
Qed.

(* 对字母表 {0,1,2} 上的词，词长等于三个算子计数之和 *)
Lemma length_eq_counts3 :
  forall w, (forall o, In o w -> o < 3) ->
    length w = countOne 0 w + countOne 1 w + countOne 2 w.
Proof.
  induction w as [|o w IH]; intros Halph.
  - simpl; reflexivity.
  - assert (Hw : forall x, In x w -> x < 3).
    { intros x Hx; apply Halph; simpl; right; exact Hx. }
    specialize (IH Hw).
    assert (Ho : o < 3) by (apply Halph; simpl; left; reflexivity).
    destruct o as [|o1].
    + simpl in *; lia.
    + destruct o1 as [|o2].
      * simpl in *; lia.
      * destruct o2 as [|o3].
        -- simpl in *; lia.
        -- lia.
Qed.

(* 把“周期计数必须是 (2,3,1) 的倍数”与穷尽无解合起来：
   对容量 (3,2,3)，不存在满足相抵计数的单轮序列。 *)
Theorem ex_bad_config_cannot_run_one_round :
  forall w, countsVec 3 w = [2;3;1] -> (forall o, In o w -> o < 3) ->
    runSeq ex_bad_edges w (zeros 3) <> Some (zeros 3).
Proof.
  intros w Hc Halph.
  assert (Hlen : length w = 6).
  { pose proof (length_eq_counts3 w Halph) as HL.
    unfold countsVec in Hc.
    simpl in Hc.
    injection Hc as E0 E1 E2.
    lia. }
  exact (ex_bad_no_round_any_order w Hlen Halph).
Qed.

(* --------------------------------------------------------------------- *)
(* 6. 假设核查：以下定理均 Closed under the global context（无公理）         *)
(* --------------------------------------------------------------------- *)

Print Assumptions any_round_safe_and_returns.
Print Assumptions ex_old_round_any_positive_round.
Print Assumptions ex_new_round_any_positive_round.
Print Assumptions ex_period_counts_minimal.
Print Assumptions ex_drain_minimum_two.
Print Assumptions ex_no_drain_len_le_1.
Print Assumptions ex_bad_exhaustive_no_round.
Print Assumptions ex_bad_no_round_any_order.
Print Assumptions ex_bad_config_cannot_run_one_round.
