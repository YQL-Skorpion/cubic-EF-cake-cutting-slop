import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgLinearAlgebra
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section2.ParametersAndBase
import LeanAlmostCubic.Section2.AttemptProg
import LeanAlmostCubic.Section2.SecondDivProg

/-!
# Section 2: the division of a group as one register program

This file runs the whole division of Section 2 of `good_docs/near_cubic.tex` (lines 106–271,
PDF pp. 2–5) inside `ProgM n`, as `ExecInput.executeDivisionM`, and proves with an
outcome-dependent `ProgSpec` what it achieves and what it costs.

* **The first attempt.** We compute the base grants without options (`prepareBaseGrantsM`) and
  round them on the `m₀` initial cells with budget `min (8 (s + 1)) k`. On success we return the
  rematching and the `k + g` color charts: label `ℓ` receives its current content followed by its
  rounded base grant (`firstLabel`), and every group keeps its rounded bank (`firstBank`).
* **The restarts.** On an overrun with `u > 8 (s + 1)` pairs we restart, at most `k` times. Each
  restart computes the statistic `Q` on the current cells (`computeStepQM`), the option rates
  around the median score (`buildOptionRatesM`), the reserve `2 p λ` and the base grants, and
  rounds them with budget `2 u` and the pairs found so far as designated pairs. On an overrun we
  restart with the `2 u + 1` new pairs. On success we read the values of the rounded pieces
  (`readSecondDivM`) and settle the second division (`settleSecondDivisionM`).

## Main results

* `executeDivisionM_full_spec`: the division never fails, uses at most `opsExec` operations, and
  asks at most `costExec a` queries on the paths that end in the outcome `a`. Its outcome
  satisfies `FullPost`: on a first-attempt success the facts `FirstOutput` (partition, shortfalls
  at most `τ_{|G|}` times the child bank, margins above `18 γ` that cover every child bank), and on
  a restart success `SecondDivPost` for the facts `SecondDivFacts` that the restart provides
  (`RestartFacts.toSecondDivFacts`), including the prescribed plan of `C` with both sides larger
  than `3u/8`.
* `costExec_first_le`, `costExec_restart_le`: at most `C_round_q k² (s + 1) log(2k)` queries on a
  first-attempt success and at most `C_round_q k² u log(2k)` on a restart success with `u`
  designated pairs. The restart budgets `2 u_r` grow geometrically, so the attempts together use
  at most `10 u` budget units (`restartStepM_spec`).
* `opsExec_le`: at most `C_round_a (k + |U| + L₀ + 1)^40` operations, where `L₀` is the number of
  intervals of the initial cells.
* `first_chart_len_le`, `restart_chart_len_le`: every output color chart has at most
  `L₀ + C_seg (k + 1)³` intervals.

## Design notes

* **Tagged cells.** On an overrun, `runRoundingAttemptM` returns the current cells but forgets
  the initial cell of each. A restart needs it, since the base grant of label `ℓ` on a cell is the
  rate `planRate ℓ c` of its initial cell `c`. So we run the rounds on cells tagged by their initial
  cell (`roundsTagM`, `runRoundingAttemptTagM`), with the inner layers `attemptRoundM`,
  `processCellM` and `finalizeM` of `AttemptProg` and their specifications. `TagPost` adds to
  `AttemptPost` that every returned cell lies in its initial cell, and bounds the intervals.
* **Queries by outcome.** A `ProgSpec` has one query budget for all paths. To state that a restart
  success with `u` pairs costs `O(k² u log(2k))`, we use `ProgSpecR`, in which the continuation is
  handed the unused part `Q - cost a` of the budget.
* **Colors.** The first attempt rounds the `k` labels and the `g` group banks (the reserve is `0`
  and is dropped). A restart rounds these and the `p` copies of each option family. The group `C`
  must be a whole positive group (`Facts.C_iff`), so that there are at most `1 + (k - |C|)` groups
  and at most `4 k` colors.
* **The null group.** Its bank stays a child bank of its own, here and in `SecondDivPost`. Every
  positive buyer's margin covers every child bank, so the next stage may give it to any null label.
-/

namespace LeanAlmostCubic.Section2

open Finset Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ## Cells that remember their initial cell -/

/-- The outcome of an attempt on tagged cells. On an overrun, every returned cell keeps the tag of
the initial cell it came from. -/
inductive TagResult (n k C : ℕ) (τ : Type) where
  | overrun (pairs : List (Fin k × Fin k)) (cells : List (AttemptCell n k C × τ))
  | success (colorCharts : Fin C → Chart n)

variable {k C : ℕ} {τ : Type}

/-- An attempt result as a tagged one. (`finalizeM` never overruns.) -/
def TagResult.ofAttempt : AttemptResult n k C → TagResult n k C τ
  | .overrun p _ => .overrun p []
  | .success cc => .success cc

/-- All cells after the reduction of a round. Each output cell inherits the tag of its parent. -/
def processCellsTagM [NeZero k] [NeZero C] (X : AttemptCtx n k) :
    List (AttemptCell n k C × τ) → ProgM n (List (AttemptCell n k C × τ))
  | [] => pure []
  | c :: cs => do
    let a ← processCellM X c.1
    let b ← processCellsTagM X cs
    pure (a.map (fun x => (x, c.2)) ++ b)

/-- The tagged cells with new fractions. -/
def withFracsT (cells : List (AttemptCell n k C × τ))
    (g : Fin (cells.map Prod.fst).length → Fin C → Reg) : List (AttemptCell n k C × τ) :=
  (List.finRange (cells.map Prod.fst).length).map fun c =>
    ({ (cells.map Prod.fst)[c] with fR := g c }, (cells.map Prod.snd)[c.val]'(by simpa using c.2))

/-- `fuel` more rounds of the attempt on tagged cells, followed by the final assignment. This is
`roundsM`, except that every cell carries the tag of its initial cell. -/
def roundsTagM [NeZero k] [NeZero C] (X : AttemptCtx n k) (w : ℕ) :
    ℕ → List (AttemptCell n k C × τ) → List (Fin k × Fin k) → ProgM n (TagResult n k C τ)
  | 0, cells, _ => do
    let res ← finalizeM X (cells.map Prod.fst)
    pure (TagResult.ofAttempt res)
  | fuel + 1, cells, pairs => do
    let res ← attemptRoundM X.posB X.C_set (cellsValR (cells.map Prod.fst))
      (cellsFR (cells.map Prod.fst)) X.xiR w pairs
    match res.2 with
    | none => pure (.overrun res.1 cells)
    | some fRed => do
      let cells' ← processCellsTagM X (withFracsT cells fRed)
      roundsTagM X w fuel cells' res.1

/-- **One rounding attempt on tagged cells.** This is `runRoundingAttemptM` with `roundsTagM`
in place of `roundsM`. -/
def runRoundingAttemptTagM [NeZero k] [NeZero C] (X₀ : AttemptCtx n k) (Uc : Chart n) (w : ℕ)
    (cells : List (AttemptCell n k C × τ)) (initPairs : List (Fin k × Fin k)) :
    ProgM n (TagResult n k C τ) := do
  let zR ← emitConst 0
  let oneR ← emitConst 1
  let twoR ← emitConst 2
  let totR ← ofFnM k fun i =>
    if i ∈ X₀.posB then totalChartValM Uc (X₀.buyer i) else pure zR
  roundsTagM { X₀ with totR := totR, zR := zR, oneR := oneR, twoR := twoR } w (rounds_J k) cells
    initPairs

section TagBasics

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs₁ regs₂ : List ℝ}

theorem map_fst_withFracsT (cells : List (AttemptCell n k C × τ))
    (g : Fin (cells.map Prod.fst).length → Fin C → Reg) :
    (withFracsT cells g).map Prod.fst = withFracs (cells.map Prod.fst) g := by
  unfold withFracsT withFracs
  rw [List.map_map]
  rfl

theorem tag_withFracsT {cells : List (AttemptCell n k C × τ)}
    {g : Fin (cells.map Prod.fst).length → Fin C → Reg} {y : AttemptCell n k C × τ}
    (hy : y ∈ withFracsT cells g) :
    ∃ x ∈ cells, x.2 = y.2 ∧ ∀ regs : List ℝ, cellSet regs y.1 = cellSet regs x.1 := by
  unfold withFracsT at hy
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
  refine ⟨cells[c.val]'(by simpa using c.2), List.getElem_mem _, by simp, fun regs => ?_⟩
  simp [cellSet]

/-- Processing one cell after processing the rest: the facts of `processCellsM_spec` for a list
`c :: cs`, from those for `c` and for `cs`. -/
theorem procsPost_cons {c : AttemptCell n k C} {cs a b : List (AttemptCell n k C)}
    (hok : ∀ x ∈ c :: cs, CellOK V X U regs x)
    (hdisj : (c :: cs).Pairwise fun a b => Disjoint (cellSet regs a) (cellSet regs b))
    (hp₁ : regs <+: regs₁) (hp₂ : regs₁ <+: regs₂)
    (ha : ProcPost V X U regs c a regs₁) (hb : ProcsPost V X U regs₁ cs b regs₂) :
    ProcsPost V X U regs (c :: cs) (a ++ b) regs₂ := by
  rw [List.pairwise_cons] at hdisj
  have hcs : ∀ c' ∈ cs, CellOK V X U regs c' := fun c' h => hok c' (List.mem_cons_of_mem _ h)
  have hSa : ∀ x ∈ a, cellSet regs₂ x = cellSet regs₁ x := fun x hx =>
    cellSet_of_isPrefix (ha.ok x hx).valid hp₂
  have hcs_set : (⋃ x ∈ cs, cellSet regs₁ x) = ⋃ x ∈ cs, cellSet regs x :=
    Set.iUnion₂_congr fun x hx => cellSet_of_isPrefix (hcs x hx).valid hp₁
  have hcovA : (⋃ x ∈ a, cellSet regs₂ x) = cellSet regs c := by
    rw [← ha.cover]; exact Set.iUnion₂_congr fun x hx => hSa x hx
  have hcovB : (⋃ y ∈ b, cellSet regs₂ y) = ⋃ x ∈ cs, cellSet regs x := by
    rw [← hcs_set, ← hb.cover]
  have hsubA : ∀ x ∈ a, cellSet regs₂ x ⊆ cellSet regs c := fun x hx => by
    rw [← hcovA]
    exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ a) => cellSet regs₂ y) x hx
  have hsubB : ∀ y ∈ b, cellSet regs₂ y ⊆ ⋃ x ∈ cs, cellSet regs x := fun y hy => by
    rw [← hcovB]
    exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ b) => cellSet regs₂ y) y hy
  have hcvA : ∀ i d, cvL V X U regs₂ a i d =
      nval V X U i (cellSet regs c) * evalReg regs (c.fR d) := fun i d => by
    rw [cvL_of_isPrefix ha.ok hp₂, ha.cv]
  have hcvB : ∀ i d, cvL V X U regs₂ b i d = cvL V X U regs cs i d := fun i d => by
    rw [hb.cv, cvL_of_isPrefix hcs hp₁]
  have hfc : freeCount regs₁ cs = freeCount regs cs := freeCount_of_isPrefix hcs hp₁
  refine ⟨fun x hx => ?_, ?_, ?_, fun i d => ?_, fun p q => ?_, fun x hx hf => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact (ha.ok x hx).mono hp₂
    · exact hb.ok x hx
  · rw [List.pairwise_append]
    refine ⟨ha.disj.imp_of_mem fun {x y} hx hy hd => ?_, hb.disj, fun x hx y hy => ?_⟩
    · rw [hSa x hx, hSa y hy]; exact hd
    · refine Set.disjoint_of_subset (hsubA x hx) (hsubB y hy) ?_
      exact Set.disjoint_iUnion₂_right.mpr fun z hz => hdisj.1 z hz
  · rw [biUnion_list_append, biUnion_list_cons, hcovA, hcovB]
  · rw [cvL_append, hcvA, hcvB]
    simp [cvL]
  · rw [l1L_append, l1L_of_isPrefix ha.ok hp₂]
    have h1 := ha.l1 p q
    have h2 := hb.l1 p q
    rw [l1L_of_isPrefix hcs hp₁] at h2
    simp only [l1L, List.map_cons, List.sum_cons] at h1 h2 ⊢
    linarith
  · rcases List.mem_append.mp hx with hx | hx
    · rw [(ha.ok x hx).fvals_of_isPrefix hp₂] at hf
      obtain ⟨hf₀, hw⟩ := ha.free x hx hf
      exact ⟨c, List.mem_cons_self, hf₀, by rw [cellWt_of_isPrefix (ha.ok x hx) hp₂]; exact hw⟩
    · obtain ⟨c₀, hc₀, hf₀, hw⟩ := hb.free x hx hf
      refine ⟨c₀, List.mem_cons_of_mem _ hc₀, ?_, ?_⟩
      · rwa [(hcs c₀ hc₀).fvals_of_isPrefix hp₁] at hf₀
      · rwa [cellWt_of_isPrefix (hcs c₀ hc₀) hp₁] at hw
  · rw [freeCount_append, freeCount_of_isPrefix ha.ok hp₂, freeCount_cons]
    have := ha.count
    have := hb.count
    omega
  · have := ha.len
    have := hb.len
    simp only [List.length_append, List.length_cons, freeCount_cons]
    omega
  · have := ha.seg
    have := hb.seg
    rw [segCount_append, freeCount_cons]
    simp only [segCount, List.map_cons, List.sum_cons] at *
    omega

/-- **Processing tagged cells.** The facts of `processCellsM_spec` hold for the cells without
their tags, and every output cell lies inside an input cell with the same tag. -/
theorem processCellsTagM_spec [NeZero k] [NeZero C] :
    ∀ (cells : List (AttemptCell n k C × τ)) (regs₀ : List ℝ), CtxOK V X U regs₀ →
      (∀ c ∈ cells, CellOK V X U regs₀ c.1) →
      (cells.map Prod.fst).Pairwise (fun a b => Disjoint (cellSet regs₀ a) (cellSet regs₀ b)) →
      ProgSpec (processCellsTagM X cells) V regs₀
        (2 * k * freeCount regs₀ (cells.map Prod.fst)) (procOps k C (cells.map Prod.fst))
        fun out regs' => ProcsPost V X U regs₀ (cells.map Prod.fst) (out.map Prod.fst) regs' ∧
          ∀ y ∈ out, ∃ x ∈ cells, x.2 = y.2 ∧ cellSet regs' y.1 ⊆ cellSet regs₀ x.1
  | [], _, _, _, _ => ProgSpec.pure_le ⟨⟨by simp, List.Pairwise.nil, by simp, by simp [cvL],
      by simp [l1L], by simp, by simp [freeCount], by simp, by simp [segCount]⟩, by simp⟩
  | c :: cs, regs, hX, hok, hdisj => by
    have hc := hok c List.mem_cons_self
    have hcs : ∀ c' ∈ cs, CellOK V X U regs c'.1 := fun c' h => hok c' (List.mem_cons_of_mem _ h)
    have hdisj' := hdisj
    rw [List.map_cons, List.pairwise_cons] at hdisj'
    unfold processCellsTagM
    simp only [List.map_cons] at hdisj ⊢
    unfold procOps
    rw [freeCount_cons, List.map_cons, List.sum_cons]
    refine ProgSpec.bind_sub (processCellM_spec hX hc) (by rw [Nat.mul_add]; omega) (by omega)
      fun a regs₁ hp₁ ha => ?_
    have hcs₁ : ∀ c' ∈ cs, CellOK V X U regs₁ c'.1 := fun c' h => (hcs c' h).mono hp₁
    have hdisj₁ : (cs.map Prod.fst).Pairwise
        fun a b => Disjoint (cellSet regs₁ a) (cellSet regs₁ b) := by
      have hcs' : ∀ x ∈ cs.map Prod.fst, CellOK V X U regs x := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hcs y hy
      refine hdisj'.2.imp_of_mem fun {x y} hx hy hd => ?_
      rw [cellSet_of_isPrefix (hcs' x hx).valid hp₁, cellSet_of_isPrefix (hcs' y hy).valid hp₁]
      exact hd
    have hfc : freeCount regs₁ (cs.map Prod.fst) = freeCount regs (cs.map Prod.fst) := by
      refine freeCount_of_isPrefix (V := V) (X := X) (U := U) (fun x hx => ?_) hp₁
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hcs y hy
    refine ProgSpec.bind_sub (processCellsTagM_spec cs regs₁ (hX.mono hp₁) hcs₁ hdisj₁)
      (by rw [hfc, Nat.mul_add]; omega) (by unfold procOps; omega) fun b regs₂ hp₂ ⟨hb, htb⟩ => ?_
    refine ProgSpec.pure_le ⟨?_, fun y hy => ?_⟩
    · rw [List.map_append, List.map_map]
      have hfa : (Prod.fst ∘ fun x : AttemptCell n k C => (x, c.2)) = id := rfl
      rw [hfa, List.map_id]
      refine procsPost_cons (fun x hx => ?_) hdisj hp₁ hp₂ ha hb
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hcs y hy
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        refine ⟨c, List.mem_cons_self, rfl, ?_⟩
        show cellSet regs₂ x ⊆ cellSet regs c.1
        rw [cellSet_of_isPrefix (ha.ok x hx).valid hp₂, ← ha.cover]
        exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ a) => cellSet regs₁ y) x hx
      · obtain ⟨x, hx, hxy, hsub⟩ := htb y hy
        refine ⟨x, List.mem_cons_of_mem _ hx, hxy, ?_⟩
        rwa [cellSet_of_isPrefix (hcs x hx).valid hp₁] at hsub

end TagBasics

/-! ## The final assignment, with the lengths of the charts -/

section FinalLen

variable {X : AttemptCtx n k} {U : Set ℝ} {regs : List ℝ}

theorem length_colorChartOf_le (L : List (AttemptCell n k C × Fin C)) (d : Fin C) :
    (colorChartOf L d).length ≤ segCount (L.map Prod.fst) := by
  induction L with
  | nil => simp [colorChartOf, segCount]
  | cons x L ih =>
    unfold colorChartOf at ih ⊢
    unfold segCount at ih ⊢
    rw [List.filter_cons]
    split_ifs
    · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega

/-- `finalizeM_spec`, together with the bound `segCount cells` on the length of every chart. -/
theorem finalizeLenM_spec [NeZero C] (hX : CtxOK V X U regs) {cells : List (AttemptCell n k C)}
    (hcs : CellsOK V X U regs cells) :
    ProgSpec (finalizeM X cells) V regs 0 (cells.length * (C * 1)) fun res regs' =>
      ∃ cc, res = .success cc ∧ (∀ d, ChartValid regs' V X.readers (cc d)) ∧
        (∀ d d', d ≠ d' → Disjoint (chartSet regs' (cc d)) (chartSet regs' (cc d'))) ∧
        (⋃ d, chartSet regs' (cc d)) = U ∧
        (∀ i d, |nval V X U i (chartSet regs' (cc d)) - cvL V X U regs cells i d| ≤
          freeWt V X U regs cells) ∧
        ∀ d, (cc d).length ≤ segCount cells := by
  unfold finalizeM
  refine ProgSpec.bind_sub (colorCellsM_spec cells regs hX hcs.ok) (Nat.zero_le _) le_rfl
    fun L regs' hp ⟨hL, hLc⟩ => ProgSpec.pure_le ⟨colorChartOf L, rfl, ?_⟩
  have hmemL : ∀ x ∈ L, x.1 ∈ cells := fun x hx => by
    rw [← hL]; exact List.mem_map_of_mem hx
  have hS : ∀ x ∈ L, chartSet regs' x.1.chart = cellSet regs x.1 := fun x hx =>
    cellSet_of_isPrefix (hcs.ok x.1 (hmemL x hx)).valid hp
  have hdL : L.Pairwise fun x y => Disjoint (cellSet regs x.1) (cellSet regs y.1) := by
    have := hcs.disj
    rw [← hL, List.pairwise_map] at this
    exact this
  have hset : ∀ d, chartSet regs' (colorChartOf L d) =
      ⋃ x ∈ L.filter (fun x => x.2 = d), cellSet regs x.1 := fun d => by
    rw [colorChartOf, chartSet_flatMap]
    exact Set.iUnion₂_congr fun x hx => hS x (List.mem_of_mem_filter hx)
  refine ⟨fun d => ?_, fun d d' hdd => ?_, ?_, fun i d => ?_, fun d => ?_⟩
  · refine chartValid_flatMap (fun x hx => ?_) ?_
    · exact (hcs.ok x.1 (hmemL x (List.mem_of_mem_filter hx))).valid.of_isPrefix hp
    · refine (hdL.filter _).imp_of_mem fun {x y} hx hy hd => ?_
      rw [hS x (List.mem_of_mem_filter hx), hS y (List.mem_of_mem_filter hy)]
      exact hd
  · rw [hset, hset]
    refine Set.disjoint_iUnion₂_left.mpr fun x hx => Set.disjoint_iUnion₂_right.mpr fun y hy => ?_
    have hx2 : x.2 = d := by simpa using (List.mem_filter.mp hx).2
    have hy2 : y.2 = d' := by simpa using (List.mem_filter.mp hy).2
    refine pairwise_rel_of_ne (fun a b h => h.symm) hdL x (List.mem_of_mem_filter hx) y
      (List.mem_of_mem_filter hy) fun hxy => hdd ?_
    rw [← hx2, ← hy2, hxy]
  · simp_rw [hset]
    rw [← hcs.cover, ← hL]
    ext y
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, List.mem_map, exists_prop]
    constructor
    · rintro ⟨d, x, ⟨hx, -⟩, hy⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, hy⟩
    · rintro ⟨c, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x.2, x, ⟨hx, rfl⟩, hy⟩
  · have hval : nval V X U i (chartSet regs' (colorChartOf L d)) =
        (L.map fun x => if x.2 = d then nval V X U i (cellSet regs x.1) else 0).sum := by
      rw [hset, nval_biUnion_list (fun x hx => (hcs.ok x.1
        (hmemL x (List.mem_of_mem_filter hx))).valid.measurableSet) (hdL.filter _),
        sum_map_filter_eq]
      simp
    have hcv : cvL V X U regs cells i d =
        (L.map fun x => nval V X U i (cellSet regs x.1) * evalReg regs (x.1.fR d)).sum := by
      rw [cvL, ← hL, List.map_map]
      rfl
    have hfw : freeWt V X U regs cells =
        (L.map fun x => if FreeF (fvals regs x.1) then cellWt V X U regs x.1 else 0).sum := by
      rw [freeWt, ← hL, List.map_map]
      rfl
    rw [hval, hcv, hfw, ← list_sum_map_sub]
    refine (abs_list_sum_map_le _ _).trans (List.sum_le_sum fun x hx => ?_)
    have hok := hcs.ok x.1 (hmemL x hx)
    have hnv := nval_nonneg (V := V) (X := X) (U := U) i (cellSet regs x.1)
    by_cases hf : FreeF (fvals regs x.1)
    · simp only [hf, ite_true]
      have h01 : |(if x.2 = d then (1 : ℝ) else 0) - evalReg regs (x.1.fR d)| ≤ 1 := by
        have h0 := hok.frac_nonneg d
        have h1 : evalReg regs (x.1.fR d) ≤ 1 := by
          rw [← hok.frac_sum]
          exact single_le_sum (f := fun d => evalReg regs (x.1.fR d))
            (fun d _ => hok.frac_nonneg d) (mem_univ d)
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      calc |(if x.2 = d then nval V X U i (cellSet regs x.1) else 0) -
            nval V X U i (cellSet regs x.1) * evalReg regs (x.1.fR d)|
          = nval V X U i (cellSet regs x.1) *
            |(if x.2 = d then (1 : ℝ) else 0) - evalReg regs (x.1.fR d)| := by
            rw [← abs_of_nonneg hnv, ← abs_mul, abs_of_nonneg hnv]
            congr 1
            split_ifs <;> ring
        _ ≤ nval V X U i (cellSet regs x.1) * 1 := mul_le_mul_of_nonneg_left h01 hnv
        _ ≤ cellWt V X U regs x.1 := by rw [mul_one]; exact nval_le_cellWt _ _
    · simp only [hf, ite_false]
      have hind : evalReg regs (x.1.fR d) = if d = x.2 then 1 else 0 := by
        rw [hLc x hx]
        exact firstPos_indicator (f := fvals regs x.1) hok.frac_nonneg hok.frac_sum hf d
      rw [hind]
      by_cases hd : x.2 = d
      · subst hd; simp
      · simp [hd, Ne.symm hd]
  · rw [← hL]
    exact length_colorChartOf_le L d

end FinalLen

/-! ## The rounds on tagged cells -/

/-- What an attempt on tagged cells returns: what `AttemptPost` says about the cells without their
tags, every returned cell inside the set of its tag, and the bound `Smax` on the number of
intervals of the returned cells or charts. -/
def TagPost (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (x eta eps : ℝ)
    (w Mmax Smax : ℕ) (cv0 : Fin k → Fin C → ℝ) (initPairs : List (Fin k × Fin k))
    (tagSet : τ → Set ℝ) : TagResult n k C τ → List ℝ → Prop
  | .overrun pairs cells, regs' =>
      AttemptPost V X U x eta eps w Mmax cv0 initPairs (.overrun pairs (cells.map Prod.fst))
        regs' ∧ (∀ y ∈ cells, cellSet regs' y.1 ⊆ tagSet y.2) ∧
        segCount (cells.map Prod.fst) ≤ Smax
  | .success cc, regs' =>
      AttemptPost V X U x eta eps w Mmax cv0 initPairs (.success cc) regs' ∧
        ∀ d, (cc d).length ≤ Smax

section TagRounds

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs' : List ℝ}

/-- **The rounds of an attempt on tagged cells** (`roundsM_spec`, with tags). -/
theorem roundsTagM_spec [NeZero k] [NeZero C] {x eta eps : ℝ} {w m₀ L₀ J : ℕ}
    {cv0 : Fin k → Fin C → ℝ} {initPairs : List (Fin k × Fin k)} {tagSet : τ → Set ℝ}
    (hx : 0 ≤ x) (hJx : (J : ℝ) * x ≤ eta / 2)
    (hdecay : ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J ≤ eps / 2)
    (heps : eps ≤ eta) (hJ : 1 ≤ J) :
    ∀ (fuel r : ℕ) (cells : List (AttemptCell n k C × τ)) (pairs : List (Fin k × Fin k))
      (regs₀ : List ℝ), r + fuel = J →
      RoundInv V X U x w m₀ L₀ cv0 initPairs r regs₀ (cells.map Prod.fst) pairs →
      (∀ y ∈ cells, cellSet regs₀ y.1 ⊆ tagSet y.2) →
      ProgSpec (roundsTagM X w fuel cells pairs) V regs₀ (fuel * (2 * k * blockB X w C))
        (fuel * roundOps k C (m₀ + J * blockB X w C) (L₀ + J * blockB X w C) +
          (m₀ + J * blockB X w C) * (C * 1))
        (TagPost V X U x eta eps w (m₀ + J * blockB X w C) (L₀ + J * blockB X w C) cv0
          initPairs tagSet)
  | 0, r, cells, pairs, regs, hr, hinv, _ => by
    obtain rfl : r = J := by omega
    rw [roundsTagM]
    have hlen := hinv.len
    have hseg := hinv.seg
    refine ProgSpec.bind_le (finalizeLenM_spec hinv.ctx hinv.cells_ok)
      (fun res regs' _ h => ProgSpec.pure (a := TagResult.ofAttempt res) ?_) (q₂ := 0) (op₂ := 0)
      (by simp) (by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                    exact Nat.mul_le_mul_right _ hlen)
    obtain ⟨cc, hres, hv, hd, hc, herr, hlc⟩ := h
    subst hres
    have hK : 0 ≤ (k : ℝ) * (3 / 4 : ℝ) ^ r := by positivity
    have hfw : freeWt V X U regs (cells.map Prod.fst) ≤ eps / 2 := by
      refine (freeWt_le hinv.free_wt).trans ?_
      have hfc : (freeCount regs (cells.map Prod.fst) : ℝ) ≤ ((2 * blockB X w C : ℕ) : ℝ) := by
        exact_mod_cast hinv.free_count hJ
      calc (freeCount regs (cells.map Prod.fst) : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ r)
          ≤ ((2 * blockB X w C : ℕ) : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_right hfc hK
        _ = ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ r := by ring
        _ ≤ eps / 2 := hdecay
    refine ⟨⟨hv, hd, hc, fun i hi d => ?_, fun i hi d => ?_⟩, fun d => (hlc d).trans hseg⟩
    · have h1 := herr i d
      have h2 := hinv.close i hi d
      calc |nval V X U i (chartSet regs' (cc d)) - cv0 i d|
          ≤ |nval V X U i (chartSet regs' (cc d)) - cvL V X U regs (cells.map Prod.fst) i d| +
            |cvL V X U regs (cells.map Prod.fst) i d - cv0 i d| := abs_sub_le _ _ _
        _ ≤ eps / 2 + eta / 2 := add_le_add (h1.trans hfw) (h2.trans hJx)
        _ ≤ eta := by linarith
    · rw [← hinv.exact i hi d]
      exact (herr i d).trans (hfw.trans (by
        have : 0 ≤ ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ r := by positivity
        linarith))
  | fuel + 1, r, cells, pairs, regs, hr, hinv, htag => by
    set cs := cells.map Prod.fst with hcsdef
    have hX := hinv.ctx
    have hcs := hinv.cells_ok
    have hok := hcs.ok
    set B := blockB X w C with hB
    set M := m₀ + J * B with hM
    set L := L₀ + J * B with hL
    have hrJ : r * B ≤ J * B := Nat.mul_le_mul_right _ (by omega)
    have hlen0 : cs.length ≤ m₀ + r * B := hinv.len
    have hseg0 : segCount cs ≤ L₀ + r * B := hinv.seg
    have hmM : cs.length ≤ M := by omega
    have hval : MatIs regs (cellsValR cs) (cellsVal V X U regs cs) := fun i c =>
      (hok _ (List.getElem_mem _)).val i
    have hfR : MatIs regs (cellsFR cs) (evalMat regs (cellsFR cs)) := fun c d =>
      ⟨(hok _ (List.getElem_mem _)).frac d, rfl⟩
    have hf : IsValidFractions (evalMat regs (cellsFR cs)) :=
      ⟨fun c d => (hok _ (List.getElem_mem _)).frac_nonneg d,
        fun c => (hok _ (List.getElem_mem _)).frac_sum⟩
    have hA1 : 20 * (cs.length + k + 1) ^ 4 * (C + 1) ^ 4 ≤
        20 * (M + k + 1) ^ 4 * (C + 1) ^ 4 := by
      have h1 := Nat.pow_le_pow_left (show cs.length + k + 1 ≤ M + k + 1 by omega) 4
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h1)
    have hR1 : 20 * (cs.length + k + 1) ^ 4 * (C + 1) ^ 4 ≤ roundOps k C M L := by
      unfold roundOps; omega
    rw [roundsTagM]
    refine ProgSpec.bind_sub (attemptRoundM_correct (posB := X.posB) (C_set := X.C_set)
      hval hfR hinv.xi hf hx hinv.pairs_in hinv.pairs_len) (Nat.zero_le _) (budget_first hR1)
      fun res regs₁ hp₁ ⟨_, hnone, hsome⟩ => ?_
    obtain ⟨more, hmore⟩ := hinv.pairs_init
    rcases hres : res.2 with _ | fRed
    · -- The budget overruns.
      obtain ⟨hin, ⟨new, hnew, hnewp⟩, hlen1, -⟩ := hnone hres
      refine ProgSpec.pure_le ⟨⟨hin, hlen1, ⟨more ++ new, by rw [hnew, hmore, List.append_assoc]⟩,
        fun p hp => ?_, hcs.mono hp₁, hmM⟩, fun y hy => ?_, by rw [← hcsdef]; omega⟩
      · rw [l1L_of_isPrefix hok hp₁]
        rw [hnew] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hinv.pairs_sep p hp
        · exact (hnewp p hp).2.trans_le (l1DiffOn_le_l1L cs _ _ _)
      · rw [cellSet_of_isPrefix (hok y.1 (List.mem_map_of_mem hy)).valid hp₁]
        exact htag y hy
    · -- The reduction succeeds.
      obtain ⟨hrange, hin, ⟨new, hnew, hnewp⟩, hlen1, hvalid, hcard, hfix, hposOut, hposPairs,
        hclose⟩ := hsome fRed hres
      set cells₁ := withFracs cs fRed with hcells₁
      have e₁ : (withFracsT cells fRed).map Prod.fst = cells₁ := map_fst_withFracsT cells fRed
      have hok₁ : ∀ c ∈ cells₁, CellOK V X U regs₁ c := by
        intro c hc
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
        have h := (hok cs[j] (List.getElem_mem _)).mono hp₁
        exact ⟨h.valid, h.raw, h.val, fun d => hrange j d, fun d => hvalid.1 j d, hvalid.2 j⟩
      have hdisj₁ : cells₁.Pairwise fun a b => Disjoint (cellSet regs₁ a) (cellSet regs₁ b) := by
        have h := hcs.disj
        rw [← List.map_getElem_finRange cs, List.pairwise_map] at h
        rw [hcells₁, withFracs, List.pairwise_map]
        have hS : ∀ c ∈ cs, cellSet regs₁ c = cellSet regs c := fun c hc =>
          cellSet_of_isPrefix (hok c hc).valid hp₁
        refine h.imp fun {a b} hab => ?_
        change Disjoint (cellSet regs₁ cs[a]) (cellSet regs₁ cs[b])
        rw [hS cs[a] (List.getElem_mem _), hS cs[b] (List.getElem_mem _)]
        exact hab
      have hfc₁ : freeCount regs₁ cells₁ ≤ B := by
        rw [hcells₁, freeCount_withFracs]; exact hcard
      have hproc : procOps k C cells₁ ≤ M * cellOps k C 0 + 7 * k * L := by
        rw [procOps_eq, hcells₁, length_withFracs, segCount_withFracs]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hmM) (Nat.mul_le_mul_left _ (by omega))
      have hq₁ : 2 * k * freeCount regs₁ cells₁ ≤ 2 * k * B := Nat.mul_le_mul_left _ hfc₁
      have hA : 20 * (cs.length + k + 1) ^ 4 * (C + 1) ^ 4 + procOps k C cells₁ ≤
          roundOps k C M L := by
        unfold roundOps; omega
      have hspec := processCellsTagM_spec (X := X) (U := U) (V := V) (withFracsT cells fRed) regs₁
        (hX.mono hp₁) (fun c hc => hok₁ c.1 (e₁ ▸ List.mem_map_of_mem hc)) (e₁ ▸ hdisj₁)
      rw [e₁] at hspec
      refine ProgSpec.bind_sub hspec (qbudget_split hq₁).1 (budget_split hA).1
        fun out regs₂ hp₂ ⟨hpost, htout⟩ => ?_
      have hp12 := hp₁.trans hp₂
      refine (roundsTagM_spec hx hJx hdecay heps hJ fuel (r + 1) out res.1 regs₂ (by omega)
        ?_ ?_).mono (qbudget_split hq₁).2 (budget_split hA).2 fun _ _ _ h => h
      · -- The invariant of round `r + 1`.
        have hcvOut : ∀ i d, cvL V X U regs₂ (out.map Prod.fst) i d =
            colorVal (cellsVal V X U regs cs) (evalMat regs₁ fRed) i d := fun i d => by
          rw [hpost.cv, cvL_withFracs hok hp₁]
        have hres_init : res.1 = initPairs ++ (more ++ new) := by
          rw [hnew, hmore, List.append_assoc]
        refine ⟨hX.mono hp12, hinv.xi.mono hp12, ⟨hpost.ok, hpost.disj, ?_⟩, hin, hlen1,
          ⟨more ++ new, hres_init⟩, fun p hp => ?_, fun i hi d => ?_, fun i hi d => ?_,
          fun c hc hfree => ?_, fun _ => ?_, ?_, ?_⟩
        · rw [hpost.cover, biUnion_withFracs, (hcs.mono hp₁).cover]
        · refine lt_of_lt_of_le ?_ (hpost.l1 p.1 p.2)
          rw [l1L_withFracs hok hp₁]
          rw [hnew] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv.pairs_sep p hp
          · exact (hnewp p hp).2.trans_le (l1DiffOn_le_l1L cs _ _ _)
        · have hstep : |colorVal (cellsVal V X U regs cs) (evalMat regs₁ fRed) i d -
              colorVal (cellsVal V X U regs cs) (evalMat regs (cellsFR cs)) i d| ≤ x := by
            by_cases hC : i ∈ X.C_set
            · exact hclose i hC d
            · rw [hposOut i (mem_sdiff.mpr ⟨hi, hC⟩) d, sub_self, abs_zero]; exact hx
          rw [hcvOut]
          have h2 := hinv.close i hi d
          rw [cvL_eq_colorVal] at h2
          calc |colorVal (cellsVal V X U regs cs) (evalMat regs₁ fRed) i d - cv0 i d|
              ≤ |colorVal (cellsVal V X U regs cs) (evalMat regs₁ fRed) i d -
                  colorVal (cellsVal V X U regs cs) (evalMat regs (cellsFR cs)) i d| +
                |colorVal (cellsVal V X U regs cs) (evalMat regs (cellsFR cs)) i d -
                  cv0 i d| := abs_sub_le _ _ _
            _ ≤ x + r * x := add_le_add hstep h2
            _ = ((r + 1 : ℕ) : ℝ) * x := by push_cast; ring
        · rw [hcvOut, hposPairs i (by rw [hres_init]; exact mem_endpoints_append hi) d,
            ← cvL_eq_colorVal, hinv.exact i hi d]
        · obtain ⟨c₀, hc₀, hf₀, hw⟩ := hpost.free c hc hfree
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc₀
          have hjfree : FreeF (fvals regs cs[j]) := by
            by_contra hnf
            have hnot : j ∉ freeCells (evalMat regs (cellsFR cs)) := by
              rw [mem_freeCells]; exact hnf
            have heq : evalMat regs₁ fRed j = evalMat regs (cellsFR cs) j :=
              funext (hfix j hnot)
            have h₀ : IsFreeCell (evalMat regs₁ fRed) j := hf₀
            unfold IsFreeCell at h₀
            rw [heq] at h₀
            exact hnf h₀
          have hw₀ := hinv.free_wt cs[j] (List.getElem_mem _) hjfree
          have hwt : cellWt V X U regs₁ cs[j] = cellWt V X U regs cs[j] :=
            cellWt_of_isPrefix (hok _ (List.getElem_mem _)) hp₁
          have hw' : cellWt V X U regs₂ c ≤ 3 / 4 * cellWt V X U regs₁ cs[j] := hw
          rw [hwt] at hw'
          calc cellWt V X U regs₂ c ≤ 3 / 4 * cellWt V X U regs cs[j] := hw'
            _ ≤ 3 / 4 * ((k : ℝ) * (3 / 4) ^ r) := by linarith
            _ = (k : ℝ) * (3 / 4) ^ (r + 1) := by ring
        · have := hpost.count
          show freeCount regs₂ (out.map Prod.fst) ≤ 2 * B
          omega
        · have h1 := hpost.len
          have h2 : cells₁.length = cs.length := length_withFracs cs fRed
          show (out.map Prod.fst).length ≤ m₀ + (r + 1) * B
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · have h1 := hpost.seg
          have h2 : segCount cells₁ = segCount cs := segCount_withFracs cs fRed
          show segCount (out.map Prod.fst) ≤ L₀ + (r + 1) * B
          rw [Nat.add_mul, Nat.one_mul]
          omega
      · -- The tags.
        intro y hy
        obtain ⟨x₁, hx₁, hx₁y, hsub₁⟩ := htout y hy
        obtain ⟨z, hz, hzx, hset⟩ := tag_withFracsT hx₁
        rw [← hx₁y, ← hzx]
        refine hsub₁.trans ?_
        rw [hset regs₁, cellSet_of_isPrefix (hok z.1 (List.mem_map_of_mem hz)).valid hp₁]
        exact htag z hz

end TagRounds

theorem TagPost.ofRegs {X₀ : AttemptCtx n k} {t : Fin k → Reg} {z o tw : Reg} {U : Set ℝ}
    {regs : List ℝ} {x eta eps : ℝ} {w M S : ℕ} {cv0 : Fin k → Fin C → ℝ}
    {initPairs : List (Fin k × Fin k)} {tagSet : τ → Set ℝ} {res : TagResult n k C τ}
    (h : TagPost V { X₀ with totR := t, zR := z, oneR := o, twoR := tw } U x eta eps w M S cv0
      initPairs tagSet res regs) :
    TagPost V X₀ U x eta eps w M S cv0 initPairs tagSet res regs := by
  cases res with
  | overrun pairs cells => exact ⟨AttemptPost.ofRegs h.1, h.2⟩
  | success cc => exact ⟨AttemptPost.ofRegs h.1, h.2⟩

/-- **One rounding attempt on tagged cells** (`runRoundingAttemptM_spec`, with tags). Besides
`AttemptPost`, every cell returned on an overrun lies in the set of its tag, and the returned
cells, or the color charts on success, have at most `L₀ + J B` intervals, where `L₀` is the number
of intervals of the initial cells. -/
theorem runRoundingAttemptTagM_spec [NeZero k] [NeZero C] {S beta : ℝ}
    (hreg : ValidDivRegime k S beta) {X₀ : AttemptCtx n k} {Uc : Chart n} {w : ℕ}
    {cells : List (AttemptCell n k C × τ)} {initPairs : List (Fin k × Fin k)} {regs : List ℝ}
    {tagSet : τ → Set ℝ}
    (hU : ChartValid regs V X₀.readers Uc)
    (htot : ∀ i ∈ X₀.posB, 0 < (V (X₀.buyer i)).val (chartSet regs Uc))
    (hrd : ∀ i ∈ X₀.posB, X₀.buyer i ∈ X₀.readers) (hrdc : X₀.readers.card ≤ k)
    (hCsub : X₀.C_set ⊆ X₀.posB) (hxi : RegIs regs X₀.xiR (xi k beta))
    (hcells : CellsOK V X₀ (chartSet regs Uc) regs (cells.map Prod.fst))
    (htag : ∀ y ∈ cells, cellSet regs y.1 ⊆ tagSet y.2)
    (hinit : PairsIn X₀.C_set initPairs) (hinitw : initPairs.length ≤ w)
    (hsep : ∀ p ∈ initPairs,
      xi k beta < l1L V X₀ (chartSet regs Uc) regs (cells.map Prod.fst) p.1 p.2)
    (hw : w ≤ k) (hC : C ≤ 4 * k) :
    ProgSpec (runRoundingAttemptTagM X₀ Uc w cells initPairs) V regs
      (16 * k ^ 2 * (k - X₀.C_set.card + w + 1) * rounds_J k)
      (attemptOpsBound k C Uc.length cells.length (segCount (cells.map Prod.fst))
        (blockB X₀ w C) (rounds_J k))
      (TagPost V X₀ (chartSet regs Uc) (xi k beta) (eta k beta) (eps k beta) w
        (cells.length + rounds_J k * blockB X₀ w C)
        (segCount (cells.map Prod.fst) + rounds_J k * blockB X₀ w C)
        (cvL V X₀ (chartSet regs Uc) regs (cells.map Prod.fst)) initPairs tagSet) := by
  set U := chartSet regs Uc with hUdef
  set J := rounds_J k with hJdef
  set cs := cells.map Prod.fst with hcsdef
  have hk : 1 ≤ k := hreg.one_le
  have hlencs : cs.length = cells.length := List.length_map _
  unfold runRoundingAttemptTagM attemptOpsBound
  refine ProgSpec.bind_sub (emitConst_regIs 0) (Nat.zero_le _) (by omega)
    fun zR regs₁ hp₁ hz => ?_
  refine ProgSpec.bind_sub (emitConst_regIs 1) (Nat.zero_le _) (by omega)
    fun oneR regs₂ hp₂ hone => ?_
  refine ProgSpec.bind_sub (emitConst_regIs 2) (Nat.zero_le _) (by omega)
    fun twoR regs₃ hp₃ htwo => ?_
  have hp03 : regs <+: regs₃ := hp₁.trans (hp₂.trans hp₃)
  refine ProgSpec.bind_sub (ofFnM_spec (c := Uc.length + 1)
      (fun i r regs₄ => i ∈ X₀.posB → RegIs regs₄ r ((V (X₀.buyer i)).val U))
      (fun _ _ _ _ hp h hi => (h hi).mono hp) fun i regsCur hpc => ?_) (Nat.zero_le _)
    (by omega) fun totR regs₄ hp₄ htotR => ?_
  · refine ProgSpec.ite' (fun hi => ?_) (fun hi => ProgSpec.pure_le fun h => absurd h hi)
    refine (totalChartValM_spec (hU.of_isPrefix (hp03.trans hpc)) (hrd i hi)).weaken
      fun r regs' _ hr _ => ⟨hr.1, ?_⟩
    rw [hr.2, hU.chartSet_of_isPrefix (hp03.trans hpc)]
  have hp04 : regs <+: regs₄ := hp03.trans hp₄
  set X : AttemptCtx n k := { X₀ with totR := totR, zR := zR, oneR := oneR, twoR := twoR }
    with hXdef
  have hX : CtxOK V X U regs₄ :=
    ⟨by simpa using (hz.mono (hp₂.trans hp₃)).mono hp₄, by simpa using (hone.mono hp₃).mono hp₄,
      by simpa using htwo.mono hp₄, htotR, htot, hrd, hrdc, hCsub⟩
  have hcs₄ : CellsOK V X U regs₄ cs := (hcells.mono hp04).withRegs
  have hinv : RoundInv V X U (xi k beta) w cs.length (segCount cs)
      (cvL V X₀ U regs cs) initPairs 0 regs₄ cs initPairs := by
    refine ⟨hX, hxi.mono hp04, hcs₄, hinit, hinitw, ⟨[], by simp⟩, fun p hp => ?_,
      fun i _ d => ?_, fun i _ d => ?_, fun c hc _ => ?_, fun h => absurd h (by omega),
      by simp, by simp⟩
    · exact (l1L_of_isPrefix hcells.ok hp04 p.1 p.2).symm ▸ hsep p hp
    · rw [show cvL V X U regs₄ cs i d = cvL V X₀ U regs cs i d from
        cvL_of_isPrefix hcells.ok hp04 i d]
      simp
    · exact cvL_of_isPrefix hcells.ok hp04 i d
    · have hsub : cellSet regs₄ c ⊆ U := by
        rw [← hcs₄.cover]
        exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ cs) => cellSet regs₄ y) c hc
      calc cellWt V X U regs₄ c ≤ ∑ _i : Fin k, (1 : ℝ) :=
            sum_le_sum fun i _ => nval_le_one hsub i
        _ = (k : ℝ) * (3 / 4) ^ 0 := by simp
  have htag₄ : ∀ y ∈ cells, cellSet regs₄ y.1 ⊆ tagSet y.2 := fun y hy => by
    rw [cellSet_of_isPrefix (hcells.ok y.1 (List.mem_map_of_mem hy)).valid hp04]
    exact htag y hy
  have hdecay : ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J ≤ eps k beta / 2 :=
    hreg.bisection_decay_le_half_eps (two_blockB_le hk hw hC)
  have heps : eps k beta ≤ eta k beta :=
    mul_le_of_le_one_left hreg.eta_pos.le (pow_le_one₀ (lam_pos k).le (lam_le_one k))
  refine (roundsTagM_spec (X := X) (m₀ := cs.length) (L₀ := segCount cs)
    (cv0 := cvL V X₀ U regs cs) (initPairs := initPairs) (tagSet := tagSet) hreg.xi_pos.le
    hreg.rounds_J_mul_xi_le hdecay heps (one_le_rounds_J k) J 0 cells initPairs regs₄
    (by omega) hinv htag₄).mono ?_ ?_ fun _ _ _ h => ?_
  · rw [Nat.mul_comm J]
    exact Nat.mul_le_mul_right _ (two_k_blockB_le hC)
  · have e1 : blockB X w C = blockB X₀ w C := rfl
    rw [e1, ← hJdef, hlencs]
    omega
  · have e1 : blockB X w C = blockB X₀ w C := rfl
    rw [e1, hlencs] at h
    exact h.ofRegs

end LeanAlmostCubic.Section2

namespace LeanAlmostCubic.Section2

open Finset Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ## Specifications whose query cost depends on the outcome -/

/-- `ProgSpec` in which the query cost may depend on the outcome. Started from `regs`, the
fragment `m` uses at most `cost a` queries along every path that ends in the outcome `a`, and at
most `opCost` operations, provided `cost a ≤ Q`. Formally, the continuation is handed the unused
part `Q - cost a` of the budget `Q`. -/
def ProgSpecR {α : Type} (m : ProgM n α) (V : Fin n → CakeValuation) (regs : List ℝ) (Q : ℕ)
    (cost : α → ℕ) (opCost : ℕ) (Post : α → List ℝ → Prop) : Prop :=
  ∀ (k : α → ℕ → RWProg n) (qRem opRem : ℕ),
    (∀ (a : α) (regs' : List ℝ), regs.IsPrefix regs' → Post a regs' →
      MustSucceedWithin (k a regs'.length) V regs' (Q - cost a + qRem) opRem) →
    MustSucceedWithin (m.build regs.length k) V regs (Q + qRem) (opCost + opRem)

section SpecR

variable {α β : Type} {regs : List ℝ}

/-- An outcome-dependent spec is a spec with the uniform budget `Q`. -/
theorem ProgSpecR.toSpec {m : ProgM n α} {Q op : ℕ} {cost : α → ℕ} {Post : α → List ℝ → Prop}
    (h : ProgSpecR m V regs Q cost op Post) : ProgSpec m V regs Q op Post := by
  intro k qRem opRem hk
  exact h k qRem opRem fun a regs' hp hP => (hk a regs' hp hP).mono (by omega) le_rfl

/-- A spec with uniform budget `q` gives the cost `q` on every outcome. -/
theorem ProgSpecR.ofSpec {m : ProgM n α} {q Q op : ℕ} {cost : α → ℕ}
    {Post : α → List ℝ → Prop} (h : ProgSpec m V regs q op Post) (hqQ : q ≤ Q)
    (hc : ∀ a regs', regs.IsPrefix regs' → Post a regs' → q ≤ cost a) :
    ProgSpecR m V regs Q cost op Post := by
  intro k qRem opRem hk
  refine (h k (Q - q + qRem) opRem fun a regs' hp hP => ?_).mono (by omega) le_rfl
  exact (hk a regs' hp hP).mono (by have := hc a regs' hp hP; omega) le_rfl

theorem ProgSpecR.pure {a : α} {Q op : ℕ} {cost : α → ℕ} {Post : α → List ℝ → Prop}
    (h : Post a regs) : ProgSpecR (Pure.pure a : ProgM n α) V regs Q cost op Post := by
  intro k qRem opRem hk
  exact (hk a regs (List.prefix_refl _) h).mono (by omega) (by omega)

/-- Weakening of budgets, costs and postcondition. -/
theorem ProgSpecR.mono {m : ProgM n α} {Q₁ Q₂ op₁ op₂ : ℕ} {c₁ c₂ : α → ℕ}
    {P₁ P₂ : α → List ℝ → Prop} (h : ProgSpecR m V regs Q₁ c₁ op₁ P₁) (hQ : Q₁ ≤ Q₂)
    (hop : op₁ ≤ op₂)
    (hP : ∀ a regs', regs.IsPrefix regs' → P₁ a regs' → P₂ a regs' ∧ c₁ a ≤ c₂ a) :
    ProgSpecR m V regs Q₂ c₂ op₂ P₂ := by
  intro k qRem opRem hk
  refine (h k (qRem + (Q₂ - Q₁)) (opRem + (op₂ - op₁)) fun a regs' hp h₁ => ?_).mono
    (by omega) (by omega)
  obtain ⟨h₂, hc⟩ := hP a regs' hp h₁
  exact (hk a regs' hp h₂).mono (by omega) (by omega)

/-- A fragment with uniform cost followed by one with outcome-dependent cost. -/
theorem ProgSpecR.bind {m : ProgM n α} {f : α → ProgM n β} {q₁ op₁ Q₂ op₂ : ℕ}
    {cost : β → ℕ} {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : ProgSpec m V regs q₁ op₁ Post₁)
    (hf : ∀ a regs₁, regs.IsPrefix regs₁ → Post₁ a regs₁ →
      ProgSpecR (f a) V regs₁ Q₂ cost op₂ Post₂) :
    ProgSpecR (m >>= f) V regs (q₁ + Q₂) (fun b => q₁ + cost b) (op₁ + op₂) Post₂ := by
  intro k qRem opRem hk
  refine (hm (fun a s' => (f a).build s' k) (Q₂ + qRem) (op₂ + opRem)
    fun a regs₁ hp₁ h₁ => hf a regs₁ hp₁ h₁ k qRem opRem fun b regs₂ hp₂ h₂ => ?_).mono
    (by omega) (by omega)
  exact (hk b regs₂ (hp₁.trans hp₂) h₂).mono (by dsimp only; omega) le_rfl

end SpecR

/-! ## The data of a division -/

/-- The data of a division that `executeDivisionM` reads: the division `D` (Section 2), the
context `X₀` of the attempts (the buyers of the active group, the positive buyers, the group
`C_set`, the readers of the charts and the register of `ξ`), the bank `Uc`, the `m₀` initial
cells with the registers of their values, the current contents `labelCh` of the labels, the open
graph `openB`, a buyer `cB` of `C_set`, and the registers that `prepareBaseGrantsM` reads. -/
structure ExecInput (n k m₀ : ℕ) where
  D : DivisionInput k m₀
  X₀ : AttemptCtx n k
  Uc : Chart n
  cellCh : Fin m₀ → Chart n
  rawR : Fin m₀ → Fin k → Reg
  valR : Fin m₀ → Fin k → Reg
  labelCh : Fin k → Chart n
  openB : Fin k → Fin k → Bool
  cB : Fin k
  SR : Reg
  betaR : Reg
  planR : Fin k → Fin m₀ → Reg
  cellR : Fin k → Fin m₀ → Reg
  preR : Fin k → Fin k → Reg

/-- The outcome of a division. On a first-attempt success we return the rematching and the
charts of the `k + g` colors of the base grants (the labels and the `g` group banks). On a
restart success we return the data of the second division (`SecondDivInput`, `SecondDivCharts`),
its result `SecondDivOut`, and the number `u` of designated pairs. -/
inductive DivOutcome (n k p q g : ℕ) where
  | firstAttemptSuccess (M₁ : Equiv.Perm (Fin k)) (colorCh : Fin (k + g) → Chart n)
  | restartSuccess (I : SecondDivInput p g) (Ch : SecondDivCharts n p q g) (out : SecondDivOut p)
      (u : ℕ)
  | failed

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- The number `s = k - |C|` of buyers outside `C`. -/
def s : ℕ := k - E.X₀.C_set.card

/-- The number of groups after separating the null buyers. -/
abbrev g : ℕ := numGroupsOf E.D.posB E.D.grp₀

/-- The number of positive buyers. -/
def p : ℕ := E.D.posB.card

/-- The number of null buyers. -/
def q : ℕ := E.D.posBᶜ.card

/-- The positive buyers in increasing order. -/
def pos (j : Fin E.p) : Fin k := E.D.posB.orderEmbOfFin rfl j

/-- The null buyers in increasing order. -/
def nb (t : Fin E.q) : Fin k := E.D.posBᶜ.orderEmbOfFin rfl t

/-- The index of buyer `i`'s group among the `g` groups. -/
def grpIdx (i : Fin k) : Fin E.g :=
  (E.D.groupSet.orderIsoOfFin rfl).symm
    ⟨sepGroup E.D.posB E.D.grp₀ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- The budget `min (8 (s + 1)) k` of the first attempt. -/
def w₀ : ℕ := min (8 * (E.s + 1)) k

/-- The colors of a restart: the `k + g` colors of the base grants, then the `p` copies of `X`
and the `p` copies of `Y`. -/
abbrev C₁ : ℕ := k + E.g + (E.p + E.p)

/-- The color of label `ℓ` on a restart. -/
def labelColor (ℓ : Fin k) : Fin E.C₁ := Fin.castAdd (E.p + E.p) (Fin.castAdd E.g ℓ)

/-- The color of the bank of group `t` on a restart. -/
def bankColor (t : Fin E.g) : Fin E.C₁ := Fin.castAdd (E.p + E.p) (Fin.natAdd k t)

/-- The color of copy `j` of family `F` on a restart. -/
def optColor (F : SecondDiv.Fam) (j : Fin E.p) : Fin E.C₁ :=
  Fin.natAdd (k + E.g) (famSel (Fin.castAdd E.p j) (Fin.natAdd E.p j) F)

/-- The initial cells of the first attempt with the base grants as fractions, each tagged by
itself. The reserve color of the options is dropped, since it is `0` on a first attempt. -/
def cells0 (fR : Fin m₀ → Fin (k + E.g + 1) → Reg) : List (AttemptCell n k (k + E.g) × Fin m₀) :=
  List.ofFn fun a => (⟨E.cellCh a, E.rawR a, E.valR a, fun d => fR a d.castSucc⟩, a)

/-- The fractions of a restart on a cell: the base grants of its initial cell, without the
reserve color, then the rate `x` of `X` and the rate `y` of `Y` for every copy. -/
def restartFrac (b : Fin (k + E.g + 1) → Reg) (x y : Reg) : Fin E.C₁ → Reg :=
  Fin.addCases (motive := fun _ => Reg) (fun d => b d.castSucc)
    (Fin.addCases (motive := fun _ => Reg) (fun _ => x) (fun _ => y))

end ExecInput

/-- The tag of the cell at index `c`. -/
def tagAt {α : Type} {τ : Type} (L : List (α × τ)) (c : Fin (L.map Prod.fst).length) : τ :=
  (L.map Prod.snd)[c.val]'(by simpa using c.2)

/-- The tagged cells with new fractions, possibly on another set of colors. -/
def recellsT {k C' C₁ : ℕ} {τ : Type} (cells : List (AttemptCell n k C' × τ))
    (g : Fin (cells.map Prod.fst).length → Fin C₁ → Reg) : List (AttemptCell n k C₁ × τ) :=
  (List.finRange (cells.map Prod.fst).length).map fun c =>
    (⟨(cells.map Prod.fst)[c].chart, (cells.map Prod.fst)[c].rawR, (cells.map Prod.fst)[c].valR,
      g c⟩, tagAt cells c)

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- The cells of a restart: the current cells, each with the base grants of its initial cell and
the option rates of the cell. -/
def restartCells {C' : ℕ} (L : List (AttemptCell n k C' × Fin m₀))
    (bFR : Fin m₀ → Fin (k + E.g + 1) → Reg) (rX rY : Fin (L.map Prod.fst).length → Reg) :
    List (AttemptCell n k E.C₁ × Fin m₀) :=
  recellsT L fun c => E.restartFrac (bFR (tagAt L c)) (rX c) (rY c)

/-- The charts of the second division: positive label `j` is the base label `M₁ (pos j)` of
positive buyer `pos j`, null label `t` is the label of null buyer `nb t`, and every group has
its bank. Each bundle is the current content of its label followed by the rounded base grant. -/
def secondCharts (M₁ : Equiv.Perm (Fin k)) (cc : Fin E.C₁ → Chart n) :
    SecondDivCharts n E.p E.q E.g where
  baseCh j := E.labelCh (M₁ (E.pos j)) ++ cc (E.labelColor (M₁ (E.pos j)))
  nullCh t := E.labelCh (M₁ (E.nb t)) ++ cc (E.labelColor (M₁ (E.nb t)))
  bankCh t := cc (E.bankColor t)
  copyCh F j := cc (E.optColor F j)
  parentCh := Sum.elim (fun j => E.labelCh (M₁ (E.pos j))) (fun t => E.labelCh (M₁ (E.nb t)))
  U_chart := E.Uc

/-- **Reading the outcome of a successful restart.** For every positive buyer we read her value
of the bank and of every color chart, and record in normalized units the values of the copies
of `X` and `Y` and of the base labels with their current contents. -/
noncomputable def readSecondDivM (M₁ : Equiv.Perm (Fin k)) (cc : Fin E.C₁ → Chart n) :
    ProgM n (SecondDivInput E.p E.g) := do
  let totR ← ofFnM E.p fun j => totalChartValM E.Uc (E.X₀.buyer (E.pos j))
  let colR ← ofFnM E.p fun j => ofFnM E.C₁ fun d => do
    let v ← totalChartValM (cc d) (E.X₀.buyer (E.pos j))
    emitDiv v (totR j)
  let baseR ← ofFnM E.p fun i => ofFnM E.p fun j =>
    emitAdd (E.preR (E.pos i) (M₁ (E.pos j))) (colR i (E.labelColor (M₁ (E.pos j))))
  pure ⟨fun i j => colR i (E.optColor .X j), fun i j => colR i (E.optColor .Y j), baseR, E.betaR,
    fun j => E.grpIdx (E.pos j), fun i j => E.openB (E.pos i) (M₁ (E.pos j)), E.grpIdx E.cB⟩

/-- The end of a successful restart: read the outcome and settle the second division
(Section 2.2). -/
noncomputable def finishRestartM (hp : 1 ≤ E.p) (M₁ : Equiv.Perm (Fin k))
    (cc : Fin E.C₁ → Chart n) (u : ℕ) : ProgM n (DivOutcome n k E.p E.q E.g) := do
  let I ← E.readSecondDivM M₁ cc
  let out ← settleSecondDivisionM k E.p hp I
  pure (.restartSuccess I (E.secondCharts M₁ cc) out u)

variable [NeZero k]

instance neZero_C₀ : NeZero (k + E.g) := ⟨by have := NeZero.ne k; omega⟩

instance neZero_C₁ : NeZero E.C₁ := ⟨by have := NeZero.ne k; unfold C₁; omega⟩

/-- **One restart** (lines 160–203). With the designated pairs `P` and the current cells `L`,
we compute the statistic `Q` on the cells, the option rates around the median score, the option
reserve `2 p λ` and the base grants, and we run an attempt with budget `2 u` on the cells with
the base grants of their initial cells and the option rates. On an overrun we continue with
`next`. On success we settle the second division. -/
noncomputable def restartStepM {C' : ℕ} (P : List (Fin k × Fin k))
    (L : List (AttemptCell n k C' × Fin m₀))
    (next : List (Fin k × Fin k) → List (AttemptCell n k E.C₁ × Fin m₀) →
      ProgM n (DivOutcome n k E.p E.q E.g)) : ProgM n (DivOutcome n k E.p E.q E.g) :=
  if hp : 1 ≤ E.p then do
    let zR ← emitConst 0
    let QR ← computeStepQM (fun ℓ : Fin P.length => P.get ℓ) (cellsValR (L.map Prod.fst)) zR
    let rates ← buildOptionRatesM k E.p (L.map Prod.fst).length hp
      (fun j c => cellsValR (L.map Prod.fst) (E.pos j) c) QR
    let optR ← optionReserveM k E.p
    let base ← prepareBaseGrantsM k m₀ E.openB E.D.M₀ E.D.grp₀ E.D.posB E.SR E.betaR optR
      E.planR E.cellR E.preR
    let res ← runRoundingAttemptTagM E.X₀ E.Uc (2 * P.length)
      (E.restartCells L base.2.2 rates.2.1 rates.2.2) P
    match res with
    | .overrun P' L' => next P' L'
    | .success cc => E.finishRestartM hp base.1 cc P.length
  else pure .failed

/-- **The restarts**, with `fuel` restarts left. -/
noncomputable def restartLoopM : ℕ → {C' : ℕ} → List (Fin k × Fin k) →
    List (AttemptCell n k C' × Fin m₀) → ProgM n (DivOutcome n k E.p E.q E.g)
  | 0, _, _, _ => pure .failed
  | fuel + 1, _, P, L => E.restartStepM P L fun P' L' => restartLoopM fuel P' L'

/-- **The division of Section 2** (lines 106–271). We compute the base grants without options
and run the first attempt with budget `min (8 (s + 1)) k` on the initial cells. On success we
return the rematching and the color charts. On an overrun we restart, at most `k` times, with the
pairs found so far as designated pairs and the budget twice their number. -/
noncomputable def executeDivisionM : ProgM n (DivOutcome n k E.p E.q E.g) := do
  let zR ← emitConst 0
  let base ← prepareBaseGrantsM k m₀ E.openB E.D.M₀ E.D.grp₀ E.D.posB E.SR E.betaR zR E.planR
    E.cellR E.preR
  let res ← runRoundingAttemptTagM E.X₀ E.Uc E.w₀ (E.cells0 base.2.2) []
  match res with
  | .success cc => pure (.firstAttemptSuccess base.1 cc)
  | .overrun P L => E.restartLoopM k P L

end ExecInput

/-! ## Cells with new fractions -/

section Recells

variable {k : ℕ} {τ : Type} {X : AttemptCtx n k} {U : Set ℝ} {regs : List ℝ}

theorem list_sum_eq_fin_sum {α : Type} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ c : Fin L.length, f L[c] := by
  rw [Fin.sum_univ_def]
  conv_lhs => rw [← List.map_getElem_finRange L, List.map_map]
  rfl

theorem finRange_map_tagAt {α β : Type} (L : List (α × τ)) (φ : α → τ → β) :
    (List.finRange (L.map Prod.fst).length).map (fun c => φ (L.map Prod.fst)[c] (tagAt L c)) =
      L.map fun y => φ y.1 y.2 := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [tagAt]

theorem map_fst_recellsT {C' C₁ : ℕ} (L : List (AttemptCell n k C' × τ))
    (g : Fin (L.map Prod.fst).length → Fin C₁ → Reg) :
    (recellsT L g).map Prod.fst = (List.finRange (L.map Prod.fst).length).map fun c =>
      (⟨(L.map Prod.fst)[c].chart, (L.map Prod.fst)[c].rawR, (L.map Prod.fst)[c].valR, g c⟩ :
        AttemptCell n k C₁) := by
  unfold recellsT; rw [List.map_map]; rfl

theorem length_recellsT {C' C₁ : ℕ} (L : List (AttemptCell n k C' × τ))
    (g : Fin (L.map Prod.fst).length → Fin C₁ → Reg) : (recellsT L g).length = L.length := by
  simp [recellsT]

theorem segCount_recellsT {C' C₁ : ℕ} (L : List (AttemptCell n k C' × τ))
    (g : Fin (L.map Prod.fst).length → Fin C₁ → Reg) :
    segCount ((recellsT L g).map Prod.fst) = segCount (L.map Prod.fst) := by
  rw [map_fst_recellsT]
  unfold segCount
  rw [List.map_map]
  conv_rhs => rw [← List.map_getElem_finRange (L.map Prod.fst), List.map_map]
  rfl

theorem tag_recellsT {C' C₁ : ℕ} {L : List (AttemptCell n k C' × τ)}
    {g : Fin (L.map Prod.fst).length → Fin C₁ → Reg} {y : AttemptCell n k C₁ × τ}
    (hy : y ∈ recellsT L g) :
    ∃ x ∈ L, x.2 = y.2 ∧ ∀ regs : List ℝ, cellSet regs y.1 = cellSet regs x.1 := by
  unfold recellsT at hy
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
  refine ⟨L[c.val]'(by simpa using c.2), List.getElem_mem _, by simp [tagAt], fun regs => ?_⟩
  simp [cellSet]

theorem biUnion_recellsT {C' C₁ : ℕ} (L : List (AttemptCell n k C' × τ))
    (g : Fin (L.map Prod.fst).length → Fin C₁ → Reg) (regs : List ℝ) :
    (⋃ c ∈ (recellsT L g).map Prod.fst, cellSet regs c) = ⋃ c ∈ L.map Prod.fst, cellSet regs c := by
  rw [map_fst_recellsT]
  ext y
  simp only [Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and, exists_prop]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hy⟩
    exact ⟨(L.map Prod.fst)[c], ⟨L[c.val]'(by simpa using c.2), List.getElem_mem _, by simp⟩, hy⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, hy⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨_, ⟨⟨j, by simpa using hj⟩, rfl⟩, by simpa [cellSet] using hy⟩

/-- Cells with new valid fractions are valid cells. -/
theorem recellsT_ok {C' C₁ : ℕ} {L : List (AttemptCell n k C' × τ)}
    {g : Fin (L.map Prod.fst).length → Fin C₁ → Reg}
    (hcs : CellsOK V X U regs (L.map Prod.fst)) (hg : ∀ c d, g c d < regs.length)
    (hg0 : ∀ c d, 0 ≤ evalReg regs (g c d)) (hg1 : ∀ c, ∑ d, evalReg regs (g c d) = 1) :
    CellsOK V X U regs ((recellsT L g).map Prod.fst) := by
  refine ⟨fun c' hc' => ?_, ?_, ?_⟩
  · rw [map_fst_recellsT] at hc'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hc'
    have h := hcs.ok (L.map Prod.fst)[c] (List.getElem_mem _)
    exact ⟨h.valid, h.raw, h.val, hg c, hg0 c, hg1 c⟩
  · have h := hcs.disj
    rw [← List.map_getElem_finRange (L.map Prod.fst), List.pairwise_map] at h
    rw [map_fst_recellsT, List.pairwise_map]
    exact h
  · rw [biUnion_recellsT, hcs.cover]

theorem l1L_recellsT {C' C₁ : ℕ} (L : List (AttemptCell n k C' × τ))
    (g : Fin (L.map Prod.fst).length → Fin C₁ → Reg) (a b : Fin k) :
    l1L V X U regs ((recellsT L g).map Prod.fst) a b = l1L V X U regs (L.map Prod.fst) a b := by
  rw [map_fst_recellsT]
  unfold l1L
  rw [List.map_map]
  conv_rhs => rw [← List.map_getElem_finRange (L.map Prod.fst), List.map_map]
  rfl

theorem cvL_recellsT {C' C₁ : ℕ} (L : List (AttemptCell n k C' × τ))
    (g : Fin (L.map Prod.fst).length → Fin C₁ → Reg) (i : Fin k) (d : Fin C₁) :
    cvL V X U regs ((recellsT L g).map Prod.fst) i d =
      ∑ c, nval V X U i (cellSet regs (L.map Prod.fst)[c]) * evalReg regs (g c d) := by
  rw [map_fst_recellsT]
  unfold cvL
  rw [List.map_map, Fin.sum_univ_def]
  rfl

/-- The normalized values of a positive buyer on the cells of a partition of `U` sum to one. -/
theorem sum_cellsVal_eq_one {C : ℕ} {cells : List (AttemptCell n k C)}
    (hcs : CellsOK V X U regs cells) {i : Fin k} (hi : i ∈ X.posB)
    (hU : 0 < (V (X.buyer i)).val U) : ∑ c, cellsVal V X U regs cells i c = 1 := by
  have h := nval_biUnion_list (V := V) (X := X) (U := U) (S := fun c => cellSet regs c)
    (L := cells) (fun c hc => (hcs.ok c hc).valid.measurableSet) hcs.disj i
  rw [hcs.cover, nval_of_mem hi, div_self hU.ne'] at h
  rw [h, list_sum_eq_fin_sum]
  rfl

/-- Regrouping a sum over tagged items by tags. -/
theorem sum_regroup {β σ : Type} [Fintype σ] [DecidableEq σ] (L : List (β × σ)) (f : σ → ℝ)
    (h : β → ℝ) :
    (L.map fun y => h y.1 * f y.2).sum =
      ∑ a, f a * ((L.filter fun y => y.2 = a).map fun y => h y.1).sum := by
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have : ∀ a, f a * ((if decide (y.2 = a) = true then y :: L.filter (fun y => y.2 = a)
          else L.filter (fun y => y.2 = a)).map fun y => h y.1).sum =
        (if y.2 = a then f a * h y.1 else 0) +
          f a * ((L.filter fun y => y.2 = a).map fun y => h y.1).sum := by
      intro a
      by_cases hy : y.2 = a
      · simp [hy]; ring
      · simp [hy]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- The cells with tag `a` partition the set `T a` of their tag, when the cells partition `U`
and the sets `T a` are disjoint and lie in `U`. -/
theorem sum_filter_tag {C : ℕ} {σ : Type} [DecidableEq σ] {L : List (AttemptCell n k C × σ)}
    {T : σ → Set ℝ} (hcs : CellsOK V X U regs (L.map Prod.fst))
    (htag : ∀ y ∈ L, cellSet regs y.1 ⊆ T y.2)
    (hTdisj : ∀ a b, a ≠ b → Disjoint (T a) (T b)) (hTsub : ∀ a, T a ⊆ U) (i : Fin k) (a : σ) :
    ((L.filter fun y => y.2 = a).map fun y => nval V X U i (cellSet regs y.1)).sum =
      nval V X U i (T a) := by
  have hset : T a = ⋃ y ∈ L.filter (fun y => y.2 = a), cellSet regs y.1 := by
    ext x
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, exists_prop]
    constructor
    · intro hx
      have hxU : x ∈ ⋃ c ∈ L.map Prod.fst, cellSet regs c := by rw [hcs.cover]; exact hTsub a hx
      simp only [Set.mem_iUnion, List.mem_map, exists_prop] at hxU
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hxU
      refine ⟨y, ⟨hy, ?_⟩, hxy⟩
      by_contra hne
      exact Set.disjoint_left.mp (hTdisj y.2 a hne) (htag y hy hxy) hx
    · rintro ⟨y, ⟨hy, rfl⟩, hxy⟩
      exact htag y hy hxy
  have hdL : L.Pairwise fun x y => Disjoint (cellSet regs x.1) (cellSet regs y.1) := by
    have := hcs.disj
    rwa [List.pairwise_map] at this
  rw [hset, nval_biUnion_list (fun y hy => (hcs.ok y.1 (List.mem_map_of_mem
    (List.mem_of_mem_filter hy))).valid.measurableSet) (hdL.filter _)]

end Recells

/-! ## Settling the second division, with what the registers hold -/

/-- **`settleSecondDivisionM` from register facts alone.** It uses no query and at most
`C_sec2 (k + 1)⁵` operations, and the registers then hold what the four steps compute
(`SecondDivOutcome`). This needs only that the read registers exist, that `β > 0`, that every
positive buyer may keep her own label, and that `C` is nonempty. With `SecondDivFacts`,
`post_of_outcome` turns the outcome into `SecondDivPost`. -/
theorem settleSecondDivisionM_spec_outcome {p r k : ℕ} {beta : ℝ} (hp : 1 ≤ p) (hpk : p ≤ k)
    (I : SecondDivInput p r) {regs : List ℝ}
    (hX : ∀ i j, I.rawXR i j < regs.length) (hY : ∀ i j, I.rawYR i j < regs.length)
    (hB : ∀ i j, I.baseR i j < regs.length) (hbeta : RegHolds regs I.betaR beta)
    (hbeta0 : 0 < beta) (hopen : ∀ i, I.openB i i = true) (hC : I.cList ≠ []) :
    ProgSpec (settleSecondDivisionM (n := n) k p hp I) V regs 0 (C_sec2 * (k + 1) ^ 5)
      fun out regs' => SecondDivOutcome I regs hp k beta out regs' := by
  refine ProgSpec.mono le_rfl (settleOps_le hpk) (fun _ _ _ h => h)
    (?_ : ProgSpec _ V regs 0 (settleOps p) _)
  unfold settleSecondDivisionM settleOps
  -- Step A
  refine progSpec_bind0 (stepAM_spec hp I.rawXR I.rawYR hX hY) (by omega)
    fun A regs₁ hp₁ ⟨hpxlt, hpylt, hpremlt, hpX, hpY, hprem⟩ => ?_
  -- Step B
  refine progSpec_bind0 (stepBM_spec k hp (d₀ := fun i => evalReg regs₁ (A.premR i))
      (hbeta.mono hp₁) fun i => ⟨hpremlt i, rfl⟩) (by omega)
    fun Bo regs₂ hp₂ ⟨hbij, hmono, hlo, hhi, hgap, hgaplo, hgaphi, hgR, hcR⟩ => ?_
  have hp₁₂ := hp₁.trans hp₂
  -- Step C
  refine progSpec_bind0 (stepCM_spec I ⟨A.MX, A.MY, permOf Bo.perm, Bo.lo, Bo.hi⟩
      (px := fun j => evalReg regs₁ (A.priceXR j)) (py := fun j => evalReg regs₁ (A.priceYR j))
      (base := fun i j => evalReg regs (I.baseR i j))
      (rawX := fun i j => evalReg regs (I.rawXR i j))
      (rawY := fun i j => evalReg regs (I.rawYR i j))
      (fun j => RegHolds.mono hp₂ ⟨hpxlt j, rfl⟩) (fun j => RegHolds.mono hp₂ ⟨hpylt j, rfl⟩) hcR
      (fun i j => RegHolds.mono hp₁₂ ⟨hB i j, rfl⟩)
      (fun i j => RegHolds.mono hp₁₂ ⟨hX i j, rfl⟩)
      (fun i j => RegHolds.mono hp₁₂ ⟨hY i j, rfl⟩)
      fun i => (I.G_eq_true).mpr ⟨hopen i, rfl⟩) (by omega)
    fun Co regs₃ hp₃ ⟨hGσ, hcredlt, hcomblt, hcred, hcomb⟩ => ?_
  -- Step D
  refine progSpec_bind0 (stepDM_spec k I (comb := fun j => evalReg regs₃ (Co.combR j))
      ((hbeta.mono hp₁₂).mono hp₃) hbeta0 (fun j => ⟨hcomblt j, rfl⟩) hC) (by omega)
    fun Do regs₄ hp₄ ⟨_, v, hvmem, hvle, hchild⟩ => ?_
  refine ProgSpec.pure_le ?_
  have hp₂₄ := hp₃.trans hp₄
  have hpx₄ : ∀ j, evalReg regs₄ (A.priceXR j) = evalReg regs₁ (A.priceXR j) :=
    fun j => evalReg_of_isPrefix (hp₂.trans hp₂₄) (hpxlt j)
  have hpy₄ : ∀ j, evalReg regs₄ (A.priceYR j) = evalReg regs₁ (A.priceYR j) :=
    fun j => evalReg_of_isPrefix (hp₂.trans hp₂₄) (hpylt j)
  have hprem₄ : ∀ i, evalReg regs₄ (A.premR i) = evalReg regs₁ (A.premR i) :=
    fun i => evalReg_of_isPrefix (hp₂.trans hp₂₄) (hpremlt i)
  have hcv : evalReg regs₄ Bo.cR = if (Bo.lo : ℕ) ≤ p - 1 - Bo.hi
      then evalReg regs₁ (A.premR (Bo.perm Bo.hi)) + gap_g k beta / 2
      else evalReg regs₁ (A.premR (Bo.perm Bo.lo)) - gap_g k beta / 2 := by
    rw [evalReg_of_isPrefix hp₂₄ hcR.1, hcR.2]
  have hcred₄ : ∀ j, evalReg regs₄ (Co.credR j) = evalReg regs₃ (Co.credR j) :=
    fun j => evalReg_of_isPrefix hp₄ (hcredlt j)
  have hcomb₄ : ∀ j, evalReg regs₄ (Co.combR j) = evalReg regs₃ (Co.combR j) :=
    fun j => evalReg_of_isPrefix hp₄ (hcomblt j)
  have hperm : ∀ t, permOf Bo.perm t = Bo.perm t := permOf_apply hbij
  have hpX' : (fun j => evalReg regs₄ (A.priceXR j)) = fun j => evalReg regs₁ (A.priceXR j) :=
    funext hpx₄
  have hpY' : (fun j => evalReg regs₄ (A.priceYR j)) = fun j => evalReg regs₁ (A.priceYR j) :=
    funext hpy₄
  exact
    { pricesX := by show SecondDiv.SubtractivePrices _ _ _; rw [hpX']; exact hpX
      pricesY := by show SecondDiv.SubtractivePrices _ _ _; rw [hpY']; exact hpY
      prem_eq := fun i => by
        show evalReg regs₄ (A.premR i) = _
        rw [hprem₄, hprem i]
        simp only [SecondDiv.SubtractivePrices.bestNet, hpx₄, hpy₄]
      mono := fun a b hab => by
        show evalReg regs₄ (A.premR (permOf Bo.perm a)) ≤ evalReg regs₄ (A.premR (permOf Bo.perm b))
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hmono hab
      lo_le := hlo
      le_hi := hhi
      gap_le := fun t s h1 h2 h3 => by
        show evalReg regs₄ (A.premR (permOf Bo.perm s)) -
          evalReg regs₄ (A.premR (permOf Bo.perm t)) ≤ _
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hgap t s h1 h2 h3
      gap_lo := fun t ht => by
        show _ < evalReg regs₄ (A.premR (permOf Bo.perm Bo.lo)) -
          evalReg regs₄ (A.premR (permOf Bo.perm t))
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hgaplo t ht
      gap_hi := fun t ht => by
        show _ < evalReg regs₄ (A.premR (permOf Bo.perm t)) -
          evalReg regs₄ (A.premR (permOf Bo.perm Bo.hi))
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hgaphi t ht
      c_eq := by
        show evalReg regs₄ Bo.cR = if (Bo.lo : ℕ) ≤ p - 1 - Bo.hi
          then evalReg regs₄ (A.premR (permOf Bo.perm Bo.hi)) + gap_g k beta / 2
          else evalReg regs₄ (A.premR (permOf Bo.perm Bo.lo)) - gap_g k beta / 2
        rw [hcv, hperm, hperm, hprem₄, hprem₄]
      G_σ := hGσ
      credits := by
        obtain ⟨sl, hf⟩ := hcred
        exact ⟨sl, hf.congr hcred₄ fun _ _ => rfl⟩
      comb_eq := fun j => by
        show evalReg regs₄ (Co.combR j) = evalReg regs₄ (Co.credR j) - _
        rw [hcomb₄, hcred₄, hcomb j]
        simp only [firstAdjOf, hpx₄, hpy₄, hcv]
      childR_lt := fun j => (hchild j).1
      child_eq := ⟨v, by simpa only [hcomb₄] using hvmem, by simpa only [hcomb₄] using hvle,
        fun j => by rw [(hchild j).2, hcomb₄]⟩ }

/-! ## Reading the outcome of a successful restart -/

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- The operations of `readSecondDivM` when every color chart has at most `S` intervals. -/
def readOps (S : ℕ) : ℕ :=
  E.p * (E.Uc.length + 1) + E.p * (E.C₁ * (S + 1 + 1)) + E.p * (E.p * 1)

/-- **Reading the outcome.** `readSecondDivM` uses no query and `readOps S` operations. The
registers of the copies hold buyer `pos i`'s value of the copy in units of her bank value
`v(U)`, and those of the base labels hold her normalized value of the current content plus her
value of the rounded grant. -/
theorem readSecondDivM_spec {M₁ : Equiv.Perm (Fin k)} {cc : Fin E.C₁ → Chart n} {S : ℕ}
    {regs : List ℝ} (hU : ChartValid regs V E.X₀.readers E.Uc)
    (hcc : ∀ d, ChartValid regs V E.X₀.readers (cc d)) (hlen : ∀ d, (cc d).length ≤ S)
    (hrd : ∀ j, E.X₀.buyer (E.pos j) ∈ E.X₀.readers)
    (htot : ∀ j, 0 < (V (E.X₀.buyer (E.pos j))).val (chartSet regs E.Uc))
    (hpre : MatIs regs E.preR E.D.preVal) :
    ProgSpec (E.readSecondDivM M₁ cc) V regs 0 (E.readOps S) fun I regs' =>
      I.betaR = E.betaR ∧ I.grp = (fun j => E.grpIdx (E.pos j)) ∧
      I.openB = (fun i j => E.openB (E.pos i) (M₁ (E.pos j))) ∧ I.cGrp = E.grpIdx E.cB ∧
      (∀ i j, RegIs regs' (I.rawXR i j)
        ((V (E.X₀.buyer (E.pos i))).val (chartSet regs (cc (E.optColor .X j))) /
          (V (E.X₀.buyer (E.pos i))).val (chartSet regs E.Uc))) ∧
      (∀ i j, RegIs regs' (I.rawYR i j)
        ((V (E.X₀.buyer (E.pos i))).val (chartSet regs (cc (E.optColor .Y j))) /
          (V (E.X₀.buyer (E.pos i))).val (chartSet regs E.Uc))) ∧
      ∀ i j, RegIs regs' (I.baseR i j) (E.D.preVal (E.pos i) (M₁ (E.pos j)) +
        (V (E.X₀.buyer (E.pos i))).val (chartSet regs (cc (E.labelColor (M₁ (E.pos j))))) /
          (V (E.X₀.buyer (E.pos i))).val (chartSet regs E.Uc)) := by
  set U := chartSet regs E.Uc with hUdef
  unfold readSecondDivM readOps
  refine ProgSpec.bind_sub (ofFnM_spec (c := E.Uc.length + 1)
      (fun j r regs' => RegIs regs' r ((V (E.X₀.buyer (E.pos j))).val U))
      (fun _ _ _ _ hp h => h.mono hp) fun j regsCur hpc => ?_) le_rfl (by omega)
    fun totR regs₁ hp₁ htotR => ?_
  · refine (totalChartValM_spec (hU.of_isPrefix hpc) (hrd j)).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hU.chartSet_of_isPrefix hpc]
  refine ProgSpec.bind_sub (ofFnM_spec (c := E.C₁ * (S + 1 + 1))
      (fun j (row : Fin E.C₁ → Reg) regs' => ∀ d, RegIs regs' (row d)
        ((V (E.X₀.buyer (E.pos j))).val (chartSet regs (cc d)) / (V (E.X₀.buyer (E.pos j))).val U))
      (fun _ _ _ _ hp h d => (h d).mono hp) fun j regs₂ hp₂ => ofFnM_spec (c := S + 1 + 1)
        (fun d r regs' => RegIs regs' r
          ((V (E.X₀.buyer (E.pos j))).val (chartSet regs (cc d)) /
            (V (E.X₀.buyer (E.pos j))).val U))
        (fun _ _ _ _ hp h => h.mono hp) fun d regs₃ hp₃ => ?_) le_rfl (by omega)
    fun colR regs₄ hp₄ hcol => ?_
  · have hp03 := hp₁.trans (hp₂.trans hp₃)
    refine ProgSpec.bind_sub (totalChartValM_spec ((hcc d).of_isPrefix hp03) (hrd j)) le_rfl
      (by have := hlen d; omega) fun v regs₅ hp₅ hv => ?_
    have hv' : RegIs regs₅ v ((V (E.X₀.buyer (E.pos j))).val (chartSet regs (cc d))) :=
      ⟨hv.1, by rw [hv.2, (hcc d).chartSet_of_isPrefix hp03]⟩
    exact (emitDiv_regIs hv' (((htotR j).mono (hp₂.trans hp₃)).mono hp₅) (htot j).ne').mono
      le_rfl (by have := hlen d; omega) fun _ _ _ h => h
  have hp04 := hp₁.trans hp₄
  refine ProgSpec.bind_sub (ofFnM_spec (c := E.p * 1)
      (fun i (row : Fin E.p → Reg) regs' => ∀ j, RegIs regs' (row j)
        (E.D.preVal (E.pos i) (M₁ (E.pos j)) +
          (V (E.X₀.buyer (E.pos i))).val (chartSet regs (cc (E.labelColor (M₁ (E.pos j))))) /
            (V (E.X₀.buyer (E.pos i))).val U))
      (fun _ _ _ _ hp h j => (h j).mono hp) fun i regs₅ hp₅ => ofFnM_spec (c := 1)
        (fun j r regs' => RegIs regs' r (E.D.preVal (E.pos i) (M₁ (E.pos j)) +
          (V (E.X₀.buyer (E.pos i))).val (chartSet regs (cc (E.labelColor (M₁ (E.pos j))))) /
            (V (E.X₀.buyer (E.pos i))).val U))
        (fun _ _ _ _ hp h => h.mono hp) fun j regs₆ hp₆ =>
          emitAdd_regIs (((hpre _ _).mono hp04).mono (hp₅.trans hp₆))
            (((hcol i _).mono hp₅).mono hp₆)) le_rfl (by omega)
    fun baseR regs₇ hp₇ hbase => ?_
  exact ProgSpec.pure_le ⟨rfl, rfl, rfl, rfl, fun i j => (hcol i _).mono hp₇,
    fun i j => (hcol i _).mono hp₇, hbase⟩

end ExecInput

end LeanAlmostCubic.Section2

namespace LeanAlmostCubic.Section2

open Finset Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

/-- `ProgSpecR.bind` with a first fragment that asks no query. -/
theorem ProgSpecR.bind0 {α β : Type} {regs : List ℝ} {m : ProgM n α} {f : α → ProgM n β}
    {op₁ Q op : ℕ} {cost : β → ℕ} {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : ProgSpec m V regs 0 op₁ Post₁) (hop : op₁ ≤ op)
    (hf : ∀ a regs₁, regs.IsPrefix regs₁ → Post₁ a regs₁ →
      ProgSpecR (f a) V regs₁ Q cost (op - op₁) Post₂) :
    ProgSpecR (m >>= f) V regs Q cost op Post₂ :=
  (ProgSpecR.bind hm hf).mono (by omega) (by omega) fun _ _ _ h => ⟨h, by omega⟩

/-- The query unit `16 k² J` of an attempt. -/
def unitQ (k : ℕ) : ℕ := 16 * k ^ 2 * rounds_J k

/-- The bound on the number of current cells at a restart. -/
def Mmax (k m₀ : ℕ) : ℕ := m₀ + 20 * k ^ 2 * rounds_J k

/-- The query budget of the restarts after `T` budget units. -/
def Qloop (k T : ℕ) : ℕ := unitQ k * (5 * k - T)

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- The number of intervals of the initial cells. -/
def L₀ : ℕ := ∑ a, (E.cellCh a).length

/-- The bound on the number of intervals of the current cells at a restart. -/
def Lmax : ℕ := E.L₀ + 20 * k ^ 2 * rounds_J k

/-- The facts about the data of a division that `executeDivisionM` needs. -/
structure Facts (V : Fin n → CakeValuation) (regs : List ℝ) : Prop where
  posB_eq : E.X₀.posB = E.D.posB
  C_iff : ∀ i, i ∈ E.X₀.C_set ↔ i ∈ E.D.posB ∧ E.D.grp₀ i = E.D.grp₀ E.cB
  cB_mem : E.cB ∈ E.X₀.C_set
  S_reg : RegIs regs E.SR E.D.S
  beta_reg : RegIs regs E.betaR E.D.beta
  plan_reg : MatIs regs E.planR E.D.planRate
  cell_reg : MatIs regs E.cellR E.D.cellVal
  pre_reg : MatIs regs E.preR E.D.preVal
  open_iff : ∀ i ℓ, E.D.openE i ℓ ↔ E.openB i ℓ = true
  U_valid : ChartValid regs V E.X₀.readers E.Uc
  tot_pos : ∀ i ∈ E.X₀.posB, 0 < (V (E.X₀.buyer i)).val (chartSet regs E.Uc)
  readers : ∀ i ∈ E.X₀.posB, E.X₀.buyer i ∈ E.X₀.readers
  readers_card : E.X₀.readers.card ≤ k
  xi_reg : RegIs regs E.X₀.xiR (xi k E.D.beta)
  cell_valid : ∀ a, ChartValid regs V E.X₀.readers (E.cellCh a)
  cell_disj : ∀ a a', a ≠ a' →
    Disjoint (chartSet regs (E.cellCh a)) (chartSet regs (E.cellCh a'))
  cell_cover : (⋃ a, chartSet regs (E.cellCh a)) = chartSet regs E.Uc
  cell_raw : ∀ a, ∀ i ∈ E.X₀.posB,
    RegIs regs (E.rawR a i) ((V (E.X₀.buyer i)).val (chartSet regs (E.cellCh a)))
  cell_val : ∀ a i,
    RegIs regs (E.valR a i) (nval V E.X₀ (chartSet regs E.Uc) i (chartSet regs (E.cellCh a)))
  cellVal_eq : ∀ i a,
    E.D.cellVal i a = nval V E.X₀ (chartSet regs E.Uc) i (chartSet regs (E.cellCh a))
  m₀_le : m₀ ≤ 4

/-- The invariant at the start of a restart: the designated pairs `P` lie in `C`, are more than
`8 (s + 1)` and disagree by more than `ξ` on the current cells `L`, which partition the bank and
lie in their initial cells. The attempts so far have used `T` budget units `s + 2 w + 1`, with
`T ≤ 5 u`, and the cells and their intervals grew by at most `4 k J` per unit. -/
structure LoopInv (V : Fin n → CakeValuation) (regs₀ : List ℝ) {C' : ℕ} (fuel : ℕ)
    (P : List (Fin k × Fin k)) (L : List (AttemptCell n k C' × Fin m₀)) (T : ℕ)
    (regs : List ℝ) : Prop where
  pre : regs₀ <+: regs
  facts : E.Facts V regs₀
  pairs_in : PairsIn E.X₀.C_set P
  u_gt : 8 * (E.s + 1) < P.length
  fuel_ge : k ≤ P.length + fuel
  cells_ok : CellsOK V E.X₀ (chartSet regs₀ E.Uc) regs (L.map Prod.fst)
  tags : ∀ y ∈ L, cellSet regs y.1 ⊆ chartSet regs₀ (E.cellCh y.2)
  sep : ∀ pr ∈ P,
    xi k E.D.beta < l1L V E.X₀ (chartSet regs₀ E.Uc) regs (L.map Prod.fst) pr.1 pr.2
  T_le : T ≤ 5 * P.length
  len : (L.map Prod.fst).length ≤ m₀ + 4 * k * rounds_J k * T
  seg : segCount (L.map Prod.fst) ≤ E.L₀ + 4 * k * rounds_J k * T

/-- What a successful restart provides, besides the outcome of `settleSecondDivisionM`: the
designated pairs `P`, the rematching `R` of the base grants with reserve `2 p λ`, the color
charts `cc`, the normalized values `valK` of the `m` recorded cells and the statistic `Q`, all
read in the register file `regsI` in which the second division starts. -/
structure RestartFacts (V : Fin n → CakeValuation) (regs₀ : List ℝ) (hp : 1 ≤ E.p) (u : ℕ)
    (P : List (Fin k × Fin k)) (R : Rematch E.D) (cc : Fin E.C₁ → Chart n) (m : ℕ)
    (valK : Fin k → Fin m → ℝ) (Q : Fin m → ℝ) (regsI : List ℝ) (I : SecondDivInput E.p E.g) :
    Prop where
  pre : regs₀ <+: regsI
  P_len : P.length = u
  pairs_in : PairsIn E.X₀.C_set P
  u_gt : 8 * (E.s + 1) < u
  m_le : m ≤ m₀ + 4 * k * rounds_J k * (5 * u)
  Q_le : ∀ c, |Q c| ≤ 1
  val_nonneg : ∀ i c, 0 ≤ valK i c
  val_sum : ∀ i ∈ E.D.posB, ∑ c, valK i c = 1
  q_sep : ∀ pr ∈ P, xi k E.D.beta / (2 * (m : ℝ) * (u : ℝ)) ≤
    |qScore Q (valK pr.1) - qScore Q (valK pr.2)|
  cc_valid : ∀ d, ChartValid regsI V E.X₀.readers (cc d)
  cc_disj : ∀ d d', d ≠ d' → Disjoint (chartSet regsI (cc d)) (chartSet regsI (cc d'))
  cc_cover : (⋃ d, chartSet regsI (cc d)) = chartSet regs₀ E.Uc
  cc_len : ∀ d, (cc d).length ≤ E.Lmax + rounds_J k * (16 * k ^ 2)
  acc_base : ∀ i ∈ E.D.posB, ∀ d : Fin (k + E.g),
    |nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regsI (cc (Fin.castAdd (E.p + E.p) d))) -
      ∑ a, baseFrac E.D R (2 * E.p * lam k) a d.castSucc * E.D.cellVal i a| ≤ eta k E.D.beta
  acc_opt : ∀ i ∈ E.D.posB, ∀ F j,
    |nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regsI (cc (E.optColor F j))) -
      ∑ c, famSel (SecondDiv.rateX (lam k) Q (SecondDiv.medScore hp Q fun j c => valK (E.pos j) c))
        (SecondDiv.rateY (lam k) Q (SecondDiv.medScore hp Q fun j c => valK (E.pos j) c)) F c *
          valK i c| ≤ eta k E.D.beta
  acc_desig : ∀ i ∈ endpoints P, ∀ F j,
    |nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regsI (cc (E.optColor F j))) -
      ∑ c, famSel (SecondDiv.rateX (lam k) Q (SecondDiv.medScore hp Q fun j c => valK (E.pos j) c))
        (SecondDiv.rateY (lam k) Q (SecondDiv.medScore hp Q fun j c => valK (E.pos j) c)) F c *
          valK i c| ≤ eps k E.D.beta
  I_beta : I.betaR = E.betaR
  I_grp : I.grp = fun j => E.grpIdx (E.pos j)
  I_open : I.openB = fun i j => E.openB (E.pos i) (R.M₁ (E.pos j))
  I_cGrp : I.cGrp = E.grpIdx E.cB
  rawX_reg : ∀ i j, RegIs regsI (I.rawXR i j)
    ((V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.optColor .X j))) /
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc))
  rawY_reg : ∀ i j, RegIs regsI (I.rawYR i j)
    ((V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.optColor .Y j))) /
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc))
  base_reg : ∀ i j, RegIs regsI (I.baseR i j) (E.D.preVal (E.pos i) (R.M₁ (E.pos j)) +
    (V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.labelColor (R.M₁ (E.pos j))))) /
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc))

/-- The postcondition of a successful restart with `u` designated pairs. -/
def RestartPost (V : Fin n → CakeValuation) (regs₀ : List ℝ) (I : SecondDivInput E.p E.g)
    (Ch : SecondDivCharts n E.p E.q E.g) (out : SecondDivOut E.p) (u : ℕ) (regs' : List ℝ) :
    Prop :=
  ∃ (hp : 1 ≤ E.p) (P : List (Fin k × Fin k)) (R : Rematch E.D) (cc : Fin E.C₁ → Chart n) (m : ℕ)
    (valK : Fin k → Fin m → ℝ) (Q : Fin m → ℝ) (regsI : List ℝ),
    E.RestartFacts V regs₀ hp u P R cc m valK Q regsI I ∧ Ch = E.secondCharts R.M₁ cc ∧
      regsI <+: regs' ∧ SecondDivOutcome I regsI hp k E.D.beta out regs'

/-- The postcondition of the restarts, which start with `u₀` designated pairs: they end in a
restart success with `u ≥ u₀` designated pairs. -/
def LoopPost (V : Fin n → CakeValuation) (regs₀ : List ℝ) (u₀ : ℕ) :
    DivOutcome n k E.p E.q E.g → List ℝ → Prop
  | .restartSuccess I Ch out u, regs' =>
      u₀ ≤ u ∧ 2 * u ≤ E.X₀.C_set.card ∧ E.RestartPost V regs₀ I Ch out u regs'
  | _, _ => False


/-- The queries of the restarts after `T` budget units, by outcome. -/
def costLoop (T : ℕ) : DivOutcome n k E.p E.q E.g → ℕ
  | .firstAttemptSuccess _ _ => 0
  | .restartSuccess _ _ _ u => unitQ k * (10 * u - T)
  | .failed => unitQ k * (5 * k - T)



/-- The operations of one restart up to its attempt. -/
def Ostep : ℕ :=
  1 + 20 * (Mmax k m₀ + 1) ^ 2 * (k + 1) ^ 3 + 11 * (k * Mmax k m₀ + k ^ 2 + Mmax k m₀ + 1) +
    (1 + (2 * Nat.log 2 D_exp + 1) + 1 + 1) + baseOps k m₀ +
      C_att_a * (E.Uc.length + Mmax k m₀ + E.Lmax + k ^ 3 * rounds_J k + 1) ^ 9

/-- The operations of the end of a successful restart. -/
def Ofin : ℕ := E.readOps (E.Lmax + rounds_J k * (16 * k ^ 2)) + C_sec2 * (k + 1) ^ 5

/-- The operations of the restarts with `fuel` restarts left. -/
def opsLoop (fuel : ℕ) : ℕ := fuel * E.Ostep + E.Ofin

/-! ### The initial color values of a restart -/

theorem restartFrac_optColor (b : Fin (k + E.g + 1) → Reg) (x y : Reg) (F : SecondDiv.Fam)
    (j : Fin E.p) : E.restartFrac b x y (E.optColor F j) = famSel x y F := by
  cases F
  · simp only [restartFrac, optColor, famSel, Fin.addCases_right, Fin.addCases_left]
  · simp only [restartFrac, optColor, famSel, Fin.addCases_right]

theorem restartFrac_castAdd (b : Fin (k + E.g + 1) → Reg) (x y : Reg) (d : Fin (k + E.g)) :
    E.restartFrac b x y (Fin.castAdd (E.p + E.p) d) = b d.castSucc := by
  simp only [restartFrac, Fin.addCases_left]

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs₅ : List ℝ}

/-- The initial value of an option color is the planned value of its rate. -/
theorem cvL_restart_opt {C' : ℕ} {L : List (AttemptCell n k C' × Fin m₀)}
    {bFR : Fin m₀ → Fin (k + E.g + 1) → Reg} {rX rY : Fin (L.map Prod.fst).length → Reg}
    {x y : Fin (L.map Prod.fst).length → ℝ} (hcs : CellsOK V X U regs (L.map Prod.fst))
    (hp5 : regs <+: regs₅) (hx : ∀ c, RegIs regs₅ (rX c) (x c)) (hy : ∀ c, RegIs regs₅ (rY c) (y c))
    (i : Fin k) (F : SecondDiv.Fam) (j : Fin E.p) :
    cvL V X U regs₅ ((E.restartCells L bFR rX rY).map Prod.fst) i (E.optColor F j) =
      ∑ c, famSel x y F c * cellsVal V X U regs (L.map Prod.fst) i c := by
  unfold restartCells
  rw [cvL_recellsT]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hset : cellSet regs₅ (L.map Prod.fst)[c] = cellSet regs (L.map Prod.fst)[c] :=
    cellSet_of_isPrefix (hcs.ok _ (List.getElem_mem _)).valid hp5
  rw [hset, E.restartFrac_optColor, mul_comm]
  cases F
  · rw [famSel, famSel, (hx c).2]; rfl
  · rw [famSel, famSel, (hy c).2]; rfl

/-- The initial value of a base color is the planned value of the base grant, computed on the
initial cells, since every current cell lies in its initial cell. -/
theorem cvL_restart_base {C' : ℕ} {L : List (AttemptCell n k C' × Fin m₀)}
    {bFR : Fin m₀ → Fin (k + E.g + 1) → Reg} {rX rY : Fin (L.map Prod.fst).length → Reg}
    {bf : Fin m₀ → Fin (k + E.g + 1) → ℝ} {T : Fin m₀ → Set ℝ}
    (hcs : CellsOK V X U regs (L.map Prod.fst)) (hp5 : regs <+: regs₅)
    (hbf : MatIs regs₅ bFR bf) (htag : ∀ y ∈ L, cellSet regs y.1 ⊆ T y.2)
    (hTdisj : ∀ a b, a ≠ b → Disjoint (T a) (T b)) (hTsub : ∀ a, T a ⊆ U)
    (i : Fin k) (d : Fin (k + E.g)) :
    cvL V X U regs₅ ((E.restartCells L bFR rX rY).map Prod.fst) i (Fin.castAdd (E.p + E.p) d) =
      ∑ a, bf a d.castSucc * nval V X U i (T a) := by
  unfold restartCells
  rw [cvL_recellsT]
  have h1 : ∀ c : Fin (L.map Prod.fst).length,
      nval V X U i (cellSet regs₅ (L.map Prod.fst)[c]) *
        evalReg regs₅ (E.restartFrac (bFR (tagAt L c)) (rX c) (rY c) (Fin.castAdd (E.p + E.p) d)) =
      nval V X U i (cellSet regs (L.map Prod.fst)[c]) * bf (tagAt L c) d.castSucc := by
    intro c
    have hset : cellSet regs₅ (L.map Prod.fst)[c] = cellSet regs (L.map Prod.fst)[c] :=
      cellSet_of_isPrefix (hcs.ok _ (List.getElem_mem _)).valid hp5
    rw [hset, E.restartFrac_castAdd, (hbf _ _).2]
  rw [Finset.sum_congr rfl fun c _ => h1 c, Fin.sum_univ_def,
    finRange_map_tagAt L (fun c a => nval V X U i (cellSet regs c) * bf a d.castSucc),
    sum_regroup L (fun a => bf a d.castSucc) (fun c => nval V X U i (cellSet regs c))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_filter_tag hcs htag hTdisj hTsub i a, mul_comm]

end ExecInput

/-! ## Basic facts at a restart -/

theorem two_mul_length_le_of_pairsIn {k : ℕ} {C_set : Finset (Fin k)} {P : List (Fin k × Fin k)}
    (h : PairsIn C_set P) : 2 * P.length ≤ C_set.card := by
  have hsub : (endpoints P).toFinset ⊆ C_set := fun x hx => h.2 x (List.mem_toFinset.mp hx)
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.1] at h1
  simp only [endpoints, List.length_append, List.length_map] at h1
  omega

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

theorem pos_mem (j : Fin E.p) : E.pos j ∈ E.D.posB := Finset.orderEmbOfFin_mem _ _ _

theorem exists_pos_eq {i : Fin k} (hi : i ∈ E.D.posB) : ∃ j, E.pos j = i := by
  have : i ∈ Set.range (E.D.posB.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hj⟩

theorem p_le : E.p ≤ k := (Finset.card_le_univ _).trans (by simp)

variable {E} {regs₀ : List ℝ}

theorem Facts.C_sub (ef : E.Facts V regs₀) : E.X₀.C_set ⊆ E.X₀.posB := fun i hi => by
  rw [ef.posB_eq]; exact ((ef.C_iff i).mp hi).1

theorem Facts.cB_pos (ef : E.Facts V regs₀) : E.cB ∈ E.D.posB := ((ef.C_iff _).mp ef.cB_mem).1

theorem Facts.one_le_p (ef : E.Facts V regs₀) : 1 ≤ E.p :=
  Finset.card_pos.mpr ⟨_, ef.cB_pos⟩

theorem Facts.C_card_le (_ef : E.Facts V regs₀) : E.X₀.C_set.card ≤ k :=
  (Finset.card_le_univ _).trans (by simp)

/-- The buyers of `C` form one group, so there are at most `1 + (k - |C|)` groups. -/
theorem Facts.g_add_C_le (ef : E.Facts V regs₀) : E.g + E.X₀.C_set.card ≤ k + 1 := by
  unfold g numGroupsOf
  have hsub : univ.image (sepGroup E.D.posB E.D.grp₀) ⊆ insert (E.D.grp₀ E.cB + 1)
      ((univ \ E.X₀.C_set).image (sepGroup E.D.posB E.D.grp₀)) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    by_cases hi : i ∈ E.X₀.C_set
    · have := (ef.C_iff i).mp hi
      refine mem_insert.mpr (Or.inl ?_)
      simp [sepGroup, this.1, this.2]
    · exact mem_insert_of_mem (mem_image_of_mem _ (by simpa using hi))
  have h1 := card_le_card hsub
  have h2 := card_insert_le (E.D.grp₀ E.cB + 1)
    ((univ \ E.X₀.C_set).image (sepGroup E.D.posB E.D.grp₀))
  have h3 := card_image_le (s := univ \ E.X₀.C_set) (f := sepGroup E.D.posB E.D.grp₀)
  have h4 : (univ \ E.X₀.C_set).card = k - E.X₀.C_set.card := by
    rw [card_univ_sdiff, Fintype.card_fin]
  have h5 := ef.C_card_le
  omega

/-- The basic facts at a restart. -/
theorem LoopInv.basic {C' fuel T : ℕ} {P : List (Fin k × Fin k)}
    {L : List (AttemptCell n k C' × Fin m₀)} {regs : List ℝ}
    (hinv : E.LoopInv V regs₀ fuel P L T regs) :
    2 ≤ k ∧ 1 ≤ E.p ∧ 2 * P.length ≤ E.X₀.C_set.card ∧ E.X₀.C_set.card ≤ k ∧ E.C₁ ≤ 4 * k ∧
      1 ≤ (L.map Prod.fst).length := by
  have ef := hinv.facts
  have h2u := two_mul_length_le_of_pairsIn hinv.pairs_in
  have hu := hinv.u_gt
  have hg := ef.g_add_C_le
  have hpk := E.p_le
  refine ⟨E.D.regime.two_le, ef.one_le_p, h2u, ef.C_card_le, by unfold C₁; omega, ?_⟩
  rcases Nat.eq_zero_or_pos (L.map Prod.fst).length with h0 | h0
  · exfalso
    have hnil : L.map Prod.fst = [] := List.eq_nil_of_length_eq_zero h0
    have hcov := hinv.cells_ok.cover
    rw [hnil] at hcov
    have hpos := ef.tot_pos E.cB (ef.posB_eq ▸ ef.cB_pos)
    simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty] at hcov
    rw [← hcov, (V _).val_empty] at hpos
    exact lt_irrefl _ hpos
  · exact h0

end ExecInput

/-! ## One restart -/

theorem baseFrac_last {k m₀ : ℕ} (D : DivisionInput k m₀) (R : Rematch D) (opt : ℝ)
    (a : Fin m₀) : baseFrac D R opt a (Fin.last _) = opt := by
  unfold baseFrac baseColor
  simp

/-- The arithmetic of the query budgets of one restart. -/
theorem qloop_step {k s u T K : ℕ} (hT : T ≤ 5 * u) (hs : 8 * (s + 1) < u) (hu : 2 * u ≤ k) :
    K * (s + 2 * u + 1) + K * (5 * k - (T + (s + 4 * u + 1))) ≤ K * (5 * k - T) := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

theorem cost_step {s u uf T K : ℕ} (hT : T ≤ 5 * u) (hs : 8 * (s + 1) < u) (huf : u ≤ uf) :
    K * (s + 2 * u + 1) + K * (10 * uf - (T + (s + 4 * u + 1))) ≤ K * (10 * uf - T) := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

theorem restartCells_eq {C' : ℕ} (L : List (AttemptCell n k C' × Fin m₀))
    (bFR : Fin m₀ → Fin (k + E.g + 1) → Reg) (rX rY : Fin (L.map Prod.fst).length → Reg) :
    E.restartCells L bFR rX rY =
      recellsT L (fun c => E.restartFrac (bFR (tagAt L c)) (rX c) (rY c)) := rfl

theorem restartFrac_natAdd_castAdd (b : Fin (k + E.g + 1) → Reg) (x y : Reg) (j : Fin E.p) :
    E.restartFrac b x y (Fin.natAdd (k + E.g) (Fin.castAdd E.p j)) = x := by
  simp only [restartFrac, Fin.addCases_right, Fin.addCases_left]

theorem restartFrac_natAdd_natAdd (b : Fin (k + E.g + 1) → Reg) (x y : Reg) (j : Fin E.p) :
    E.restartFrac b x y (Fin.natAdd (k + E.g) (Fin.natAdd E.p j)) = y := by
  simp only [restartFrac, Fin.addCases_right]

/-- The fractions of a restart are valid: the base grants without the reserve `opt`, and the
options, whose `p` copies of each family use exactly `opt`. -/
theorem restartFrac_valid {regs : List ℝ} {b : Fin (k + E.g + 1) → Reg}
    {bf : Fin (k + E.g + 1) → ℝ} {x y : Reg} {xv yv opt : ℝ}
    (hb : ∀ d, RegIs regs (b d) (bf d)) (hbf0 : ∀ d, 0 ≤ bf d) (hbf1 : ∑ d, bf d = 1)
    (hlast : bf (Fin.last _) = opt) (hx : RegIs regs x xv) (hy : RegIs regs y yv)
    (hx0 : 0 ≤ xv) (hy0 : 0 ≤ yv) (htot : (E.p : ℝ) * xv + E.p * yv = opt) :
    (∀ d, E.restartFrac b x y d < regs.length) ∧
      (∀ d, 0 ≤ evalReg regs (E.restartFrac b x y d)) ∧
      ∑ d, evalReg regs (E.restartFrac b x y d) = 1 := by
  have hall : ∀ d, E.restartFrac b x y d < regs.length ∧
      0 ≤ evalReg regs (E.restartFrac b x y d) := by
    intro d
    refine Fin.addCases (fun d₀ => ?_) (fun e => ?_) d
    · rw [restartFrac_castAdd]
      exact ⟨(hb _).1, by rw [(hb _).2]; exact hbf0 _⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) e
      · rw [restartFrac_natAdd_castAdd]; exact ⟨hx.1, by rw [hx.2]; exact hx0⟩
      · rw [restartFrac_natAdd_natAdd]; exact ⟨hy.1, by rw [hy.2]; exact hy0⟩
  refine ⟨fun d => (hall d).1, fun d => (hall d).2, ?_⟩
  rw [Fin.sum_univ_add, Fin.sum_univ_add (a := E.p) (b := E.p)]
  simp only [restartFrac_castAdd, restartFrac_natAdd_castAdd, restartFrac_natAdd_natAdd,
    hx.2, hy.2, fun d => (hb d).2]
  rw [Fin.sum_univ_castSucc, hlast] at hbf1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

variable {E} {regs₀ : List ℝ}

/-- **One restart.** Under the invariant of the restarts, if every later restart meets its
specification, then this restart asks at most `16 k² (s + 2u + 1) J` queries more than the later
ones, and ends in a restart success with at least `u` designated pairs. -/
theorem restartStepM_spec [NeZero k] {C' fuel T : ℕ} {P : List (Fin k × Fin k)}
    {L : List (AttemptCell n k C' × Fin m₀)} {regs : List ℝ}
    (hinv : E.LoopInv V regs₀ (fuel + 1) P L T regs)
    {next : List (Fin k × Fin k) → List (AttemptCell n k E.C₁ × Fin m₀) →
      ProgM n (DivOutcome n k E.p E.q E.g)}
    (hnext : ∀ P' L' regs', E.LoopInv V regs₀ fuel P' L' (T + (E.s + 4 * P.length + 1)) regs' →
      P'.length = 2 * P.length + 1 → ProgSpecR (next P' L') V regs' (Qloop k (T + (E.s + 4 * P.length + 1)))
        (E.costLoop (T + (E.s + 4 * P.length + 1))) (E.opsLoop fuel)
        (E.LoopPost V regs₀ (2 * P.length + 1))) :
    ProgSpecR (E.restartStepM P L next) V regs (Qloop k T) (E.costLoop T)
      (E.opsLoop (fuel + 1)) (E.LoopPost V regs₀ P.length) := by
  have ef := hinv.facts
  have hpre := hinv.pre
  obtain ⟨hk2, hp, h2u, hCk, hC₁, hm1⟩ := hinv.basic
  have hT := hinv.T_le
  have hu8 := hinv.u_gt
  have hfuel := hinv.fuel_ge
  have hlen0 := hinv.len
  have hseg0 := hinv.seg
  have hcs := hinv.cells_ok
  have hU₀ := ef.U_valid
  have hpk := E.p_le
  have hJ1 : 1 ≤ rounds_J k := one_le_rounds_J k
  have hk1 : 1 ≤ k := by omega
  obtain ⟨val, hvaldef⟩ : ∃ val, val = cellsVal V E.X₀ (chartSet regs₀ E.Uc) regs (L.map Prod.fst) :=
    ⟨_, rfl⟩
  have hval : MatIs regs (cellsValR (L.map Prod.fst)) val := fun i c => by
    rw [hvaldef]; exact (hcs.ok _ (List.getElem_mem _)).val i
  -- bounds on the current cells
  have hT5 : 4 * k * rounds_J k * T ≤ 20 * k ^ 2 * rounds_J k := by
    have h1 : 4 * k * rounds_J k * T ≤ 4 * k * rounds_J k * (5 * k) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 4 * k * rounds_J k * (5 * k) = 20 * k ^ 2 * rounds_J k := by ring
    omega
  have hmM : (L.map Prod.fst).length ≤ Mmax k m₀ := by unfold Mmax; omega
  have hsegL : segCount (L.map Prod.fst) ≤ E.Lmax := by unfold Lmax; omega
  have huk : P.length ≤ k := by omega
  unfold restartStepM
  rw [dite_eq_left hp]
  -- the operation budget
  obtain ⟨A, hA⟩ : ∃ A, 20 * (Mmax k m₀ + 1) ^ 2 * (k + 1) ^ 3 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, 11 * (k * Mmax k m₀ + k ^ 2 + Mmax k m₀ + 1) = B := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr, 1 + (2 * Nat.log 2 D_exp + 1) + 1 + 1 = Cr := ⟨_, rfl⟩
  obtain ⟨Db, hDb⟩ : ∃ Db, baseOps k m₀ = Db := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G,
      C_att_a * (E.Uc.length + Mmax k m₀ + E.Lmax + k ^ 3 * rounds_J k + 1) ^ 9 = G := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, E.opsLoop fuel = O := ⟨_, rfl⟩
  have hops : E.opsLoop (fuel + 1) = 1 + A + B + Cr + Db + G + O := by
    rw [← hO]; unfold opsLoop Ostep; rw [hA, hB, hCr, hDb, hG]; ring
  rw [hops]
  -- the constant `0`
  refine ProgSpecR.bind0 (emitConst_regIs 0) (by omega) fun zR regs₁ hp₁ hz => ?_
  have hz₁ : RegIs regs₁ zR 0 := by simpa using hz
  -- the statistic `Q`
  have hsepQ : ∀ ℓ : Fin P.length,
      xi k E.D.beta < ∑ c, |val (P.get ℓ).1 c - val (P.get ℓ).2 c| := by
    intro ℓ
    have h := hinv.sep (P.get ℓ) (List.get_mem P ℓ)
    rw [l1L_eq_sum, ← hvaldef] at h
    exact h
  have hQcost : 20 * ((L.map Prod.fst).length + 1) ^ 2 * (P.length + 1) ^ 3 ≤ A := by
    rw [← hA]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)
  refine ProgSpecR.bind0 ((computeStepQM_spec (Vp := V) (pairs := fun ℓ : Fin P.length => P.get ℓ)
      hm1 hz₁ (hval.mono hp₁) E.D.regime.xi_pos hsepQ).mono le_rfl hQcost fun _ _ _ h => h)
    (by omega) fun QR regs₂ hp₂ ⟨hQv, hQ1, hQsep⟩ => ?_
  have hp02 : regs <+: regs₂ := hp₁.trans hp₂
  obtain ⟨Qv, hQvdef⟩ : ∃ Qv : Fin (L.map Prod.fst).length → ℝ, Qv = fun c => evalReg regs₂ (QR c) :=
    ⟨_, rfl⟩
  obtain ⟨valP, hvalPdef⟩ : ∃ valP : Fin E.p → Fin (L.map Prod.fst).length → ℝ,
      valP = fun j c => val (E.pos j) c := ⟨_, rfl⟩
  have hvalP : (fun i c => evalReg regs₂ (cellsValR (L.map Prod.fst) (E.pos i) c)) = valP := by
    rw [hvalPdef]; exact funext fun i => funext fun c => ((hval _ _).mono hp02).2
  have hQ1' : ∀ c, |Qv c| ≤ 1 := by rw [hQvdef]; exact hQ1
  have hQsep' : ∀ ℓ : Fin P.length, xi k E.D.beta / (2 * ((L.map Prod.fst).length : ℝ) *
      (P.length : ℝ)) ≤ |qScore Qv (val (P.get ℓ).1) - qScore Qv (val (P.get ℓ).2)| := by
    rw [hQvdef]; exact hQsep
  -- the option rates
  have hRcost : optionRatesOps E.p (L.map Prod.fst).length ≤ B := by
    rw [← hB]
    refine (optionRatesOps_le _ _).trans (Nat.mul_le_mul_left _ ?_)
    have h1 : E.p * (L.map Prod.fst).length ≤ k * Mmax k m₀ := Nat.mul_le_mul hpk hmM
    have h2 : E.p ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hpk 2
    omega
  refine ProgSpecR.bind0 ((buildOptionRatesM_spec (V := V) (k := k) hp
      (fun j c => cellsValR (L.map Prod.fst) (E.pos j) c) QR (fun j c => ((hval _ _).mono hp02).1)
      (fun c => (hQv c).1)).mono le_rfl hRcost fun _ _ _ h => h)
    (by omega) fun rates regs₃ hp₃ ⟨_, hrX, hrY⟩ => ?_
  rw [hvalP, ← hQvdef] at hrX hrY
  have hvalP0 : ∀ j c, 0 ≤ valP j c := by
    intro j c; rw [hvalPdef, hvaldef]; exact nval_nonneg (E.pos j) _
  have hvalP1 : ∀ j, ∑ c, valP j c = 1 := by
    intro j
    rw [hvalPdef, hvaldef]
    exact sum_cellsVal_eq_one hcs (ef.posB_eq ▸ E.pos_mem j)
      (ef.tot_pos _ (ef.posB_eq ▸ E.pos_mem j))
  have hq0 := SecondDiv.abs_medScore_le hp hQ1' hvalP0 hvalP1
  -- the option reserve
  refine ProgSpecR.bind0 ((optionReserveM_spec (V := V) k E.p).mono le_rfl (le_of_eq hCr)
    fun _ _ _ h => h) (by omega) fun optR regs₄ hp₄ hopt => ?_
  have hopt' : 0 ≤ 2 * (E.p : ℝ) * lam k ∧ 2 * (E.p : ℝ) * lam k ≤ E.D.S / 4 :=
    ⟨by have := lam_pos k; positivity, (E.D.regime.options_rate_lt hpk).le⟩
  have hp04 : regs₀ <+: regs₄ := hpre.trans (hp02.trans (hp₃.trans hp₄))
  -- the base grants with the reserve `2 p λ`
  refine ProgSpecR.bind0 ((prepareBaseGrantsM_spec (V := V) E.D ef.open_iff (ef.S_reg.mono hp04)
      (ef.beta_reg.mono hp04) hopt (ef.plan_reg.mono hp04) (ef.cell_reg.mono hp04)
      (ef.pre_reg.mono hp04) hopt'.1 hopt'.2).mono le_rfl (le_of_eq hDb) fun _ _ _ h => h)
    (by omega) fun base regs₅ hp₅ ⟨R, hRM, _, hbf, hbfv, _⟩ => ?_
  have hp45 : regs₄ <+: regs₅ := hp₅
  have hp05 : regs₀ <+: regs₅ := hp04.trans hp₅
  have hp5 : regs <+: regs₅ := hp02.trans (hp₃.trans (hp₄.trans hp₅))
  have hUeq₅ : chartSet regs₅ E.Uc = chartSet regs₀ E.Uc := hU₀.chartSet_of_isPrefix hp05
  -- the rates on the cells
  have hX5 : ∀ c, RegIs regs₅ (rates.2.1 c)
      (SecondDiv.rateX (lam k) Qv (SecondDiv.medScore hp Qv valP) c) := fun c =>
    RegIs.mono (hp₄.trans hp₅) (hrX c)
  have hY5 : ∀ c, RegIs regs₅ (rates.2.2 c)
      (SecondDiv.rateY (lam k) Qv (SecondDiv.medScore hp Qv valP) c) := fun c =>
    RegIs.mono (hp₄.trans hp₅) (hrY c)
  obtain ⟨Rc, hRcdef⟩ : ∃ Rc, Rc = E.restartCells L base.2.2 rates.2.1 rates.2.2 := ⟨_, rfl⟩
  rw [← hRcdef]
  have hfr : ∀ c : Fin (L.map Prod.fst).length,
      (∀ d, E.restartFrac (base.2.2 (tagAt L c)) (rates.2.1 c) (rates.2.2 c) d < regs₅.length) ∧
      (∀ d, 0 ≤ evalReg regs₅ (E.restartFrac (base.2.2 (tagAt L c)) (rates.2.1 c)
        (rates.2.2 c) d)) ∧
      ∑ d, evalReg regs₅ (E.restartFrac (base.2.2 (tagAt L c)) (rates.2.1 c) (rates.2.2 c) d)
        = 1 := fun c =>
    E.restartFrac_valid (fun d => hbf _ d) (fun d => hbfv.1 _ d) (hbfv.2 _) (baseFrac_last _ _ _ _)
      (hX5 c) (hY5 c)
      (le_trans (by have := lam_pos k; positivity) (SecondDiv.rateX_mem (lam_pos k).le hQ1' hq0 c).1)
      (le_trans (by have := lam_pos k; positivity) (SecondDiv.rateY_mem (lam_pos k).le hQ1' hq0 c).1)
      (SecondDiv.rate_total _ _ _ _ c)
  have hcsR : CellsOK V E.X₀ (chartSet regs₅ E.Uc) regs₅ (Rc.map Prod.fst) := by
    rw [hUeq₅, hRcdef, restartCells_eq]
    exact recellsT_ok (hcs.mono hp5) (fun c d => (hfr c).1 d) (fun c d => (hfr c).2.1 d)
      fun c => (hfr c).2.2
  have htagR : ∀ y ∈ Rc, cellSet regs₅ y.1 ⊆ chartSet regs₀ (E.cellCh y.2) := by
    intro y hy
    rw [hRcdef, restartCells_eq] at hy
    obtain ⟨x, hx, hxy, hset⟩ := tag_recellsT hy
    rw [hset, ← hxy, cellSet_of_isPrefix (hcs.ok x.1 (List.mem_map_of_mem hx)).valid hp5]
    exact hinv.tags x hx
  have hsepR : ∀ pr ∈ P, xi k E.D.beta <
      l1L V E.X₀ (chartSet regs₅ E.Uc) regs₅ (Rc.map Prod.fst) pr.1 pr.2 := by
    intro pr hpr
    rw [hUeq₅, hRcdef, restartCells_eq, l1L_recellsT, l1L_of_isPrefix hcs.ok hp5]
    exact hinv.sep pr hpr
  have hRlen : Rc.length = (L.map Prod.fst).length := by
    rw [hRcdef, restartCells_eq, length_recellsT, List.length_map]
  have hRseg : segCount (Rc.map Prod.fst) = segCount (L.map Prod.fst) := by
    rw [hRcdef, restartCells_eq, segCount_recellsT]
  have hBsq := blockB_le_sq (X := E.X₀) (w := 2 * P.length) (by omega) hC₁
  have hGle : attemptOpsBound k E.C₁ E.Uc.length Rc.length (segCount (Rc.map Prod.fst))
      (blockB E.X₀ (2 * P.length) E.C₁) (rounds_J k) ≤ G := by
    rw [← hG]
    refine (attemptOpsBound_le hk1 hJ1 hC₁ hBsq).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) 9))
  -- the attempt
  have hatt := (runRoundingAttemptTagM_spec (V := V)
    (tagSet := fun a => chartSet regs₀ (E.cellCh a)) E.D.regime (X₀ := E.X₀) (Uc := E.Uc)
    (w := 2 * P.length) (cells := Rc) (initPairs := P) (regs := regs₅) (hU₀.of_isPrefix hp05)
    (fun i hi => by rw [hUeq₅]; exact ef.tot_pos i hi) ef.readers ef.readers_card ef.C_sub
    (ef.xi_reg.mono hp05) hcsR htagR hinv.pairs_in (by omega) hsepR (by omega) hC₁).mono
      le_rfl hGle fun _ _ _ h => h
  have hqatt : 16 * k ^ 2 * (k - E.X₀.C_set.card + 2 * P.length + 1) * rounds_J k =
      unitQ k * (E.s + 2 * P.length + 1) := by unfold unitQ s; ring
  rw [hqatt] at hatt
  refine (ProgSpecR.bind (Q₂ := Qloop k (T + (E.s + 4 * P.length + 1)))
    (cost := E.costLoop (T + (E.s + 4 * P.length + 1))) (op₂ := O)
    (Post₂ := E.LoopPost V regs₀ P.length) hatt
    fun res regs₆ hp₆ hres => ?_).mono ?_ (by omega) ?_
  · cases res with
    | overrun P' L' =>
      obtain ⟨⟨hin, hlen1, -, hsep', hcs', hlenM⟩, htag', hsegM⟩ := hres
      show ProgSpecR (next P' L') V regs₆ _ _ O _
      have hp06 : regs₀ <+: regs₆ := hp05.trans hp₆
      have hJB : rounds_J k * blockB E.X₀ (2 * P.length) E.C₁ ≤
          4 * k * rounds_J k * (E.s + 4 * P.length + 1) := by
        have h1 := Nat.mul_le_mul_left (rounds_J k) (blockB_le (X := E.X₀) (w := 2 * P.length) hC₁)
        have h2 : rounds_J k * (4 * k * (k - E.X₀.C_set.card + 2 * (2 * P.length) + 1)) =
            4 * k * rounds_J k * (E.s + 4 * P.length + 1) := by unfold s; ring
        omega
      have hdist : 4 * k * rounds_J k * (T + (E.s + 4 * P.length + 1)) =
          4 * k * rounds_J k * T + 4 * k * rounds_J k * (E.s + 4 * P.length + 1) := by ring
      refine (hnext P' L' regs₆ ⟨hp06, ef, hin, by omega, by omega, ?_, htag', ?_, by omega,
        ?_, ?_⟩ hlen1).mono le_rfl (le_of_eq hO) fun b regs' _ hb => ⟨?_, le_rfl⟩
      · rw [← hUeq₅]; exact hcs'
      · intro pr hpr; rw [← hUeq₅]; exact hsep' pr hpr
      · rw [hdist]; rw [hRlen] at hlenM; omega
      · rw [hdist]; rw [hRseg] at hsegM; omega
      · cases b with
        | restartSuccess I Ch out uf => exact ⟨by have := hb.1; omega, hb.2⟩
        | firstAttemptSuccess _ _ => exact hb.elim
        | failed => exact hb.elim
    | success cc =>
      obtain ⟨⟨hv, hd, hc, hacc, haccd⟩, hlenc⟩ := hres
      show ProgSpecR (E.finishRestartM hp base.1 cc P.length) V regs₆ _ _ O _
      refine ProgSpecR.ofSpec (q := 0) ?_ (Nat.zero_le _) fun _ _ _ _ => Nat.zero_le _
      refine (?_ : ProgSpec _ V regs₆ 0 E.Ofin _).mono le_rfl
        (by rw [← hO]; unfold opsLoop; omega) fun _ _ _ h => h
      have hp06 : regs₀ <+: regs₆ := hp05.trans hp₆
      have hUeq₆ : chartSet regs₆ E.Uc = chartSet regs₀ E.Uc := hU₀.chartSet_of_isPrefix hp06
      have hlenS : ∀ d, (cc d).length ≤ E.Lmax + rounds_J k * (16 * k ^ 2) := by
        intro d
        have h1 := hlenc d
        have h2 := Nat.mul_le_mul_left (rounds_J k) hBsq
        rw [hRseg] at h1
        omega
      have hrdP : ∀ j, E.X₀.buyer (E.pos j) ∈ E.X₀.readers := fun j =>
        ef.readers _ (ef.posB_eq ▸ E.pos_mem j)
      have htotP : ∀ j, 0 < (V (E.X₀.buyer (E.pos j))).val (chartSet regs₆ E.Uc) := fun j => by
        rw [hUeq₆]; exact ef.tot_pos _ (ef.posB_eq ▸ E.pos_mem j)
      unfold finishRestartM Ofin
      refine ProgSpec.bind_sub (E.readSecondDivM_spec (M₁ := base.1) (hU₀.of_isPrefix hp06) hv
        hlenS hrdP htotP (ef.pre_reg.mono hp06)) le_rfl (by omega)
        fun I regsI hpI ⟨hIb, hIg, hIo, hIc, hrx, hry, hbr⟩ => ?_
      have hp0I : regs₀ <+: regsI := hp06.trans hpI
      have hβI : RegHolds regsI I.betaR E.D.beta := by rw [hIb]; exact ef.beta_reg.mono hp0I
      have hopenI : ∀ i, I.openB i i = true := fun i => by
        rw [hIo, hRM]; exact (ef.open_iff _ _).mp (R.M₁_open _)
      have hcI : I.cList ≠ [] := by
        obtain ⟨j, hj⟩ := E.exists_pos_eq ef.cB_pos
        refine List.ne_nil_of_mem (a := j) (I.mem_cList.mpr ?_)
        simp [SecondDivInput.cSet, hIg, hIc, hj]
      refine ProgSpec.bind_sub (settleSecondDivisionM_spec_outcome (V := V) hp hpk I
        (fun i j => (hrx i j).1) (fun i j => (hry i j).1) (fun i j => (hbr i j).1) hβI
        E.D.regime.beta_pos hopenI hcI) le_rfl (by omega) fun out regs' hp' hout => ?_
      refine ProgSpec.pure_le ⟨le_rfl, h2u, hp, P, R, cc, (L.map Prod.fst).length, val, Qv, regsI, ?_,
        by rw [hRM], hp', hout⟩
      -- the facts of a successful restart
      have hset : ∀ d, chartSet regsI (cc d) = chartSet regs₆ (cc d) := fun d =>
        (hv d).chartSet_of_isPrefix hpI
      have hTdisj : ∀ a b : Fin m₀, a ≠ b →
          Disjoint (chartSet regs₀ (E.cellCh a)) (chartSet regs₀ (E.cellCh b)) := ef.cell_disj
      have hTsub : ∀ a, chartSet regs₀ (E.cellCh a) ⊆ chartSet regs₀ E.Uc := fun a => by
        rw [← ef.cell_cover]; exact Set.subset_iUnion (fun a => chartSet regs₀ (E.cellCh a)) a
      rw [hUeq₅, hRcdef] at hacc haccd
      rw [hUeq₅] at hc
      have hval0 : ∀ i c, 0 ≤ val i c := by
        intro i c; rw [hvaldef]; exact nval_nonneg i _
      have hval1 : ∀ i ∈ E.D.posB, ∑ c, val i c = 1 := by
        intro i hi
        rw [hvaldef]
        exact sum_cellsVal_eq_one hcs (ef.posB_eq ▸ hi) (ef.tot_pos _ (ef.posB_eq ▸ hi))
      refine ⟨hp0I, rfl, hinv.pairs_in, hu8, ?_, hQ1', hval0, hval1, fun pr hpr => ?_,
        fun d => (hv d).of_isPrefix hpI, fun d d' hdd => ?_, ?_, hlenS, fun i hi d => ?_, fun i hi F j => ?_, fun i hi F j => ?_, hIb, hIg, by rw [hIo, hRM], hIc,
        fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
      · have := Nat.mul_le_mul_left (4 * k * rounds_J k) hT
        omega
      · obtain ⟨ℓ, rfl⟩ := List.mem_iff_get.mp hpr
        exact hQsep' ℓ
      · rw [hset, hset]; exact hd d d' hdd
      · simp only [hset]; exact hc
      · rw [hset]
        have h := hacc i (ef.posB_eq ▸ hi) (Fin.castAdd (E.p + E.p) d)
        rw [E.cvL_restart_base hcs hp5 hbf hinv.tags hTdisj hTsub] at h
        simpa only [← ef.cellVal_eq] using h
      · rw [hset]
        have h := hacc i (ef.posB_eq ▸ hi) (E.optColor F j)
        rw [E.cvL_restart_opt hcs hp5 hX5 hY5, ← hvaldef] at h
        rwa [hvalPdef] at h
      · rw [hset]
        have h := haccd i hi (E.optColor F j)
        rw [E.cvL_restart_opt hcs hp5 hX5 hY5, ← hvaldef] at h
        rwa [hvalPdef] at h
      · rw [hset, ← hUeq₆]; exact hrx i j
      · rw [hset, ← hUeq₆]; exact hry i j
      · rw [hset, ← hUeq₆, ← hRM]; exact hbr i j
  · rw [Nat.add_comm]
    unfold Qloop
    have := qloop_step (K := unitQ k) hT hu8 (h2u.trans hCk)
    omega
  · intro b regs' _ hb
    refine ⟨hb, ?_⟩
    cases b with
    | restartSuccess I Ch out uf =>
      show unitQ k * (E.s + 2 * P.length + 1) + unitQ k * (10 * uf - (T + (E.s + 4 * P.length + 1)))
        ≤ unitQ k * (10 * uf - T)
      exact cost_step hT hu8 hb.1
    | firstAttemptSuccess _ _ => exact hb.elim
    | failed => exact hb.elim

end ExecInput

/-! ## The restarts and the whole division -/

namespace ExecInput

variable {k m₀ : ℕ} {E : ExecInput n k m₀} {regs₀ : List ℝ}

/-- **The restarts.** Under the invariant, the restarts end in a restart success with at least
`u = |P|` designated pairs. The fuel never runs out, since the number of designated pairs at least
doubles at each restart while twice it stays at most `|C| ≤ k`. -/
theorem restartLoopM_spec [NeZero k] : ∀ (fuel : ℕ) {C' : ℕ} (P : List (Fin k × Fin k))
    (L : List (AttemptCell n k C' × Fin m₀)) (T : ℕ) (regs : List ℝ),
    E.LoopInv V regs₀ fuel P L T regs →
    ProgSpecR (E.restartLoopM fuel P L) V regs (Qloop k T) (E.costLoop T) (E.opsLoop fuel)
      (E.LoopPost V regs₀ P.length)
  | 0, _, P, L, T, regs, hinv => by
    exfalso
    obtain ⟨hk2, -, h2u, hCk, -, -⟩ := hinv.basic
    have := hinv.fuel_ge
    omega
  | fuel + 1, _, P, L, T, regs, hinv => by
    rw [restartLoopM]
    exact restartStepM_spec hinv fun P' L' regs' hinv' hlen' => by
      have h := restartLoopM_spec fuel P' L' _ regs' hinv'
      rwa [hlen'] at h

/-- The number of budget units after the first attempt. -/
def T₁ (E : ExecInput n k m₀) : ℕ := E.s + 2 * E.w₀ + 1

/-- What a first-attempt success provides: a rematching `R` of the base grants without options
with `R.M₁ = M₁`, and the color charts, which are valid, pairwise disjoint, cover the bank, are
accurate to `η` for every positive buyer, and have at most `L₀ + J B₀` intervals. -/
def FirstPost (V : Fin n → CakeValuation) (E : ExecInput n k m₀) (regs₀ : List ℝ)
    (M₁ : Equiv.Perm (Fin k)) (cc : Fin (k + E.g) → Chart n) (regs' : List ℝ) : Prop :=
  ∃ R : Rematch E.D, R.M₁ = M₁ ∧ (∀ d, ChartValid regs' V E.X₀.readers (cc d)) ∧
    (∀ d d', d ≠ d' → Disjoint (chartSet regs' (cc d)) (chartSet regs' (cc d'))) ∧
    (⋃ d, chartSet regs' (cc d)) = chartSet regs₀ E.Uc ∧
    (∀ i ∈ E.D.posB, ∀ d, |nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regs' (cc d)) -
      ∑ a, baseFrac E.D R 0 a d.castSucc * E.D.cellVal i a| ≤ eta k E.D.beta) ∧
    ∀ d, (cc d).length ≤ E.L₀ + rounds_J k * blockB E.X₀ E.w₀ (k + E.g)

/-- **The postcondition of a division.** A first-attempt success satisfies `FirstPost`. A restart
success with `u` designated pairs has `8 (s + 1) < u` and `2 u ≤ |C|`, and satisfies
`RestartPost`. The division never fails. -/
def ExecPost (V : Fin n → CakeValuation) (E : ExecInput n k m₀) (regs₀ : List ℝ) :
    DivOutcome n k E.p E.q E.g → List ℝ → Prop
  | .firstAttemptSuccess M₁ cc, regs' => E.FirstPost V regs₀ M₁ cc regs'
  | .restartSuccess I Ch out u, regs' => 8 * (E.s + 1) < u ∧ 2 * u ≤ E.X₀.C_set.card ∧
      E.RestartPost V regs₀ I Ch out u regs'
  | .failed, _ => False

/-- The query bound of a division by outcome: `9 (16 k² J) (s + 1)` on a first-attempt success,
and `10 (16 k² J) u` on a restart success with `u` designated pairs. -/
def costExec (E : ExecInput n k m₀) : DivOutcome n k E.p E.q E.g → ℕ
  | .firstAttemptSuccess _ _ => 9 * unitQ k * (E.s + 1)
  | .restartSuccess _ _ _ u => 10 * unitQ k * u
  | .failed => unitQ k * (E.s + E.w₀ + 1) + Qloop k E.T₁

/-- The uniform query budget of a division. -/
def Qexec (E : ExecInput n k m₀) : ℕ := unitQ k * (E.s + E.w₀ + 1) + Qloop k E.T₁

/-- The operations of a division. -/
def opsExec (E : ExecInput n k m₀) : ℕ :=
  1 + baseOps k m₀ +
    attemptOpsBound k (k + E.g) E.Uc.length m₀ E.L₀ (blockB E.X₀ E.w₀ (k + E.g)) (rounds_J k) +
      E.opsLoop k

theorem segCount_cells0 (fR : Fin m₀ → Fin (k + E.g + 1) → Reg) :
    segCount ((E.cells0 fR).map Prod.fst) = E.L₀ := by
  unfold segCount cells0 L₀
  rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem map_fst_cells0 (fR : Fin m₀ → Fin (k + E.g + 1) → Reg) :
    (E.cells0 fR).map Prod.fst = initialCells E.cellCh E.rawR E.valR fun a d => fR a d.castSucc := by
  unfold cells0 initialCells
  rw [List.map_ofFn]
  rfl

/-- **The division of Section 2** (lines 106–271). `executeDivisionM` never fails. On a
first-attempt success it asks at most `9 (16 k² J) (s + 1)` queries, and on a restart success with
`u` designated pairs at most `10 (16 k² J) u` queries, where `J = rounds_J k = O(log(2k))`. It uses
at most `opsExec` operations. Its outcome satisfies `ExecPost`. -/
theorem executeDivisionM_spec [NeZero k] {regs : List ℝ} (ef : E.Facts V regs) :
    ProgSpecR E.executeDivisionM V regs E.Qexec E.costExec E.opsExec (E.ExecPost V regs) := by
  have hk2 : 2 ≤ k := E.D.regime.two_le
  have hk1 : 1 ≤ k := by omega
  have hJ1 : 1 ≤ rounds_J k := one_le_rounds_J k
  have hgk : E.g ≤ k := E.D.numGroups_le
  have hCk := ef.C_card_le
  have hU₀ := ef.U_valid
  unfold executeDivisionM opsExec
  refine ProgSpecR.bind0 (emitConst_regIs 0) (by omega) fun zR regs₁ hp₁ hz => ?_
  have hz₁ : RegIs regs₁ zR 0 := by simpa using hz
  -- the base grants without options
  refine ProgSpecR.bind0 (prepareBaseGrantsM_spec (V := V) E.D ef.open_iff (ef.S_reg.mono hp₁)
      (ef.beta_reg.mono hp₁) hz₁ (ef.plan_reg.mono hp₁) (ef.cell_reg.mono hp₁)
      (ef.pre_reg.mono hp₁) le_rfl (by have := E.D.regime.S_pos; linarith)) (by omega)
    fun base regs₂ hp₂ ⟨R, hRM, _, hbf, hbfv, _⟩ => ?_
  have hp02 : regs <+: regs₂ := hp₁.trans hp₂
  have hUeq₂ : chartSet regs₂ E.Uc = chartSet regs E.Uc := hU₀.chartSet_of_isPrefix hp02
  -- the initial cells
  have hfr0 : IsValidFractions (evalMat regs₂ fun a (d : Fin (k + E.g)) => base.2.2 a d.castSucc) := by
    refine ⟨fun a d => ?_, fun a => ?_⟩
    · rw [evalMat, (hbf a _).2]; exact hbfv.1 a _
    · simp only [evalMat, fun a d => (hbf a d).2]
      have h := hbfv.2 a
      rw [Fin.sum_univ_castSucc, baseFrac_last] at h
      linarith
  have hcells : CellsOK V E.X₀ (chartSet regs₂ E.Uc) regs₂ ((E.cells0 base.2.2).map Prod.fst) := by
    rw [map_fst_cells0, hUeq₂]
    refine initialCells_ok (fun a => (ef.cell_valid a).of_isPrefix hp02) (fun a a' h => ?_) ?_
      (fun a i hi => ?_) (fun a i => ?_) (fun a d => (hbf a _).1) hfr0
    · rw [(ef.cell_valid a).chartSet_of_isPrefix hp02, (ef.cell_valid a').chartSet_of_isPrefix hp02]
      exact ef.cell_disj a a' h
    · simp only [fun a => (ef.cell_valid a).chartSet_of_isPrefix hp02]; exact ef.cell_cover
    · rw [(ef.cell_valid a).chartSet_of_isPrefix hp02]; exact (ef.cell_raw a i hi).mono hp02
    · rw [(ef.cell_valid a).chartSet_of_isPrefix hp02]; exact (ef.cell_val a i).mono hp02
  have htag0 : ∀ y ∈ E.cells0 base.2.2, cellSet regs₂ y.1 ⊆ chartSet regs (E.cellCh y.2) := by
    intro y hy
    unfold cells0 at hy
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hy
    show chartSet regs₂ (E.cellCh a) ⊆ _
    rw [(ef.cell_valid a).chartSet_of_isPrefix hp02]
  have hlen0 : (E.cells0 base.2.2).length = m₀ := by simp [cells0]
  have hC0 : k + E.g ≤ 4 * k := by omega
  have hw₀ : E.w₀ ≤ k := min_le_right _ _
  -- the first attempt
  have hatt := runRoundingAttemptTagM_spec (V := V) (tagSet := fun a => chartSet regs (E.cellCh a))
    E.D.regime (X₀ := E.X₀) (Uc := E.Uc) (w := E.w₀) (cells := E.cells0 base.2.2) (initPairs := [])
    (regs := regs₂) (hU₀.of_isPrefix hp02) (fun i hi => by rw [hUeq₂]; exact ef.tot_pos i hi)
    ef.readers ef.readers_card ef.C_sub (ef.xi_reg.mono hp02) hcells htag0
    ⟨List.nodup_nil, by simp [endpoints]⟩ (Nat.zero_le _) (by simp) hw₀ hC0
  rw [hlen0, segCount_cells0] at hatt
  have hqatt : 16 * k ^ 2 * (k - E.X₀.C_set.card + E.w₀ + 1) * rounds_J k =
      unitQ k * (E.s + E.w₀ + 1) := by unfold unitQ s; ring
  rw [hqatt] at hatt
  refine (ProgSpecR.bind (Q₂ := Qloop k E.T₁) (cost := E.costLoop E.T₁) (op₂ := E.opsLoop k)
    (Post₂ := fun b regs' => match b with
      | .firstAttemptSuccess M₁ cc => E.FirstPost V regs M₁ cc regs'
      | b => E.LoopPost V regs (E.w₀ + 1) b regs') hatt
    fun res regs₃ hp₃ hres => ?_).mono ?_ (by omega) ?_
  · cases res with
    | success cc =>
      obtain ⟨⟨hv, hd, hc, hacc, -⟩, hlenc⟩ := hres
      refine ProgSpecR.pure ⟨R, hRM.symm, hv, hd, by rw [hc, hUeq₂], fun i hi d => ?_, hlenc⟩
      have h := hacc i (ef.posB_eq ▸ hi) d
      rw [hUeq₂, map_fst_cells0, cvL_initialCells] at h
      convert h using 3
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hbf a _).2, ef.cellVal_eq, mul_comm, (ef.cell_valid a).chartSet_of_isPrefix hp02]
    | overrun P L =>
      obtain ⟨⟨hin, hlen1, -, hsep', hcs', hlenM⟩, htag', hsegM⟩ := hres
      show ProgSpecR (E.restartLoopM k P L) V regs₃ _ _ _ _
      have hp03 : regs <+: regs₃ := hp02.trans hp₃
      have h2u := two_mul_length_le_of_pairsIn hin
      have hw8 : E.w₀ = 8 * (E.s + 1) := by
        unfold w₀ at hlen1 ⊢; unfold s at *; omega
      have hJB : rounds_J k * blockB E.X₀ E.w₀ (k + E.g) ≤ 4 * k * rounds_J k * E.T₁ := by
        have h1 := Nat.mul_le_mul_left (rounds_J k) (blockB_le (X := E.X₀) (w := E.w₀) hC0)
        have h2 : rounds_J k * (4 * k * (k - E.X₀.C_set.card + 2 * E.w₀ + 1)) =
            4 * k * rounds_J k * E.T₁ := by unfold T₁ s; ring
        omega
      refine (restartLoopM_spec k P L E.T₁ regs₃ ⟨hp03, ef, hin, by rw [hlen1, hw8]; omega,
        by omega, ?_, htag', ?_, by unfold T₁; rw [hlen1, hw8]; omega, by omega, by omega⟩).mono
        le_rfl le_rfl fun b regs' _ hb => ⟨?_, le_rfl⟩
      · rw [← hUeq₂]; exact hcs'
      · intro pr hpr; rw [← hUeq₂]; exact hsep' pr hpr
      · rw [hlen1] at hb
        cases b with
        | restartSuccess I Ch out u => exact hb
        | firstAttemptSuccess _ _ => exact hb.elim
        | failed => exact hb.elim
  · unfold Qexec; omega
  · intro b regs' _ hb
    cases b with
    | firstAttemptSuccess M₁ cc =>
      refine ⟨hb, ?_⟩
      show unitQ k * (E.s + E.w₀ + 1) + 0 ≤ 9 * unitQ k * (E.s + 1)
      have : E.s + E.w₀ + 1 ≤ 9 * (E.s + 1) := by unfold w₀; omega
      have := Nat.mul_le_mul_left (unitQ k) this
      rw [Nat.add_zero]
      calc unitQ k * (E.s + E.w₀ + 1) ≤ unitQ k * (9 * (E.s + 1)) := this
        _ = 9 * unitQ k * (E.s + 1) := by ring
    | restartSuccess I Ch out u =>
      obtain ⟨hu, h2u, hpost⟩ := hb
      have hu8 : 8 * (E.s + 1) < u := by
        obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := hpost
        exact hf.u_gt
      refine ⟨⟨hu8, h2u, hpost⟩, ?_⟩
      show unitQ k * (E.s + E.w₀ + 1) + unitQ k * (10 * u - E.T₁) ≤ 10 * unitQ k * u
      have hT : E.T₁ ≤ 10 * u := by unfold T₁ w₀; omega
      have h1 : E.s + E.w₀ + 1 + (10 * u - E.T₁) ≤ 10 * u := by unfold T₁ at hT ⊢; omega
      rw [← Nat.mul_add]
      calc unitQ k * (E.s + E.w₀ + 1 + (10 * u - E.T₁)) ≤ unitQ k * (10 * u) :=
            Nat.mul_le_mul_left _ h1
        _ = 10 * unitQ k * u := by ring
    | failed => exact hb.elim

end ExecInput

end LeanAlmostCubic.Section2

namespace LeanAlmostCubic.Section2

open Finset Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ## From a restart success to the facts of Section 2.2 -/

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

theorem pos_injective : Function.Injective E.pos := (E.D.posB.orderEmbOfFin rfl).injective

theorem nb_injective : Function.Injective E.nb := (E.D.posBᶜ.orderEmbOfFin rfl).injective

theorem nb_not_mem (t : Fin E.q) : E.nb t ∉ E.D.posB :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem E.D.posBᶜ rfl t)

theorem exists_nb_eq {i : Fin k} (hi : i ∉ E.D.posB) : ∃ t, E.nb t = i := by
  have : i ∈ Set.range (E.D.posBᶜ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; simpa using hi
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht⟩

/-- The index of a positive buyer among the positive buyers. -/
noncomputable def posIdx (hp : 1 ≤ E.p) (i : Fin k) : Fin E.p := by
  classical
  exact if h : i ∈ E.D.posB then Classical.choose (E.exists_pos_eq h) else ⟨0, hp⟩

theorem pos_posIdx (hp : 1 ≤ E.p) {i : Fin k} (hi : i ∈ E.D.posB) : E.pos (E.posIdx hp i) = i := by
  unfold posIdx
  rw [dite_eq_left hi]
  exact Classical.choose_spec (E.exists_pos_eq hi)

theorem posIdx_pos (hp : 1 ≤ E.p) (j : Fin E.p) : E.posIdx hp (E.pos j) = j :=
  E.pos_injective (E.pos_posIdx hp (E.pos_mem j))

/-- The index of a null buyer among the null buyers (`0` for a positive buyer, if any). -/
noncomputable def nbIdx (t₀ : Fin E.q) (i : Fin k) : Fin E.q := by
  classical
  exact if h : i ∉ E.D.posB then Classical.choose (E.exists_nb_eq h) else t₀

theorem nb_nbIdx (t₀ : Fin E.q) {i : Fin k} (hi : i ∉ E.D.posB) : E.nb (E.nbIdx t₀ i) = i := by
  unfold nbIdx
  rw [dite_eq_left hi]
  exact Classical.choose_spec (E.exists_nb_eq hi)

theorem nbIdx_nb (t₀ t : Fin E.q) : E.nbIdx t₀ (E.nb t) = t :=
  E.nb_injective (E.nb_nbIdx t₀ (E.nb_not_mem t))

theorem grpIdx_eq_iff {i i' : Fin k} : E.grpIdx i = E.grpIdx i' ↔
    sepGroup E.D.posB E.D.grp₀ i = sepGroup E.D.posB E.D.grp₀ i' := by
  constructor
  · intro h
    exact congrArg Subtype.val ((E.D.groupSet.orderIsoOfFin rfl).symm.injective h)
  · intro h
    unfold grpIdx
    congr 1
    exact Subtype.ext h

theorem labelColor_injective : Function.Injective E.labelColor := fun a b h => by
  unfold labelColor at h
  exact Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)

/-! ### The pieces of the second division and the colors of the restart -/

variable (M₁ : Equiv.Perm (Fin k))

/-- The color of a rounded piece of the second division. -/
def colOf : InPiece E.p E.q E.g → Fin E.C₁
  | .inl j => E.labelColor (M₁ (E.pos j))
  | .inr (.inl t) => E.labelColor (M₁ (E.nb t))
  | .inr (.inr (.inl t)) => E.bankColor t
  | .inr (.inr (.inr e)) => E.optColor e.1 e.2

/-- The label whose current content a rounded piece carries, if any. -/
def labOf : InPiece E.p E.q E.g → Option (Fin k)
  | .inl j => some (M₁ (E.pos j))
  | .inr (.inl t) => some (M₁ (E.nb t))
  | _ => none

/-- The piece of a label color. -/
noncomputable def labPiece (hp : 1 ≤ E.p) (t₀ : Fin E.q ⊕ Unit) (ℓ : Fin k) :
    InPiece E.p E.q E.g := by
  classical
  exact if M₁.symm ℓ ∈ E.D.posB then .inl (E.posIdx hp (M₁.symm ℓ))
    else match t₀ with
      | .inl t₀ => .inr (.inl (E.nbIdx t₀ (M₁.symm ℓ)))
      | .inr _ => .inl ⟨0, hp⟩

/-- The piece of a restart color. -/
noncomputable def colInv (hp : 1 ≤ E.p) (t₀ : Fin E.q ⊕ Unit) : Fin E.C₁ → InPiece E.p E.q E.g :=
  Fin.addCases (motive := fun _ => InPiece E.p E.q E.g)
    (Fin.addCases (motive := fun _ => InPiece E.p E.q E.g) (E.labPiece M₁ hp t₀)
      fun t => .inr (.inr (.inl t)))
    (Fin.addCases (motive := fun _ => InPiece E.p E.q E.g) (fun j => .inr (.inr (.inr (.X, j))))
      fun j => .inr (.inr (.inr (.Y, j))))

theorem colInv_colOf (hp : 1 ≤ E.p) (t₀ : Fin E.q ⊕ Unit)
    (ht₀ : Fin E.q → ∃ t', t₀ = .inl t') (a : InPiece E.p E.q E.g) :
    E.colInv M₁ hp t₀ (E.colOf M₁ a) = a := by
  rcases a with j | t | t | ⟨F, j⟩
  · simp only [colOf, colInv, labelColor, Fin.addCases_left, labPiece, Equiv.symm_apply_apply,
      E.pos_mem j, ite_true, E.posIdx_pos]
  · obtain ⟨t', rfl⟩ := ht₀ t
    simp only [colOf, colInv, labelColor, Fin.addCases_left, labPiece, Equiv.symm_apply_apply,
      E.nb_not_mem t, ite_false, E.nbIdx_nb]
  · simp only [colOf, colInv, bankColor, Fin.addCases_left, Fin.addCases_right]
  · cases F <;> simp only [colOf, colInv, optColor, famSel, Fin.addCases_left, Fin.addCases_right]

theorem colOf_colInv (hp : 1 ≤ E.p) (t₀ : Fin E.q ⊕ Unit)
    (ht₀ : ∀ i : Fin k, i ∉ E.D.posB → ∃ t', t₀ = .inl t') (d : Fin E.C₁) :
    E.colOf M₁ (E.colInv M₁ hp t₀ d) = d := by
  refine Fin.addCases (fun d₀ => ?_) (fun e => ?_) d
  · refine Fin.addCases (fun ℓ => ?_) (fun t => ?_) d₀
    · simp only [colInv, Fin.addCases_left, labPiece]
      by_cases hℓ : M₁.symm ℓ ∈ E.D.posB
      · simp only [hℓ, ite_true, colOf, E.pos_posIdx hp hℓ, Equiv.apply_symm_apply, labelColor]
      · obtain ⟨t', ht'⟩ := ht₀ _ hℓ
        subst ht'
        simp only [hℓ, ite_false, colOf, E.nb_nbIdx t' hℓ, Equiv.apply_symm_apply, labelColor]
    · simp only [colInv, Fin.addCases_left, Fin.addCases_right, colOf, bankColor]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) e
    · simp only [colInv, Fin.addCases_right, Fin.addCases_left, colOf, optColor, famSel]
    · simp only [colInv, Fin.addCases_right, colOf, optColor, famSel]

end ExecInput

theorem baseFrac_label {k m₀ : ℕ} (D : DivisionInput k m₀) (R : Rematch D) (opt : ℝ) (a : Fin m₀)
    (ℓ : Fin k) :
    baseFrac D R opt a (Fin.castSucc (Fin.castAdd (numGroupsOf D.posB D.grp₀) ℓ)) =
      R.labelFrac opt ℓ a := by
  unfold baseFrac baseColor
  simp

theorem baseFrac_bank {k m₀ : ℕ} (D : DivisionInput k m₀) (R : Rematch D) (opt : ℝ) (a : Fin m₀)
    (t : Fin (numGroupsOf D.posB D.grp₀)) :
    baseFrac D R opt a (Fin.castSucc (Fin.natAdd k t)) = gam k D.beta := by
  unfold baseFrac baseColor
  simp

namespace ExecInput

variable {k m₀ : ℕ} {E : ExecInput n k m₀}

/-- The facts about the current contents of the labels: valid charts, pairwise disjoint and
disjoint from the bank, and the values `preVal` of the division are their normalized values for
the positive buyers. -/
structure LabelFacts (E : ExecInput n k m₀) (V : Fin n → CakeValuation) (regs : List ℝ) :
    Prop where
  label_valid : ∀ ℓ, ChartValid regs V E.X₀.readers (E.labelCh ℓ)
  label_disj : ∀ ℓ ℓ', ℓ ≠ ℓ' →
    Disjoint (chartSet regs (E.labelCh ℓ)) (chartSet regs (E.labelCh ℓ'))
  label_U : ∀ ℓ, Disjoint (chartSet regs (E.labelCh ℓ)) (chartSet regs E.Uc)
  preVal_eq : ∀ i ∈ E.D.posB, ∀ ℓ, E.D.preVal i ℓ =
    (V (E.X₀.buyer i)).val (chartSet regs (E.labelCh ℓ)) /
      (V (E.X₀.buyer i)).val (chartSet regs E.Uc)

variable {regs₀ : List ℝ} {hp : 1 ≤ E.p} {u : ℕ} {P : List (Fin k × Fin k)} {R : Rematch E.D}
  {cc : Fin E.C₁ → Chart n} {m : ℕ} {valK : Fin k → Fin m → ℝ} {Q : Fin m → ℝ} {regsI : List ℝ}
  {I : SecondDivInput E.p E.g}

/-- After a restart, a positive buyer's recorded value of a base label with its current content is
within `η` of its planned value under the base grants. -/
theorem RestartFacts.label_close (h : E.RestartFacts V regs₀ hp u P R cc m valK Q regsI I)
    {i : Fin k} (hi : i ∈ E.D.posB) (ℓ : Fin k) :
    |E.D.preVal i ℓ + nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regsI (cc (E.labelColor ℓ))) -
      R.baseVal (2 * E.p * lam k) i ℓ| ≤ eta k E.D.beta := by
  have h1 := h.acc_base i hi (Fin.castAdd E.g ℓ)
  simp only [baseFrac_label] at h1
  have h2 : R.baseVal (2 * E.p * lam k) i ℓ = E.D.preVal i ℓ +
      ∑ a, R.labelFrac (2 * E.p * lam k) ℓ a * E.D.cellVal i a := rfl
  rw [h2]
  have h3 : E.labelColor ℓ = Fin.castAdd (E.p + E.p) (Fin.castAdd E.g ℓ) := rfl
  rw [h3]
  convert h1 using 2
  ring

/-- After a restart, every positive buyer values every group bank at `γ ± η`. -/
theorem RestartFacts.bank_close (h : E.RestartFacts V regs₀ hp u P R cc m valK Q regsI I)
    {i : Fin k} (hi : i ∈ E.D.posB) (t : Fin E.g) :
    |nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regsI (cc (E.bankColor t))) - gam k E.D.beta|
      ≤ eta k E.D.beta := by
  have h1 := h.acc_base i hi (Fin.natAdd k t)
  simp only [baseFrac_bank, ← Finset.mul_sum, E.D.cellVal_sum i hi, mul_one] at h1
  exact h1

end ExecInput

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- The designated pairs of a restart, as pairs of positive buyers. -/
noncomputable def desigPairs (hp : 1 ≤ E.p) (P : List (Fin k × Fin k)) (u : ℕ)
    (hlen : P.length = u) (hin : PairsIn E.X₀.C_set P)
    (hC : ∀ i ∈ E.X₀.C_set, i ∈ E.D.posB) : SecondDiv.DesigPairs E.p u where
  pa t := E.posIdx hp (P.get (Fin.cast hlen.symm t)).1
  pb t := E.posIdx hp (P.get (Fin.cast hlen.symm t)).2
  pa_inj := by
    intro t t' h
    have hnd := (List.nodup_append.mp hin.1).1
    have hm : ∀ t : Fin P.length, (P.get t).1 ∈ E.D.posB := fun t =>
      hC _ (hin.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.get_mem P t))))
    have h' := congrArg E.pos h
    rw [E.pos_posIdx hp (hm _), E.pos_posIdx hp (hm _)] at h'
    simp only [List.get_eq_getElem, Fin.val_cast] at h'
    have := (hnd.getElem_inj_iff (i := t.val) (j := t'.val) (hi := by simp; omega)
      (hj := by simp; omega)).mp (by simpa using h')
    exact Fin.ext this
  pb_inj := by
    intro t t' h
    have hnd := (List.nodup_append.mp hin.1).2.1
    have hm : ∀ t : Fin P.length, (P.get t).2 ∈ E.D.posB := fun t =>
      hC _ (hin.2 _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem P t))))
    have h' := congrArg E.pos h
    rw [E.pos_posIdx hp (hm _), E.pos_posIdx hp (hm _)] at h'
    simp only [List.get_eq_getElem, Fin.val_cast] at h'
    have := (hnd.getElem_inj_iff (i := t.val) (j := t'.val) (hi := by simp; omega)
      (hj := by simp; omega)).mp (by simpa using h')
    exact Fin.ext this
  disjoint := by
    intro t t' h
    have hdj := (List.nodup_append.mp hin.1).2.2
    have hm1 : ∀ t : Fin P.length, (P.get t).1 ∈ E.D.posB := fun t =>
      hC _ (hin.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.get_mem P t))))
    have hm2 : ∀ t : Fin P.length, (P.get t).2 ∈ E.D.posB := fun t =>
      hC _ (hin.2 _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem P t))))
    have h' := congrArg E.pos h
    rw [E.pos_posIdx hp (hm1 _), E.pos_posIdx hp (hm2 _)] at h'
    exact hdj _ (List.mem_map_of_mem (List.get_mem P _)) _
      (List.mem_map_of_mem (List.get_mem P _)) h'

theorem pos_pa (hp : 1 ≤ E.p) {P : List (Fin k × Fin k)} {u : ℕ} (hlen : P.length = u)
    (hin : PairsIn E.X₀.C_set P) (hC : ∀ i ∈ E.X₀.C_set, i ∈ E.D.posB) (t : Fin u) :
    E.pos ((E.desigPairs hp P u hlen hin hC).pa t) = (P.get (Fin.cast hlen.symm t)).1 :=
  E.pos_posIdx hp (hC _ (hin.2 _ (List.mem_append_left _
    (List.mem_map_of_mem (List.get_mem P _)))))

theorem pos_pb (hp : 1 ≤ E.p) {P : List (Fin k × Fin k)} {u : ℕ} (hlen : P.length = u)
    (hin : PairsIn E.X₀.C_set P) (hC : ∀ i ∈ E.X₀.C_set, i ∈ E.D.posB) (t : Fin u) :
    E.pos ((E.desigPairs hp P u hlen hin hC).pb t) = (P.get (Fin.cast hlen.symm t)).2 :=
  E.pos_posIdx hp (hC _ (hin.2 _ (List.mem_append_right _
    (List.mem_map_of_mem (List.get_mem P _)))))

/-- A designated buyer of the second division is an endpoint of a designated pair. -/
theorem pos_mem_endpoints_of_isDesig (hp : 1 ≤ E.p) {P : List (Fin k × Fin k)} {u : ℕ}
    (hlen : P.length = u) (hin : PairsIn E.X₀.C_set P) (hC : ∀ i ∈ E.X₀.C_set, i ∈ E.D.posB)
    {i : Fin E.p} (hi : (E.desigPairs hp P u hlen hin hC).IsDesig i) :
    E.pos i ∈ endpoints P := by
  obtain ⟨t, ht | ht⟩ := hi
  · rw [← ht, E.pos_pa]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.get_mem P _))
  · rw [← ht, E.pos_pb]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.get_mem P _))

variable {E} {regs₀ : List ℝ}

/-- The group `C` of the second division is the group `C_set` of the division. -/
theorem mem_cSet_iff (ef : E.Facts V regs₀) {I : SecondDivInput E.p E.g}
    (hg : I.grp = fun j => E.grpIdx (E.pos j)) (hc : I.cGrp = E.grpIdx E.cB) (j : Fin E.p) :
    j ∈ I.cSet ↔ E.pos j ∈ E.X₀.C_set := by
  have hj := E.pos_mem j
  have hB := ef.cB_pos
  simp only [SecondDivInput.cSet, mem_filter, mem_univ, true_and, hg, hc, E.grpIdx_eq_iff,
    sepGroup, hj, hB, ite_true, Nat.add_right_cancel_iff, ef.C_iff]

theorem card_cSet (ef : E.Facts V regs₀) (hp : 1 ≤ E.p) {I : SecondDivInput E.p E.g}
    (hg : I.grp = fun j => E.grpIdx (E.pos j)) (hc : I.cGrp = E.grpIdx E.cB) :
    #I.cSet = E.X₀.C_set.card := by
  rw [← Finset.card_map ⟨E.pos, E.pos_injective⟩]
  congr 1
  ext i
  simp only [mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_cSet_iff ef hg hc j).mp hj
  · intro hi
    have hiP : i ∈ E.D.posB := ((ef.C_iff i).mp hi).1
    refine ⟨E.posIdx hp i, (mem_cSet_iff ef hg hc _).mpr ?_, E.pos_posIdx hp hiP⟩
    rwa [E.pos_posIdx hp hiP]

end ExecInput

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

theorem pos_ne_nb (j : Fin E.p) (t : Fin E.q) : E.pos j ≠ E.nb t := fun h =>
  E.nb_not_mem t (h ▸ E.pos_mem j)

theorem labOf_inj (M₁ : Equiv.Perm (Fin k)) {a b : InPiece E.p E.q E.g} {ℓ : Fin k}
    (ha : E.labOf M₁ a = some ℓ) (hb : E.labOf M₁ b = some ℓ) : a = b := by
  rcases a with j | t | t | e <;> rcases b with j' | t' | t' | e' <;>
    simp only [labOf, Option.some.injEq, reduceCtorEq] at ha hb
  · rw [← hb] at ha; rw [E.pos_injective (M₁.injective ha)]
  · rw [← hb] at ha; exact absurd (M₁.injective ha) (E.pos_ne_nb _ _)
  · rw [← hb] at ha; exact absurd (M₁.injective ha).symm (E.pos_ne_nb _ _)
  · rw [← hb] at ha; rw [E.nb_injective (M₁.injective ha)]

theorem secondCharts_inCh (M₁ : Equiv.Perm (Fin k)) (cc : Fin E.C₁ → Chart n) (regs : List ℝ)
    (a : InPiece E.p E.q E.g) :
    chartSet regs ((E.secondCharts M₁ cc).inCh a) =
      ((E.labOf M₁ a).elim ∅ fun ℓ => chartSet regs (E.labelCh ℓ)) ∪
        chartSet regs (cc (E.colOf M₁ a)) := by
  rcases a with j | t | t | e <;>
    simp [SecondDivCharts.inCh, secondCharts, labOf, colOf, chartSet_append]

/-- **The rounded pieces of the second division partition the parent labels with the bank.** -/
theorem secondCharts_partition {regs : List ℝ} {B : Finset (Fin n)} (M₁ : Equiv.Perm (Fin k))
    {cc : Fin E.C₁ → Chart n} (hp : 1 ≤ E.p)
    (hlv : ∀ ℓ, ChartValid regs V B (E.labelCh ℓ))
    (hld : ∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (chartSet regs (E.labelCh ℓ)) (chartSet regs (E.labelCh ℓ')))
    (hlU : ∀ ℓ, Disjoint (chartSet regs (E.labelCh ℓ)) (chartSet regs E.Uc))
    (hcv : ∀ d, ChartValid regs V B (cc d))
    (hcd : ∀ d d', d ≠ d' → Disjoint (chartSet regs (cc d)) (chartSet regs (cc d')))
    (hcc : (⋃ d, chartSet regs (cc d)) = chartSet regs E.Uc) :
    (∀ a, ChartValid regs V B ((E.secondCharts M₁ cc).inCh a)) ∧
    (Pairwise fun a b => Disjoint (chartSet regs ((E.secondCharts M₁ cc).inCh a))
      (chartSet regs ((E.secondCharts M₁ cc).inCh b))) ∧
    (⋃ a, chartSet regs ((E.secondCharts M₁ cc).inCh a)) =
      (E.secondCharts M₁ cc).parentSet regs := by
  classical
  set t₀ : Fin E.q ⊕ Unit := if h : 0 < E.q then .inl ⟨0, h⟩ else .inr () with ht₀def
  have ht₀ : Fin E.q → ∃ t', t₀ = .inl t' := fun t => ⟨⟨0, t.pos⟩, by
    rw [ht₀def, dite_eq_left t.pos]⟩
  have ht₀' : ∀ i : Fin k, i ∉ E.D.posB → ∃ t', t₀ = .inl t' := fun i hi => by
    obtain ⟨t, -⟩ := E.exists_nb_eq hi
    exact ht₀ t
  have hinj : Function.Injective (E.colOf M₁) :=
    Function.LeftInverse.injective (E.colInv_colOf M₁ hp t₀ ht₀)
  have hccU : ∀ d, chartSet regs (cc d) ⊆ chartSet regs E.Uc := fun d => by
    rw [← hcc]; exact Set.subset_iUnion (fun d => chartSet regs (cc d)) d
  have hlabU : ∀ (a : InPiece E.p E.q E.g) d,
      Disjoint ((E.labOf M₁ a).elim ∅ fun ℓ => chartSet regs (E.labelCh ℓ)) (chartSet regs (cc d)) := by
    intro a d
    cases E.labOf M₁ a with
    | none => exact Set.empty_disjoint _
    | some ℓ => exact (hlU ℓ).mono_right (hccU d)
  refine ⟨fun a => ?_, fun a b hab => ?_, ?_⟩
  · rcases a with j | t | t | e
    · exact (hlv _).append (hcv _) ((hlU _).mono_right (hccU _))
    · exact (hlv _).append (hcv _) ((hlU _).mono_right (hccU _))
    · exact hcv _
    · exact hcv _
  · show Disjoint (chartSet regs ((E.secondCharts M₁ cc).inCh a))
      (chartSet regs ((E.secondCharts M₁ cc).inCh b))
    rw [E.secondCharts_inCh, E.secondCharts_inCh]
    refine Disjoint.union_left (Disjoint.union_right ?_ (hlabU a _))
      (Disjoint.union_right (hlabU b _).symm (hcd _ _ fun h => hab (hinj h)))
    rcases ha : E.labOf M₁ a with _ | ℓ
    · exact Set.empty_disjoint _
    · rcases hb : E.labOf M₁ b with _ | ℓ'
      · exact Set.disjoint_empty _
      · refine hld ℓ ℓ' fun h => hab ?_
        rw [h] at ha
        exact E.labOf_inj M₁ ha hb
  · have hpar : (E.secondCharts M₁ cc).parentSet regs =
        (⋃ x : Fin E.p ⊕ Fin E.q, chartSet regs (Sum.elim (fun j => E.labelCh (M₁ (E.pos j)))
          (fun t => E.labelCh (M₁ (E.nb t))) x)) ∪ chartSet regs E.Uc := rfl
    rw [hpar]
    ext y
    simp only [Set.mem_iUnion, Set.mem_union, E.secondCharts_inCh]
    constructor
    · rintro ⟨a, hy | hy⟩
      · left
        rcases a with j | t | t | e
        · exact ⟨.inl j, by simpa [labOf] using hy⟩
        · exact ⟨.inr t, by simpa [labOf] using hy⟩
        · simp [labOf] at hy
        · simp [labOf] at hy
      · right; exact hccU _ hy
    · rintro (⟨x, hy⟩ | hy)
      · rcases x with j | t
        · exact ⟨.inl j, Or.inl (by simpa [labOf] using hy)⟩
        · exact ⟨.inr (.inl t), Or.inl (by simpa [labOf] using hy)⟩
      · rw [← hcc] at hy
        obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
        refine ⟨E.colInv M₁ hp t₀ d, Or.inr ?_⟩
        rw [E.colOf_colInv M₁ hp t₀ ht₀' d]
        exact hd

end ExecInput

namespace ExecInput

variable {k m₀ : ℕ} {E : ExecInput n k m₀} {regs₀ : List ℝ} {hp : 1 ≤ E.p} {u : ℕ}
  {P : List (Fin k × Fin k)} {R : Rematch E.D} {cc : Fin E.C₁ → Chart n} {m : ℕ}
  {valK : Fin k → Fin m → ℝ} {Q : Fin m → ℝ} {regsI : List ℝ} {I : SecondDivInput E.p E.g}

/-- **A successful restart provides the facts of Section 2.2** (`SecondDivFacts`): the regime and
the sizes, the statistic `Q` with the separation of the designated pairs, the accuracy of the
rounded copies, the shortfalls and margins of the base labels, the values of the group banks,
and the physical pieces, which partition the parent labels with the bank. -/
theorem RestartFacts.toSecondDivFacts (ef : E.Facts V regs₀) (lf : E.LabelFacts V regs₀)
    (h2u : 2 * u ≤ E.X₀.C_set.card) (h : E.RestartFacts V regs₀ hp u P R cc m valK Q regsI I) :
    Nonempty (SecondDivFacts I (E.secondCharts R.M₁ cc) V regsI hp k m u E.D.S E.D.beta) := by
  have hpre := h.pre
  have hU₀ := ef.U_valid
  have hUI : chartSet regsI E.Uc = chartSet regs₀ E.Uc := hU₀.chartSet_of_isPrefix hpre
  have hlabI : ∀ ℓ, chartSet regsI (E.labelCh ℓ) = chartSet regs₀ (E.labelCh ℓ) := fun ℓ =>
    (lf.label_valid ℓ).chartSet_of_isPrefix hpre
  have hCsub : ∀ i ∈ E.X₀.C_set, i ∈ E.D.posB := fun i hi => ((ef.C_iff i).mp hi).1
  have hcard := card_cSet ef hp h.I_grp h.I_cGrp
  have hCk := ef.C_card_le
  have hu8 := h.u_gt
  have hk2 : 2 ≤ k := E.D.regime.two_le
  have hJ1 : 1 ≤ rounds_J k := one_le_rounds_J k
  have hunit : ∀ j, 0 < (V (E.X₀.buyer (E.pos j))).val (chartSet regs₀ E.Uc) := fun j =>
    ef.tot_pos _ (ef.posB_eq ▸ E.pos_mem j)
  have hnv : ∀ j S, nval V E.X₀ (chartSet regs₀ E.Uc) (E.pos j) S =
      (V (E.X₀.buyer (E.pos j))).val S / (V (E.X₀.buyer (E.pos j))).val (chartSet regs₀ E.Uc) :=
    fun j S => nval_of_mem (ef.posB_eq ▸ E.pos_mem j)
  have hbase : ∀ i j, evalReg regsI (I.baseR i j) = E.D.preVal (E.pos i) (R.M₁ (E.pos j)) +
      nval V E.X₀ (chartSet regs₀ E.Uc) (E.pos i)
        (chartSet regsI (cc (E.labelColor (R.M₁ (E.pos j))))) := fun i j => by
    rw [(h.base_reg i j).2, hnv]
  have hgam := E.D.regime.gam_pos
  -- the outgoing margin of a base label
  have hmarg : ∀ i (ℓ : Fin k), E.D.openE (E.pos i) ℓ →
      E.D.labelGroup ℓ ≠ E.D.group (E.pos i) →
      E.D.preVal (E.pos i) ℓ + nval V E.X₀ (chartSet regs₀ E.Uc) (E.pos i)
        (chartSet regsI (cc (E.labelColor ℓ))) ≤
        evalReg regsI (I.baseR i i) - (20 * gam k E.D.beta - 2 * eta k E.D.beta) := by
    intro i ℓ ho hg
    have hm := R.base_margin_gt (opt := 2 * E.p * lam k) (E.pos_mem i) ho hg
    rw [E.D.bankVal_pos (E.pos_mem i)] at hm
    have h1 := h.label_close (E.pos_mem i) ℓ
    have h2 := h.label_close (E.pos_mem i) (R.M₁ (E.pos i))
    rw [hbase]
    rw [abs_le] at h1 h2
    linarith
  -- the partition
  obtain ⟨hinv, hindisj, hincov⟩ := E.secondCharts_partition (regs := regsI) (B := E.X₀.readers)
    R.M₁ hp (fun ℓ => (lf.label_valid ℓ).of_isPrefix hpre)
    (fun ℓ ℓ' hne => by rw [hlabI, hlabI]; exact lf.label_disj ℓ ℓ' hne)
    (fun ℓ => by rw [hlabI, hUI]; exact lf.label_U ℓ) h.cc_valid h.cc_disj
    (by rw [hUI]; exact h.cc_cover)
  have hccU : ∀ d, chartSet regsI (cc d) ⊆ chartSet regs₀ E.Uc := fun d => by
    rw [← h.cc_cover]; exact Set.subset_iUnion (fun d => chartSet regsI (cc d)) d
  have hphys : ∀ i (ℓ : Fin k), (V (E.X₀.buyer (E.pos i))).val
      (chartSet regsI (E.labelCh ℓ ++ cc (E.labelColor ℓ))) =
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc) *
        (E.D.preVal (E.pos i) ℓ + (V (E.X₀.buyer (E.pos i))).val (chartSet regsI
          (cc (E.labelColor ℓ))) / (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)) := by
    intro i ℓ
    have hne := (hunit i).ne'
    rw [chartSet_append, (V _).val_union_disjoint
      (by rw [hlabI]; exact (lf.label_U ℓ).mono_right (hccU _)) (h.cc_valid _).measurableSet,
      lf.preVal_eq _ (E.pos_mem i), hlabI]
    field_simp
  refine ⟨{
    regime := E.D.regime
    p_le := E.p_le
    m_le := ?_
    C_card := by rw [hcard]; unfold s at hu8; omega
    u_gt := by rw [hcard]; exact hu8
    rawXR_lt := fun i j => (h.rawX_reg i j).1
    rawYR_lt := fun i j => (h.rawY_reg i j).1
    baseR_lt := fun i j => (h.base_reg i j).1
    betaR_lt := by rw [h.I_beta]; exact (ef.beta_reg.mono hpre).1
    beta_eq := by rw [h.I_beta]; exact (ef.beta_reg.mono hpre).2
    Q := Q
    val := fun j c => valK (E.pos j) c
    abs_Q_le := h.Q_le
    val_nonneg := fun j c => h.val_nonneg _ c
    val_sum := fun j => h.val_sum _ (E.pos_mem j)
    pairs := E.desigPairs hp P u h.P_len h.pairs_in hCsub
    pairs_in_C := fun t => ⟨(mem_cSet_iff ef h.I_grp h.I_cGrp _).mpr ?_,
      (mem_cSet_iff ef h.I_grp h.I_cGrp _).mpr ?_⟩
    q_sep := fun t => ?_
    rawX_close := fun i j => ?_
    rawY_close := fun i j => ?_
    rawX_close_desig := fun i hi j => ?_
    rawY_close_desig := fun i hi j => ?_
    openNull := fun i t => E.D.openE (E.pos i) (R.M₁ (E.nb t))
    baseNull := fun i t => E.D.preVal (E.pos i) (R.M₁ (E.nb t)) +
      (V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.labelColor (R.M₁ (E.nb t))))) /
        (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)
    open_self := fun i => by rw [h.I_open]; exact (ef.open_iff _ _).mp (R.M₁_open _)
    short := fun i j hij hg => ?_
    margin := fun i j hij hg => ?_
    marginNull := fun i t hot => ?_
    zB := fun i t => (V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.bankColor t))) /
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)
    zB_close := fun i t => by rw [← hnv]; exact h.bank_close (E.pos_mem i) t
    B := E.X₀.readers
    pb := fun i => E.X₀.buyer (E.pos i)
    unit := fun i => (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)
    unit_pos := hunit
    in_valid := hinv
    in_disjoint := hindisj
    in_cover := hincov
    phys_base := fun i j => by rw [(h.base_reg i j).2]; exact hphys i _
    phys_copyX := fun i j => by
      rw [(h.rawX_reg i j).2]; have := (hunit i).ne'; field_simp; rfl
    phys_copyY := fun i j => by
      rw [(h.rawY_reg i j).2]; have := (hunit i).ne'; field_simp; rfl
    phys_null := fun i t => hphys i _
    phys_bank := fun i t => by have := (hunit i).ne'; field_simp; rfl }⟩
  · -- m ≤ 64 k² J
    have h1 := h.m_le
    have hm₀ := ef.m₀_le
    have hu : u ≤ k := by omega
    have h2 : 4 * k * rounds_J k * (5 * u) ≤ 20 * (k ^ 2 * rounds_J k) := by
      calc 4 * k * rounds_J k * (5 * u) ≤ 4 * k * rounds_J k * (5 * k) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 20 * (k ^ 2 * rounds_J k) := by ring
    have h3 : 4 ≤ k ^ 2 * rounds_J k := by
      have : 4 ≤ k ^ 2 := by nlinarith
      calc 4 ≤ k ^ 2 := this
        _ = k ^ 2 * 1 := by ring
        _ ≤ k ^ 2 * rounds_J k := Nat.mul_le_mul_left _ hJ1
    have e : 64 * k ^ 2 * rounds_J k = 64 * (k ^ 2 * rounds_J k) := by ring
    rw [e]
    omega
  · rw [E.pos_pa]
    exact h.pairs_in.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.get_mem P _)))
  · rw [E.pos_pb]
    exact h.pairs_in.2 _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem P _)))
  · have := h.q_sep (P.get (Fin.cast h.P_len.symm t)) (List.get_mem P _)
    show _ ≤ |qScore Q (fun c => valK (E.pos ((E.desigPairs hp P u h.P_len h.pairs_in hCsub).pa t)) c) -
      qScore Q (fun c => valK (E.pos ((E.desigPairs hp P u h.P_len h.pairs_in hCsub).pb t)) c)|
    rw [E.pos_pa, E.pos_pb]
    exact this
  · have h1 := h.acc_opt (E.pos i) (E.pos_mem i) .X j
    rw [(h.rawX_reg i j).2, ← hnv]
    exact h1
  · have h1 := h.acc_opt (E.pos i) (E.pos_mem i) .Y j
    rw [(h.rawY_reg i j).2, ← hnv]
    exact h1
  · have h1 := h.acc_desig (E.pos i) (E.pos_mem_endpoints_of_isDesig hp h.P_len h.pairs_in hCsub hi)
      .X j
    rw [(h.rawX_reg i j).2, ← hnv]
    exact h1
  · have h1 := h.acc_desig (E.pos i) (E.pos_mem_endpoints_of_isDesig hp h.P_len h.pairs_in hCsub hi)
      .Y j
    rw [(h.rawY_reg i j).2, ← hnv]
    exact h1
  · -- the shortfall inside a positive group
    have ho : E.D.openE (E.pos i) (R.M₁ (E.pos j)) :=
      (ef.open_iff _ _).mpr (by rw [h.I_open] at hij; exact hij)
    have hgrp : E.D.labelGroup (R.M₁ (E.pos j)) = E.D.group (E.pos i) := by
      rw [R.labelGroup_M₁]
      rw [h.I_grp] at hg
      exact (E.grpIdx_eq_iff).mp hg
    have hfav := R.base_favorite_in_group (opt := 2 * E.p * lam k) (E.pos_mem i) ho hgrp
    have h1 := h.label_close (E.pos_mem i) (R.M₁ (E.pos j))
    have h2 := h.label_close (E.pos_mem i) (R.M₁ (E.pos i))
    rw [hbase, hbase]
    rw [abs_le] at h1 h2
    linarith
  · -- the margin against another group
    have ho : E.D.openE (E.pos i) (R.M₁ (E.pos j)) :=
      (ef.open_iff _ _).mpr (by rw [h.I_open] at hij; exact hij)
    have hgrp : E.D.labelGroup (R.M₁ (E.pos j)) ≠ E.D.group (E.pos i) := by
      rw [R.labelGroup_M₁]
      rw [h.I_grp] at hg
      exact fun h' => hg ((E.grpIdx_eq_iff).mpr h')
    rw [hbase]
    exact hmarg i _ ho hgrp
  · -- the margin against a null label
    have hgrp : E.D.labelGroup (R.M₁ (E.nb t)) ≠ E.D.group (E.pos i) := by
      rw [R.null_fixed _ (E.nb_not_mem t), DivisionInput.labelGroup, Equiv.symm_apply_apply,
        DivisionInput.group_pos _ (E.pos_mem i)]
      simp [sepGroup, E.nb_not_mem t]
    have := hmarg i _ hot hgrp
    rw [hnv] at this
    exact this

end ExecInput

namespace ExecInput

variable {k m₀ : ℕ} {E : ExecInput n k m₀} {regs₀ : List ℝ}

/-- **The outcome of a restart success** (Section 2.2): with the facts of the division and of its
labels, a restart success with `u` designated pairs satisfies `SecondDivPost` for the facts
`SecondDivFacts` that the restart provides. So the new labels and the child banks partition the
parent labels with the bank, every positive buyer is covered across groups and has pre-grant
shortfall at most `τ_{|G|}` in units of her child bank, and `C` receives a valid prescribed plan
whose two sides each hold more than `3u/8` buyers of `C`. -/
theorem RestartPost.secondDivPost (ef : E.Facts V regs₀) (lf : E.LabelFacts V regs₀)
    {I : SecondDivInput E.p E.g} {Ch : SecondDivCharts n E.p E.q E.g} {out : SecondDivOut E.p}
    {u : ℕ} {regs' : List ℝ} (h2u : 2 * u ≤ E.X₀.C_set.card)
    (h : E.RestartPost V regs₀ I Ch out u regs') :
    ∃ (hp : 1 ≤ E.p) (m : ℕ) (regsI : List ℝ)
      (F : SecondDivFacts I Ch V regsI hp k m u E.D.S E.D.beta), SecondDivPost F out regs' := by
  obtain ⟨hp, P, R, cc, m, valK, Q, regsI, hf, rfl, hpI, hout⟩ := h
  obtain ⟨F⟩ := hf.toSecondDivFacts ef lf h2u
  exact ⟨hp, m, regsI, F, post_of_outcome F hpI hout⟩

end ExecInput

/-! ## The outcome of a first-attempt success -/

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- The bundle of label `ℓ` after a first-attempt success: its current content followed by its
rounded base grant. -/
def firstLabel (cc : Fin (k + E.g) → Chart n) (ℓ : Fin k) : Chart n :=
  E.labelCh ℓ ++ cc (Fin.castAdd E.g ℓ)

/-- The child bank of group `t` after a first-attempt success. -/
def firstBank (cc : Fin (k + E.g) → Chart n) (t : Fin E.g) : Chart n := cc (Fin.natAdd k t)

/-- The number of positive buyers in the group of buyer `i`. -/
def grpSize (i : Fin k) : ℕ := (E.D.posB.filter fun i' => E.D.grp₀ i' = E.D.grp₀ i).card

/-- **What a first-attempt success provides** (line 165). The label bundles and the child banks
are valid charts that partition the parent labels together with the bank. Every positive buyer
`i` values her child bank positively, her shortfall against an open label of her group is at most
`τ_{|G|}` times her value of her child bank, and against an open label of another group (or a
null label) her margin exceeds `18 γ v_i(U)` and covers every child bank. -/
structure FirstOutput (V : Fin n → CakeValuation) (regs₀ : List ℝ) (M₁ : Equiv.Perm (Fin k))
    (cc : Fin (k + E.g) → Chart n) (regs' : List ℝ) : Prop where
  label_valid : ∀ ℓ, ChartValid regs' V E.X₀.readers (E.firstLabel cc ℓ)
  bank_valid : ∀ t, ChartValid regs' V E.X₀.readers (E.firstBank cc t)
  label_disj : ∀ ℓ ℓ', ℓ ≠ ℓ' →
    Disjoint (chartSet regs' (E.firstLabel cc ℓ)) (chartSet regs' (E.firstLabel cc ℓ'))
  bank_disj : ∀ t t', t ≠ t' →
    Disjoint (chartSet regs' (E.firstBank cc t)) (chartSet regs' (E.firstBank cc t'))
  label_bank_disj : ∀ ℓ t,
    Disjoint (chartSet regs' (E.firstLabel cc ℓ)) (chartSet regs' (E.firstBank cc t))
  cover : (⋃ ℓ, chartSet regs' (E.firstLabel cc ℓ)) ∪ (⋃ t, chartSet regs' (E.firstBank cc t)) =
    (⋃ ℓ, chartSet regs₀ (E.labelCh ℓ)) ∪ chartSet regs₀ E.Uc
  bank_pos : ∀ i ∈ E.D.posB,
    0 < (V (E.X₀.buyer i)).val (chartSet regs' (E.firstBank cc (E.grpIdx i)))
  within_short : ∀ i ∈ E.D.posB, ∀ ℓ, E.D.openE i ℓ → E.D.labelGroup ℓ = E.D.group i →
    (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc ℓ)) -
      (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc (M₁ i))) ≤
      tau (E.grpSize i) * (V (E.X₀.buyer i)).val (chartSet regs' (E.firstBank cc (E.grpIdx i)))
  cross_margin : ∀ i ∈ E.D.posB, ∀ ℓ, E.D.openE i ℓ → E.D.labelGroup ℓ ≠ E.D.group i →
    (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc ℓ)) <
      (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc (M₁ i))) -
        18 * gam k E.D.beta * (V (E.X₀.buyer i)).val (chartSet regs₀ E.Uc)
  cross_cover : ∀ i ∈ E.D.posB, ∀ ℓ, E.D.openE i ℓ → E.D.labelGroup ℓ ≠ E.D.group i → ∀ t,
    (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc ℓ)) +
      (V (E.X₀.buyer i)).val (chartSet regs' (E.firstBank cc t)) <
      (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc (M₁ i)))

variable {E} {regs₀ : List ℝ}

theorem grpSize_pos {i : Fin k} (hi : i ∈ E.D.posB) : 1 ≤ E.grpSize i :=
  Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem grpSize_le (i : Fin k) : E.grpSize i ≤ k :=
  (Finset.card_le_univ _).trans (by simp)

/-- **The outcome of a first-attempt success.** -/
theorem FirstPost.output (ef : E.Facts V regs₀) (lf : E.LabelFacts V regs₀)
    {M₁ : Equiv.Perm (Fin k)} {cc : Fin (k + E.g) → Chart n} {regs' : List ℝ}
    (hpre : regs₀ <+: regs') (h : E.FirstPost V regs₀ M₁ cc regs') :
    E.FirstOutput V regs₀ M₁ cc regs' := by
  obtain ⟨R, hRM, hv, hd, hc, hacc, -⟩ := h
  subst hRM
  have hreg := E.D.regime
  have hlab : ∀ ℓ, chartSet regs' (E.labelCh ℓ) = chartSet regs₀ (E.labelCh ℓ) := fun ℓ =>
    (lf.label_valid ℓ).chartSet_of_isPrefix hpre
  have hccU : ∀ d, chartSet regs' (cc d) ⊆ chartSet regs₀ E.Uc := fun d => by
    rw [← hc]; exact Set.subset_iUnion (fun d => chartSet regs' (cc d)) d
  have hlU : ∀ ℓ d, Disjoint (chartSet regs' (E.labelCh ℓ)) (chartSet regs' (cc d)) := fun ℓ d => by
    rw [hlab]; exact (lf.label_U ℓ).mono_right (hccU d)
  have hcastne : ∀ (ℓ : Fin k) (t : Fin E.g), Fin.castAdd E.g ℓ ≠ Fin.natAdd k t := by
    intro ℓ t h
    have := congrArg Fin.val h
    simp at this
    omega
  -- the values for a positive buyer
  have hval : ∀ i ∈ E.D.posB, ∀ ℓ,
      (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc ℓ)) =
        (V (E.X₀.buyer i)).val (chartSet regs₀ E.Uc) * (E.D.preVal i ℓ +
          nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regs' (cc (Fin.castAdd E.g ℓ)))) := by
    intro i hi ℓ
    have hne := (ef.tot_pos i (ef.posB_eq ▸ hi)).ne'
    unfold firstLabel
    rw [chartSet_append, (V _).val_union_disjoint (hlU ℓ _) (hv _).measurableSet,
      lf.preVal_eq i hi, hlab, nval_of_mem (ef.posB_eq ▸ hi)]
    field_simp
  have hclose : ∀ i ∈ E.D.posB, ∀ ℓ, |E.D.preVal i ℓ +
      nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regs' (cc (Fin.castAdd E.g ℓ))) -
        R.baseVal 0 i ℓ| ≤ eta k E.D.beta := by
    intro i hi ℓ
    have h1 := hacc i hi (Fin.castAdd E.g ℓ)
    simp only [baseFrac_label] at h1
    have h2 : R.baseVal 0 i ℓ = E.D.preVal i ℓ + ∑ a, R.labelFrac 0 ℓ a * E.D.cellVal i a := rfl
    rw [h2]
    convert h1 using 2
    ring
  have hbank : ∀ i ∈ E.D.posB, ∀ t, |nval V E.X₀ (chartSet regs₀ E.Uc) i
      (chartSet regs' (E.firstBank cc t)) - gam k E.D.beta| ≤ eta k E.D.beta := by
    intro i hi t
    have h1 := hacc i hi (Fin.natAdd k t)
    simp only [baseFrac_bank, ← Finset.mul_sum, E.D.cellVal_sum i hi, mul_one] at h1
    exact h1
  have hbankv : ∀ i ∈ E.D.posB, ∀ t, (V (E.X₀.buyer i)).val (chartSet regs' (E.firstBank cc t)) =
      (V (E.X₀.buyer i)).val (chartSet regs₀ E.Uc) *
        nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regs' (E.firstBank cc t)) := by
    intro i hi t
    have hne := (ef.tot_pos i (ef.posB_eq ▸ hi)).ne'
    rw [nval_of_mem (ef.posB_eq ▸ hi)]
    field_simp
  -- the outgoing margin
  have hmarg : ∀ i ∈ E.D.posB, ∀ ℓ, E.D.openE i ℓ → E.D.labelGroup ℓ ≠ E.D.group i →
      (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc ℓ)) <
        (V (E.X₀.buyer i)).val (chartSet regs' (E.firstLabel cc (R.M₁ i))) -
          18 * gam k E.D.beta * (V (E.X₀.buyer i)).val (chartSet regs₀ E.Uc) := by
    intro i hi ℓ ho hg
    have hu := ef.tot_pos i (ef.posB_eq ▸ hi)
    have hm := R.base_margin_gt (opt := 0) hi ho hg
    rw [E.D.bankVal_pos hi] at hm
    have h1 := hclose i hi ℓ
    have h2 := hclose i hi (R.M₁ i)
    rw [abs_le] at h1 h2
    have hη := hreg.eta_lt_gam
    rw [hval i hi, hval i hi]
    have : E.D.preVal i ℓ + nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regs' (cc (Fin.castAdd E.g ℓ)))
        < E.D.preVal i (R.M₁ i) + nval V E.X₀ (chartSet regs₀ E.Uc) i
          (chartSet regs' (cc (Fin.castAdd E.g (R.M₁ i)))) - 18 * gam k E.D.beta := by linarith
    nlinarith
  refine ⟨fun ℓ => ?_, fun t => hv _, fun ℓ ℓ' hne => ?_, fun t t' hne => ?_, fun ℓ t => ?_, ?_,
    fun i hi => ?_, fun i hi ℓ ho hg => ?_, hmarg, fun i hi ℓ ho hg t => ?_⟩
  · exact ((lf.label_valid ℓ).of_isPrefix hpre).append (hv _) (hlU ℓ _)
  · unfold firstLabel
    rw [chartSet_append, chartSet_append]
    refine Disjoint.union_left (Disjoint.union_right ?_ (hlU ℓ _))
      (Disjoint.union_right (hlU ℓ' _).symm (hd _ _ fun h => hne (Fin.castAdd_injective _ _ h)))
    rw [hlab, hlab]; exact lf.label_disj ℓ ℓ' hne
  · exact hd _ _ fun h => hne (Fin.natAdd_injective _ _ h)
  · unfold firstLabel firstBank
    rw [chartSet_append]
    exact Disjoint.union_left (hlU ℓ _) (hd _ _ (hcastne ℓ t))
  · ext y
    simp only [firstLabel, firstBank, chartSet_append, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ((⟨ℓ, hy | hy⟩) | ⟨t, hy⟩)
      · left; exact ⟨ℓ, by rwa [hlab] at hy⟩
      · right; exact hccU _ hy
      · right; exact hccU _ hy
    · rintro (⟨ℓ, hy⟩ | hy)
      · left; exact ⟨ℓ, Or.inl (by rwa [hlab])⟩
      · rw [← hc] at hy
        obtain ⟨d, hd'⟩ := Set.mem_iUnion.mp hy
        induction d using Fin.addCases with
        | left ℓ => exact Or.inl ⟨ℓ, Or.inr hd'⟩
        | right t => exact Or.inr ⟨t, hd'⟩
  · have hu := ef.tot_pos i (ef.posB_eq ▸ hi)
    have h1 := hbank i hi (E.grpIdx i)
    rw [abs_le] at h1
    rw [hbankv i hi]
    have := hreg.gam_sub_eta_pos
    have : 0 < nval V E.X₀ (chartSet regs₀ E.Uc) i
        (chartSet regs' (E.firstBank cc (E.grpIdx i))) := by linarith
    positivity
  · -- the shortfall inside the group
    have hu := ef.tot_pos i (ef.posB_eq ▸ hi)
    have hfav := R.base_favorite_in_group (opt := 0) hi ho hg
    have h1 := hclose i hi ℓ
    have h2 := hclose i hi (R.M₁ i)
    have h3 := hbank i hi (E.grpIdx i)
    rw [abs_le] at h1 h2 h3
    have htau := tau_anti (grpSize_pos hi) (grpSize_le (E := E) i)
    have h2η := hreg.two_eta_le_tau_mul
    have hτ0 : 0 ≤ tau k := (tau_pos hreg.one_le).le
    have hge := hreg.gam_sub_eta_pos
    rw [hval i hi, hval i hi, hbankv i hi]
    have hdiff : E.D.preVal i ℓ + nval V E.X₀ (chartSet regs₀ E.Uc) i
          (chartSet regs' (cc (Fin.castAdd E.g ℓ))) -
        (E.D.preVal i (R.M₁ i) + nval V E.X₀ (chartSet regs₀ E.Uc) i
          (chartSet regs' (cc (Fin.castAdd E.g (R.M₁ i))))) ≤
        tau (E.grpSize i) * nval V E.X₀ (chartSet regs₀ E.Uc) i
          (chartSet regs' (E.firstBank cc (E.grpIdx i))) := by
      have hb : gam k E.D.beta - eta k E.D.beta ≤ nval V E.X₀ (chartSet regs₀ E.Uc) i
          (chartSet regs' (E.firstBank cc (E.grpIdx i))) := by linarith
      calc _ ≤ 2 * eta k E.D.beta := by linarith
        _ ≤ tau k * (gam k E.D.beta - eta k E.D.beta) := h2η
        _ ≤ tau (E.grpSize i) * (gam k E.D.beta - eta k E.D.beta) :=
          mul_le_mul_of_nonneg_right htau hge.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (tau_pos (grpSize_pos hi)).le
    nlinarith
  · -- the margin covers every child bank
    have hu := ef.tot_pos i (ef.posB_eq ▸ hi)
    have hm := hmarg i hi ℓ ho hg
    have h3 := hbank i hi t
    rw [abs_le] at h3
    have h18 := hreg.eighteen_gam_bounds.1
    rw [hbankv i hi]
    have : nval V E.X₀ (chartSet regs₀ E.Uc) i (chartSet regs' (E.firstBank cc t)) <
        18 * gam k E.D.beta := by linarith
    nlinarith

end ExecInput

/-! ## Explicit bounds -/

/-- `J = rounds_J k ≤ 93000310 log(2k)` for `k ≥ 2` (the proof of `rounds_J_le_log`, with its
constant). -/
theorem rounds_J_le_log_explicit {k : ℕ} (hk : 2 ≤ k) :
    (rounds_J k : ℝ) ≤ 93000310 * Real.log (2 * (k : ℝ)) := by
  have hP1 : 1 < P_scale k := by unfold P_scale L_const; omega
  have hpred := Nat.pow_pred_clog_lt_self 2 hP1
  rw [Nat.pred_eq_sub_one] at hpred
  have hlt := lt_of_lt_of_le hpred (P_scale_le_two_k_pow hk)
  rw [rounds_J_eq]
  generalize Nat.clog 2 (P_scale k) = c at hlt ⊢
  have hk2 : (4 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hltR : (2 : ℝ) ^ (c - 1) < (2 * (k : ℝ)) ^ 15 := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog4 : Real.log 4 ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) hk2
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hL1 : 1 < Real.log (2 * (k : ℝ)) := by linarith
  have hc1 : (c : ℝ) ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
    have : c ≤ (c - 1) + 1 := by omega
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : ((c - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((c - 1 : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hc0
  push_cast at hlog
  clear hlt hltR
  have hcpred : ((c - 1 : ℕ) : ℝ) < 30 * Real.log (2 * (k : ℝ)) := by linarith
  push_cast
  linarith

/-- The linear bound `J ≤ c_J (k + 1)`. -/
def c_J : ℕ := 600002000000000

theorem rounds_J_le_lin (k : ℕ) : rounds_J k ≤ c_J * (k + 1) := by
  have hc : Nat.clog 2 (P_scale k) ≤ P_scale k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hP : P_scale k ≤ 200000000 * (k + 1) := by unfold P_scale L_const; omega
  rw [rounds_J_eq]
  calc 3000010 * Nat.clog 2 (P_scale k) ≤ 3000010 * P_scale k := Nat.mul_le_mul_left _ hc
    _ ≤ 3000010 * (200000000 * (k + 1)) := Nat.mul_le_mul_left _ hP
    _ = c_J * (k + 1) := by unfold c_J; ring

/-- The constant of the query bounds. -/
def C_round_q : ℕ := 160 * 93000310

/-- The constant of the bound on the intervals of the output charts. -/
def C_seg : ℕ := 36 * c_J

namespace ExecInput

variable {k m₀ : ℕ} (E : ExecInput n k m₀)

/-- **The queries of a first-attempt success**: at most `C_round_q k² (s + 1) log(2k)`. -/
theorem costExec_first_le (hk : 2 ≤ k) (M₁ : Equiv.Perm (Fin k)) (cc : Fin (k + E.g) → Chart n) :
    (E.costExec (.firstAttemptSuccess M₁ cc) : ℝ) ≤
      C_round_q * k ^ 2 * (E.s + 1) * Real.log (2 * (k : ℝ)) := by
  have hJ := rounds_J_le_log_explicit hk
  have h0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ((E.s : ℝ) + 1) := by positivity
  show ((9 * unitQ k * (E.s + 1) : ℕ) : ℝ) ≤ _
  unfold unitQ C_round_q
  push_cast
  have : (144 : ℝ) * (k : ℝ) ^ 2 * ((E.s : ℝ) + 1) * (rounds_J k : ℝ) ≤
      144 * (k : ℝ) ^ 2 * ((E.s : ℝ) + 1) * (93000310 * Real.log (2 * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hJ (by positivity)
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (k : ℝ) by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)]

/-- **The queries of a restart success** with `u` designated pairs: at most
`C_round_q k² u log(2k)`, summing the geometric budgets `2 u_r` over the restarts. -/
theorem costExec_restart_le (hk : 2 ≤ k) (I : SecondDivInput E.p E.g)
    (Ch : SecondDivCharts n E.p E.q E.g) (out : SecondDivOut E.p) (u : ℕ) :
    (E.costExec (.restartSuccess I Ch out u) : ℝ) ≤
      C_round_q * k ^ 2 * u * Real.log (2 * (k : ℝ)) := by
  have hJ := rounds_J_le_log_explicit hk
  show ((10 * unitQ k * u : ℕ) : ℝ) ≤ _
  unfold unitQ C_round_q
  push_cast
  have : (160 : ℝ) * (k : ℝ) ^ 2 * (u : ℝ) * (rounds_J k : ℝ) ≤
      160 * (k : ℝ) ^ 2 * (u : ℝ) * (93000310 * Real.log (2 * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hJ (by positivity)
  nlinarith

/-- The size parameter of the operation bound. -/
def opsSize : ℕ := E.Uc.length + Mmax k m₀ + E.Lmax + k ^ 3 * rounds_J k + k + 1

/-- The constant of the operation bound in terms of `opsSize`. -/
def C_ops : ℕ := 3 * C_att_a

theorem opsExec_le_size (hk : 2 ≤ k) : E.opsExec ≤ C_ops * E.opsSize ^ 10 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = E.opsSize := ⟨_, rfl⟩
  rw [← hBdef]
  have hBexp : B = E.Uc.length + Mmax k m₀ + E.Lmax + k ^ 3 * rounds_J k + k + 1 := hBdef
  obtain ⟨J, hJdef⟩ : ∃ J, J = rounds_J k := ⟨_, rfl⟩
  rw [← hJdef] at hBexp
  have hJ1 : 1 ≤ J := hJdef ▸ one_le_rounds_J k
  have hk1 : 1 ≤ k := by omega
  have hB1 : 1 ≤ B := by omega
  have hkB : k + 1 ≤ B := by omega
  have hUB : E.Uc.length ≤ B := by omega
  have hMB : Mmax k m₀ ≤ B := by omega
  have hLB : E.Lmax ≤ B := by omega
  have hk3B : k ^ 3 * J ≤ B := by omega
  have hm₀M : m₀ ≤ Mmax k m₀ := by unfold Mmax; omega
  have hL₀L : E.L₀ ≤ E.Lmax := by unfold Lmax; omega
  have hm₀B : m₀ ≤ B := by unfold Mmax at hMB; omega
  have hL₀B : E.L₀ ≤ B := by unfold Lmax at hLB; omega
  have hk2J : k ^ 2 * J ≤ B := by
    have : k ^ 2 * J ≤ k ^ 3 * J :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk1 (by norm_num))
    omega
  have hpB : E.p ≤ B := by have := E.p_le; omega
  have hgk : E.g ≤ k := E.D.numGroups_le
  have hC₁B : E.C₁ ≤ 4 * B := by have := E.p_le; unfold C₁; omega
  have hpow : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b h => Nat.pow_le_pow_right hB1 h
  have hB2 : B * B = B ^ 2 := by ring
  -- the base grants
  have hbase : baseOps k m₀ ≤ 40 * B ^ 4 := by
    have e1 : k * (k * (m₀ * 1 + m₀ + 1)) ≤ 3 * B ^ 4 := by
      calc k * (k * (m₀ * 1 + m₀ + 1)) ≤ B * (B * (3 * B)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
        _ = 3 * B ^ 3 := by ring
        _ ≤ 3 * B ^ 4 := Nat.mul_le_mul_left _ (hpow 3 4 (by norm_num))
    have e2 : matchCreditsOps k ≤ 5 * B ^ 4 :=
      (matchCreditsOps_le k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkB 4))
    have e3 : k * (m₀ * 2) ≤ 2 * B ^ 4 := by
      calc k * (m₀ * 2) ≤ B * (B * 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * B ^ 2 := by ring
        _ ≤ 2 * B ^ 4 := Nat.mul_le_mul_left _ (hpow 2 4 (by norm_num))
    have e4 : B ≤ B ^ 4 := by simpa using hpow 1 4 (by norm_num)
    have e5 : 1 ≤ B ^ 4 := by simpa using hpow 0 4 (by norm_num)
    unfold baseOps
    omega
  -- one restart up to its attempt
  have hstep : E.Ostep ≤ (C_att_a + 50200) * B ^ 9 := by
    have e1 : 20 * (Mmax k m₀ + 1) ^ 2 * (k + 1) ^ 3 ≤ 80 * B ^ 9 := by
      calc 20 * (Mmax k m₀ + 1) ^ 2 * (k + 1) ^ 3 ≤ 20 * (2 * B) ^ 2 * B ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
              (Nat.pow_le_pow_left hkB 3)
        _ = 80 * B ^ 5 := by ring
        _ ≤ 80 * B ^ 9 := Nat.mul_le_mul_left _ (hpow 5 9 (by norm_num))
    have e2 : 11 * (k * Mmax k m₀ + k ^ 2 + Mmax k m₀ + 1) ≤ 44 * B ^ 9 := by
      have h1 : k * Mmax k m₀ ≤ B ^ 2 := by rw [← hB2]; exact Nat.mul_le_mul (by omega) hMB
      have h2 : k ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : B ^ 2 ≤ B ^ 9 := hpow 2 9 (by norm_num)
      have h4 : B ≤ B ^ 9 := by simpa using hpow 1 9 (by norm_num)
      have h5 : 1 ≤ B ^ 9 := by simpa using hpow 0 9 (by norm_num)
      omega
    have e3 : 1 + (2 * Nat.log 2 D_exp + 1) + 1 + 1 ≤ 50004 * B ^ 9 := by
      have h := Nat.log_le_self 2 D_exp
      have h5 : 1 ≤ B ^ 9 := by simpa using hpow 0 9 (by norm_num)
      unfold D_exp at h ⊢
      omega
    have e4 : baseOps k m₀ ≤ 40 * B ^ 9 := hbase.trans (Nat.mul_le_mul_left _ (hpow 4 9 (by norm_num)))
    have e5 : C_att_a * (E.Uc.length + Mmax k m₀ + E.Lmax + k ^ 3 * J + 1) ^ 9 ≤ C_att_a * B ^ 9 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 9)
    have h5 : 1 ≤ B ^ 9 := by simpa using hpow 0 9 (by norm_num)
    have e6 : (C_att_a + 50200) * B ^ 9 = C_att_a * B ^ 9 + 50200 * B ^ 9 := by ring
    unfold Ostep
    rw [← hJdef]
    omega
  -- the end of a successful restart
  have hfin : E.Ofin ≤ 104 * B ^ 9 := by
    have hS : E.Lmax + J * (16 * k ^ 2) ≤ 17 * B := by
      have : J * (16 * k ^ 2) = 16 * (k ^ 2 * J) := by ring
      omega
    have e1 : E.p * (E.Uc.length + 1) ≤ 2 * B ^ 2 := by
      calc E.p * (E.Uc.length + 1) ≤ B * (2 * B) := Nat.mul_le_mul hpB (by omega)
        _ = 2 * B ^ 2 := by ring
    have e2 : E.p * (E.C₁ * (E.Lmax + J * (16 * k ^ 2) + 1 + 1)) ≤ 76 * B ^ 3 := by
      calc E.p * (E.C₁ * (E.Lmax + J * (16 * k ^ 2) + 1 + 1)) ≤ B * (4 * B * (19 * B)) :=
            Nat.mul_le_mul hpB (Nat.mul_le_mul hC₁B (by omega))
        _ = 76 * B ^ 3 := by ring
    have e3 : E.p * (E.p * 1) ≤ B ^ 2 := by rw [← hB2]; exact Nat.mul_le_mul hpB (by omega)
    have e4 : C_sec2 * (k + 1) ^ 5 ≤ 25 * B ^ 5 := by
      unfold C_sec2; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkB 5)
    have h2 : B ^ 2 ≤ B ^ 9 := hpow 2 9 (by norm_num)
    have h3 : B ^ 3 ≤ B ^ 9 := hpow 3 9 (by norm_num)
    have h5 : B ^ 5 ≤ B ^ 9 := hpow 5 9 (by norm_num)
    unfold Ofin readOps
    rw [← hJdef]
    omega
  -- the first attempt
  have hatt : attemptOpsBound k (k + E.g) E.Uc.length m₀ E.L₀ (blockB E.X₀ E.w₀ (k + E.g)) J ≤
      C_att_a * B ^ 9 := by
    refine (attemptOpsBound_le hk1 hJ1 (C := k + E.g) (by omega)
      (blockB_le_sq (min_le_right _ _) (by omega))).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 9)
  have hloop : E.opsLoop k ≤ (C_att_a + 50304) * B ^ 10 := by
    unfold opsLoop
    have h1 : k * E.Ostep ≤ B * ((C_att_a + 50200) * B ^ 9) := Nat.mul_le_mul (by omega) hstep
    have e1 : B * ((C_att_a + 50200) * B ^ 9) = (C_att_a + 50200) * B ^ 10 := by ring
    have h2 : 104 * B ^ 9 ≤ 104 * B ^ 10 := Nat.mul_le_mul_left _ (hpow 9 10 (by norm_num))
    have e2 : (C_att_a + 50304) * B ^ 10 = (C_att_a + 50200) * B ^ 10 + 104 * B ^ 10 := by ring
    omega
  have h9 : B ^ 9 ≤ B ^ 10 := hpow 9 10 (by norm_num)
  have h4 : B ^ 4 ≤ B ^ 10 := hpow 4 10 (by norm_num)
  have h0 : 1 ≤ B ^ 10 := by simpa using hpow 0 10 (by norm_num)
  have hC : C_att_a * B ^ 9 ≤ C_att_a * B ^ 10 := Nat.mul_le_mul_left _ h9
  have e : C_ops * B ^ 10 = C_att_a * B ^ 10 + C_att_a * B ^ 10 + C_att_a * B ^ 10 := by
    unfold C_ops; ring
  have hCa : 50400 ≤ C_att_a := by unfold C_att_a; norm_num
  have hCa' : 50400 * B ^ 10 ≤ C_att_a * B ^ 10 := Nat.mul_le_mul_right _ hCa
  have e2 : (C_att_a + 50304) * B ^ 10 = C_att_a * B ^ 10 + 50304 * B ^ 10 := by ring
  unfold opsExec
  rw [← hJdef]
  omega

/-- The constant of the polynomial operation bound. -/
def C_round_a : ℕ := C_ops * (41 * c_J + 7) ^ 10

/-- The degree of the polynomial operation bound. -/
def d_round : ℕ := 40

/-- **The operations of a division** are polynomial: at most
`C_round_a (k + |U| + L₀ + 1)^40`, where `L₀` is the number of intervals of the `m₀ ≤ 4` initial
cells. -/
theorem opsExec_le (hk : 2 ≤ k) (hm₀ : m₀ ≤ 4) :
    E.opsExec ≤ C_round_a * (k + E.Uc.length + E.L₀ + 1) ^ d_round := by
  set Y := k + E.Uc.length + E.L₀ + 1 with hYdef
  have hY1 : 1 ≤ Y := by omega
  have hpow : ∀ a b : ℕ, a ≤ b → Y ^ a ≤ Y ^ b := fun a b h => Nat.pow_le_pow_right hY1 h
  have hJ := rounds_J_le_lin k
  have hJY : rounds_J k ≤ c_J * Y := hJ.trans (Nat.mul_le_mul_left _ (by omega))
  have hk2 : k ^ 2 * rounds_J k ≤ c_J * Y ^ 3 := by
    calc k ^ 2 * rounds_J k ≤ Y ^ 2 * (c_J * Y) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hJY
      _ = c_J * Y ^ 3 := by ring
  have hk3 : k ^ 3 * rounds_J k ≤ c_J * Y ^ 4 := by
    calc k ^ 3 * rounds_J k ≤ Y ^ 3 * (c_J * Y) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) hJY
      _ = c_J * Y ^ 4 := by ring
  have hsize : E.opsSize ≤ (41 * c_J + 7) * Y ^ 4 := by
    have h3 : c_J * Y ^ 3 ≤ c_J * Y ^ 4 := Nat.mul_le_mul_left _ (hpow 3 4 (by norm_num))
    have h1 : Y ≤ Y ^ 4 := by simpa using hpow 1 4 (by norm_num)
    have h0 : 1 ≤ Y ^ 4 := by simpa using hpow 0 4 (by norm_num)
    have e : (41 * c_J + 7) * Y ^ 4 = 41 * (c_J * Y ^ 4) + 7 * Y ^ 4 := by ring
    have e2 : 20 * k ^ 2 * rounds_J k = 20 * (k ^ 2 * rounds_J k) := by ring
    unfold opsSize Mmax Lmax
    rw [e2]
    omega
  calc E.opsExec ≤ C_ops * E.opsSize ^ 10 := E.opsExec_le_size hk
    _ ≤ C_ops * ((41 * c_J + 7) * Y ^ 4) ^ 10 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 10)
    _ = C_round_a * Y ^ d_round := by rw [mul_pow, ← pow_mul, ← mul_assoc]; rfl

/-- The color charts of a first-attempt success have at most `L₀ + C_seg (k + 1)³` intervals. -/
theorem first_chart_len_le {regs₀ : List ℝ} {M₁ : Equiv.Perm (Fin k)} {cc : Fin (k + E.g) → Chart n}
    {regs' : List ℝ} (h : E.FirstPost V regs₀ M₁ cc regs') (d : Fin (k + E.g)) :
    (cc d).length ≤ E.L₀ + C_seg * (k + 1) ^ 3 := by
  obtain ⟨-, -, -, -, -, -, hlen⟩ := h
  have hgk : E.g ≤ k := E.D.numGroups_le
  have hB := blockB_le_sq (X := E.X₀) (w := E.w₀) (C := k + E.g) (min_le_right _ _) (by omega)
  have h1 := Nat.mul_le_mul_left (rounds_J k) hB
  have hJ := rounds_J_le_lin k
  have h2 : rounds_J k * (16 * k ^ 2) ≤ C_seg * (k + 1) ^ 3 := by
    calc rounds_J k * (16 * k ^ 2) ≤ c_J * (k + 1) * (16 * (k + 1) ^ 2) :=
          Nat.mul_le_mul hJ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      _ = 16 * c_J * (k + 1) ^ 3 := by ring
      _ ≤ C_seg * (k + 1) ^ 3 := Nat.mul_le_mul_right _ (by unfold C_seg; omega)
  have := hlen d
  omega

/-- The color charts of a restart success have at most `L₀ + C_seg (k + 1)³` intervals. -/
theorem restart_chart_len_le {regs₀ : List ℝ} {hp : 1 ≤ E.p} {u : ℕ} {P : List (Fin k × Fin k)}
    {R : Rematch E.D} {cc : Fin E.C₁ → Chart n} {m : ℕ} {valK : Fin k → Fin m → ℝ}
    {Q : Fin m → ℝ} {regsI : List ℝ} {I : SecondDivInput E.p E.g}
    (h : E.RestartFacts V regs₀ hp u P R cc m valK Q regsI I) (d : Fin E.C₁) :
    (cc d).length ≤ E.L₀ + C_seg * (k + 1) ^ 3 := by
  have h1 := h.cc_len d
  have hJ := rounds_J_le_lin k
  have h2 : 20 * k ^ 2 * rounds_J k + rounds_J k * (16 * k ^ 2) ≤ C_seg * (k + 1) ^ 3 := by
    calc 20 * k ^ 2 * rounds_J k + rounds_J k * (16 * k ^ 2) = 36 * (k ^ 2 * rounds_J k) := by ring
      _ ≤ 36 * ((k + 1) ^ 2 * (c_J * (k + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hJ)
      _ = C_seg * (k + 1) ^ 3 := by unfold C_seg; ring
  unfold Lmax at h1
  omega

end ExecInput

/-! ## The division of Section 2: the full specification -/

namespace ExecInput

variable {k m₀ : ℕ} {E : ExecInput n k m₀}

/-- **What a division guarantees.**
* *First-attempt success* (`FirstPost`, `FirstOutput`): the label bundles (current content plus
  rounded base grant) and one child bank per group partition the parent labels with the bank;
  every positive buyer values her child bank positively, has shortfall at most `τ_{|G|}` times her
  value of her child bank inside her group, and outside her group a margin above `18 γ v_i(U)`
  that covers every child bank. The color charts have at most `L₀ + C_seg (k + 1)³` intervals.
* *Restart success with `u` designated pairs* (`RestartPost`): `8 (s + 1) < u`, `2 u ≤ |C|` and
  `k < 2 |C|`, and the outcome of the second division satisfies `SecondDivPost` for the facts
  `SecondDivFacts` that the restart provides: the new labels and the child banks partition the
  parent labels with the bank, every positive buyer is covered across groups and has pre-grant
  shortfall at most `τ_{|G|}` in units of her child bank, and `C` receives a valid prescribed plan
  (`ValidDivRegime |C| S' λ^{15}`) whose two sides each hold more than `3u/8` buyers of `C`. The
  color charts have at most `L₀ + C_seg (k + 1)³` intervals.
* The division never fails. -/
def FullPost (V : Fin n → CakeValuation) (E : ExecInput n k m₀) (regs₀ : List ℝ) :
    DivOutcome n k E.p E.q E.g → List ℝ → Prop
  | .firstAttemptSuccess M₁ cc, regs' => E.FirstPost V regs₀ M₁ cc regs' ∧
      E.FirstOutput V regs₀ M₁ cc regs' ∧ ∀ d, (cc d).length ≤ E.L₀ + C_seg * (k + 1) ^ 3
  | .restartSuccess I Ch out u, regs' => 8 * (E.s + 1) < u ∧ 2 * u ≤ E.X₀.C_set.card ∧
      k < 2 * E.X₀.C_set.card ∧ E.RestartPost V regs₀ I Ch out u regs' ∧
      (∃ (M₁ : Equiv.Perm (Fin k)) (cc : Fin E.C₁ → Chart n), Ch = E.secondCharts M₁ cc ∧
        ∀ d, (cc d).length ≤ E.L₀ + C_seg * (k + 1) ^ 3) ∧
      ∃ (hp : 1 ≤ E.p) (m : ℕ) (regsI : List ℝ)
        (F : SecondDivFacts I Ch V regsI hp k m u E.D.S E.D.beta), SecondDivPost F out regs'
  | .failed, _ => False

/-- **The division of Section 2** (lines 106–271 of `near_cubic.tex`), the full specification.
Started from a register file in which the data of the division satisfy `Facts` and `LabelFacts`,
`executeDivisionM` never fails, uses at most `opsExec ≤ C_round_a (k + |U| + L₀ + 1)^40`
operations (`opsExec_le`), and at most `costExec a` queries on the paths that end in the outcome
`a`, where `costExec` of a first-attempt success is at most `C_round_q k² (s + 1) log(2k)`
(`costExec_first_le`) and `costExec` of a restart success with `u` designated pairs is at most
`C_round_q k² u log(2k)` (`costExec_restart_le`). Its outcome satisfies `FullPost`. -/
theorem executeDivisionM_full_spec [NeZero k] {regs : List ℝ} (ef : E.Facts V regs)
    (lf : E.LabelFacts V regs) :
    ProgSpecR E.executeDivisionM V regs E.Qexec E.costExec E.opsExec (E.FullPost V regs) := by
  refine (executeDivisionM_spec ef).mono le_rfl le_rfl fun b regs' hpre hb => ⟨?_, le_rfl⟩
  cases b with
  | firstAttemptSuccess M₁ cc =>
    exact ⟨hb, hb.output ef lf hpre, fun d => E.first_chart_len_le hb d⟩
  | restartSuccess I Ch out u =>
    obtain ⟨hu8, h2u, hpost⟩ := hb
    have hCk := ef.C_card_le
    refine ⟨hu8, h2u, by unfold s at hu8; omega, hpost, ?_, hpost.secondDivPost ef lf h2u⟩
    obtain ⟨hp, P, R, cc, m, valK, Q, regsI, hf, hCh, -, -⟩ := hpost
    exact ⟨R.M₁, cc, hCh, fun d => E.restart_chart_len_le hf d⟩
  | failed => exact hb.elim

/-- The uniform version: `executeDivisionM` uses at most `Qexec` queries and `opsExec` operations
on every path, and its outcome satisfies `FullPost`. -/
theorem executeDivisionM_spec_uniform [NeZero k] {regs : List ℝ} (ef : E.Facts V regs)
    (lf : E.LabelFacts V regs) :
    ProgSpec E.executeDivisionM V regs E.Qexec E.opsExec (E.FullPost V regs) :=
  (executeDivisionM_full_spec ef lf).toSpec

end ExecInput

end LeanAlmostCubic.Section2
