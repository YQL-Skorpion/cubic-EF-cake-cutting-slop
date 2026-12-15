import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.TrialToolkit

/-!
# Last-scale preparation: cheap exits and Section F.4 state (Lemma C.5, Steps 1–2)

This module provides the first two steps of the direct last-scale trial (Lemma C.5 at
`j₀ = H + 1`) as verified `RWTree` query trees.

## Step 1: cheap exits (`runLastStep1`, `runLastStep1_spec`)

* `evalRestrictedChartSegVals`: the segment values of a restricted chart `bank.restrict box` for
  all `k` buyers, reusing `bankVals` on unclipped segments (`2 k` queries, independent of
  `bank.segs.length`), and `evalConcatRestrictSegVals` for a list of boxes.
* `payTest`: the reference buyer cuts the bank into consecutive half-open boxes of prescribed
  reference fractions (`3 K` queries for `K` pieces), every buyer reads its open grants only
  (`2 |G|` queries), and every buyer records one designated piece (`2 k` queries).
* `measuredExit`: a reading off by more than a tolerance `θ ≥ (1000 k)^{-19000}` becomes a measured
  division on the whole bank, refined into three parts (`6 k` queries).
* The three exits of `runLastStep1`, all supported by the minimum subsidies of an optimal matching
  of the table in bank units (`modelMatching`, `modelSubsidy`):
  1. exact completion check on the open edges;
  2. pruning payment (`pay_pruned_edges`): every incidence of forcing loss at least
     `h_P = (1000 k)^{-20}` is paid from a tail of share `h_P / (64 k)`, giving a graph division
     when the survivors are not elementary, or a continuation deleting at least `batchThr`
     incidences;
  3. shortfall tightener: the first reference quarter is granted, and the remaining three quarters
     carry entrance shortfall at most `τ_0 = (1000 k)^{-35}` of their value (`TightState`).
  The cost is `step1Bound k |G| = 4 |G| + 16 k + 3`. Exits satisfy `OutcomeSem`, which is
  `TrialOutcome.Valid` without its query-charge conjuncts (`valid_of_outcomeSem` adds them back;
  `chain_of_sparseLargeBatch` charges a continuation exit at level `H + 1`).

## Step 2: Section F.4 at the last scale (`runCalibratedLast`, `runCalibratedLast_spec`)

On the remaining chart, the stock of Section C.2 (`prepareStockMemo`, stock size `m ≥ 1`) is
prepared through the restricted profile and `liftToChart`, the foreground pairs are read, comparable
stock gets its Lemma C.2 sites, and fine stock gets oriented thresholds and the Lemma C.3
calibration prefix. The result is a `CalibratedLastState` satisfying `CalibratedPost`, within
`calibratedBound P ≤ 12015 k m + 36 |G|` queries for a minimum-degree depot.
`lastStockParams` instantiates `q = x^6`, `η = x^17`, `δ_raw = x^100` (`x = (1000 k)^{-83}`), and
`runLastPrep` runs both steps.
-/

namespace LeanCubic.UpperBound.OracleLastStep1

open LeanCubic LeanCubic.UpperBound
open Set MeasureTheory
open scoped BigOperators
/-! ## Section 0: Relabeling buyers and small helpers -/

/-- Relabel a query tree on `k` buyers into a query tree on `n` buyers through `buyers`. -/
def relabel {k n : ℕ} (buyers : Fin k ↪ Fin n) {α : Type} : RWTree k α → RWTree n α
  | .pure x => .pure x
  | .eval i a b next => .eval (buyers i) a b (fun r => relabel buyers (next r))
  | .cut i a t next => .cut (buyers i) a t (fun r => relabel buyers (next r))

/-- A specification proved for the relabeled profile `fun i => V (buyers i)` transfers verbatim. -/
theorem relabel_spec {k n : ℕ} (buyers : Fin k ↪ Fin n) (V : Fin n → CakeValuation) {α : Type}
    {post : α → Prop} {q : ℕ} {t : RWTree k α}
    (hs : RWTree.Spec (fun i => V (buyers i)) post q t) :
    RWTree.Spec V post q (relabel buyers t) := by
  induction hs with
  | pure hp => exact .pure hp
  | eval ha0 hab hb1 _ ih => exact .eval ha0 hab hb1 ih
  | cut ha0 ha1 ht0 ht1 _ ih => exact .cut ha0 ha1 ht0 ht1 ih

/-- A row bound on every open rival bounds the row shortfall of a matching through an open edge. -/
lemma rowShortfall_le_of_forall {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {i : Buyer} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ l, (i, l) ∈ G.edges → A i l - A i (M i) ≤ c) :
    G.rowShortfall A M i ≤ c := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun l hl => h l (G.mem_neighbors.mp hl)
  · exact hc

/-- The value of a segment of a valid chart equals the value of its closed hull. -/
lemma seg_vals_toSet_eq_Icc {C : Chart} (hC : C.Valid) (v : CakeValuation) :
    C.segs.map (fun s => v.val s.toSet) = C.segs.map (fun s => v.val (Set.Icc s.a s.b)) :=
  List.map_congr_left fun s hs => s.val_toSet v (hC.1 s hs).2.1

/-! ## Section 1: Restricted-chart segment values with `≤ 2` queries per buyer -/

/-- Segment values of `bank.restrict box` for every buyer `a : Fin k`, reusing `bankVals` on the
unclipped segments and asking at most `2` evaluations per buyer for the (at most two) clipped end
segments. The cost is `2 k`, independent of `bank.segs.length`. -/
noncomputable def evalRestrictedChartSegVals {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (box : ChartSeg) : RWTree n (Fin k → List ℝ) :=
  runFin k (fun a => (evalChartIntervalWithSegs bank box (buyers a) (bankVals a)).map Prod.snd)

/-- Recorded segment values of a chart in the convention of `TrialOutcome.Valid`. -/
def SegValsOf {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (C : Chart)
    (vals : Fin k → List ℝ) : Prop :=
  ∀ a : Fin k, vals a = C.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))

theorem evalRestrictedChartSegVals_spec {n k : ℕ} (V : Fin n → CakeValuation)
    (bank : Chart) (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (box : ChartSeg)
    (hbank : bank.Valid) (hbvals : SegValsOf V buyers bank bankVals) :
    RWTree.Spec V (fun vals => SegValsOf V buyers (bank.restrict box) vals)
      (2 * k) (evalRestrictedChartSegVals bank bankVals buyers box) := by
  have h := spec_runFin (V := V) k
    (fun a l => l = (bank.restrict box).segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (fun _ => 2)
    (fun a => (evalChartIntervalWithSegs bank box (buyers a) (bankVals a)).map Prod.snd)
    (fun a => (evalChartIntervalWithSegs_spec V bank box (buyers a) (bankVals a) hbank
      (hbvals a)).map fun res hres => by
        rw [hres.2]
        exact seg_vals_toSet_eq_Icc (bank.restrict_valid hbank box) _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [mul_comm]
  exact h

lemma sum_segVals_eq_val {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {C : Chart} (hC : C.Valid) {vals : Fin k → List ℝ} (h : SegValsOf V buyers C vals)
    (a : Fin k) : (vals a).sum = (V (buyers a)).val C.toSet := by
  rw [hC.val_toSet_Icc, h a]

/-- Concatenation of the restrictions of `bank` to a list of boxes. -/
noncomputable def concatRestrict (bank : Chart) (boxes : List ChartSeg) : Chart :=
  ⟨boxes.flatMap (fun box => (bank.restrict box).segs)⟩

lemma concatRestrict_nil (bank : Chart) : concatRestrict bank [] = ⟨[]⟩ := rfl

lemma concatRestrict_cons (bank : Chart) (box : ChartSeg) (boxes : List ChartSeg) :
    concatRestrict bank (box :: boxes) =
      ⟨(bank.restrict box).segs ++ (concatRestrict bank boxes).segs⟩ := by
  simp [concatRestrict]

lemma concatRestrict_toSet (bank : Chart) (boxes : List ChartSeg) :
    (concatRestrict bank boxes).toSet = bank.toSet ∩ ⋃ box ∈ boxes, box.toSet := by
  induction boxes with
  | nil => simp [concatRestrict_nil]
  | cons box boxes ih =>
      rw [concatRestrict_cons, Chart.toSet_append]
      change (⟨(bank.restrict box).segs⟩ : Chart).toSet ∪ (concatRestrict bank boxes).toSet = _
      rw [ih]
      have : (⟨(bank.restrict box).segs⟩ : Chart) = bank.restrict box := rfl
      rw [this, Chart.restrict_toSet]
      ext x
      simp only [mem_union, mem_inter_iff, mem_iUnion, exists_prop, List.mem_cons]
      constructor
      · rintro (⟨hb, hx⟩ | ⟨hb, j, hj, hx⟩)
        · exact ⟨hb, box, Or.inl rfl, hx⟩
        · exact ⟨hb, j, Or.inr hj, hx⟩
      · rintro ⟨hb, j, hj | hj, hx⟩
        · subst hj; exact Or.inl ⟨hb, hx⟩
        · exact Or.inr ⟨hb, j, hj, hx⟩

lemma concatRestrict_valid {bank : Chart} (hbank : bank.Valid) :
    ∀ {boxes : List ChartSeg}, boxes.Pairwise ChartSeg.Precedes →
      (concatRestrict bank boxes).Valid
  | [], _ => by rw [concatRestrict_nil]; exact Chart.empty_valid
  | box :: boxes, hp => by
      rw [concatRestrict_cons]
      have hp' := List.pairwise_cons.mp hp
      refine Chart.Valid.append (bank.restrict_valid hbank box)
        (concatRestrict_valid hbank hp'.2) ?_
      intro s₁ hs₁ s₂ hs₂
      have hs₂' : s₂ ∈ boxes.flatMap (fun box => (bank.restrict box).segs) := hs₂
      rcases List.mem_flatMap.mp hs₂' with ⟨box₂, hbox₂, hs₂b⟩
      exact TrialToolkit.TK.restrict_precedes_of_precedes bank (hp'.1 box₂ hbox₂) s₁ hs₁ s₂ hs₂b

/-- Segment values of `concatRestrict bank boxes` for all buyers (`≤ 2 k` queries per box). -/
noncomputable def evalConcatRestrictSegVals {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) : List ChartSeg → RWTree n (Fin k → List ℝ)
  | [] => .pure (fun _ => [])
  | box :: boxes =>
      (evalRestrictedChartSegVals bank bankVals buyers box).bind fun v₁ =>
        (evalConcatRestrictSegVals bank bankVals buyers boxes).map fun v₂ a => v₁ a ++ v₂ a

theorem evalConcatRestrictSegVals_spec {n k : ℕ} (V : Fin n → CakeValuation)
    (bank : Chart) (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n)
    (hbank : bank.Valid) (hbvals : SegValsOf V buyers bank bankVals) :
    ∀ boxes : List ChartSeg,
      RWTree.Spec V (fun vals => SegValsOf V buyers (concatRestrict bank boxes) vals)
        (2 * k * boxes.length) (evalConcatRestrictSegVals bank bankVals buyers boxes)
  | [] => .pure fun a => by simp [concatRestrict_nil]
  | box :: boxes => by
      have h1 := evalRestrictedChartSegVals_spec V bank bankVals buyers box hbank hbvals
      have h2 := evalConcatRestrictSegVals_spec V bank bankVals buyers hbank hbvals boxes
      have hq : 2 * k * (box :: boxes).length = 2 * k + 2 * k * boxes.length := by
        simp only [List.length_cons]; ring
      rw [hq]
      refine h1.bind fun v₁ hv₁ => h2.map fun v₂ hv₂ a => ?_
      rw [concatRestrict_cons, hv₁ a, hv₂ a, List.map_append]

/-! ## Section 2: Reference cuts into consecutive half-open boxes -/

/-- The restriction of `v` to the chart `bank`, in `[0, 1]` coordinates. -/
noncomputable abbrev rv (v : CakeValuation) (bank : Chart) : CakeValuation :=
  TrialToolkit.TK.restrictValuation v bank

lemma rv_val (v : CakeValuation) (bank : Chart) {S : Set ℝ} (hS : MeasurableSet S) :
    (rv v bank).val S = v.val (bank.toSet ∩ S) :=
  TrialToolkit.TK.restrictValuation_val v bank hS

lemma restrict_box_val (v : CakeValuation) (bank : Chart) (box : ChartSeg) :
    v.val (bank.restrict box).toSet = (rv v bank).val box.toSet :=
  (TrialToolkit.TK.restrictValuation_val_seg v bank box).symm

lemma val_Ico_eq_sub (w : CakeValuation) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    w.val (Set.Ico a b) = w.val (Set.Icc 0 b) - w.val (Set.Icc 0 a) := by
  have hsplit : Set.Icc 0 b = Set.Icc 0 a ∪ Set.Ioc a b := (Set.Icc_union_Ioc_eq_Icc ha hab).symm
  have hdisj : Disjoint (Set.Icc 0 a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx'.1)
  have h1 : w.val (Set.Icc 0 b) = w.val (Set.Icc 0 a) + w.val (Set.Ioc a b) := by
    rw [hsplit, w.val_union_disjoint hdisj measurableSet_Ioc]
  have h2 : w.val (Set.Ioc a b) = w.val (Set.Icc a b) := val_Ioc_eq_val_Icc w hab
  have h3 : w.val (Set.Ico a b) = w.val (Set.Icc a b) := by
    have hunion : Set.Ico a b ∪ {b} = Set.Icc a b := Set.Ico_union_right hab
    have hd : Disjoint (Set.Ico a b) ({b} : Set ℝ) := by simp
    rw [← hunion, w.val_union_disjoint hd (measurableSet_singleton b), w.val_singleton, add_zero]
  linarith

lemma rv_Icc_zero_two (v : CakeValuation) {bank : Chart} (hbank : bank.Valid) :
    (rv v bank).val (Set.Icc 0 2) = v.val bank.toSet := by
  rw [rv_val v bank measurableSet_Icc]
  congr 1
  refine Set.inter_eq_left.mpr fun x hx => ?_
  have := hbank.subset_cake hx
  exact ⟨this.1, this.2.trans (by norm_num)⟩

lemma rv_Icc_zero_one (v : CakeValuation) {bank : Chart} (hbank : bank.Valid) :
    (rv v bank).val (Set.Icc 0 1) = v.val bank.toSet := by
  rw [rv_val v bank measurableSet_Icc]
  congr 1
  exact Set.inter_eq_left.mpr (hbank.subset_cake)

/-- Cumulative fraction of the pieces up to and including `j`. -/
noncomputable def cumFrac {K : ℕ} (f : Fin K → ℝ) (j : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K => i ≤ j), f i

/-- The `K` raw cut points: point `j` closes the cumulative reference value `cumFrac f j * β`. -/
noncomputable def rawCutPoints {n K : ℕ} (bank : Chart) (r : Fin n) (rvals : List ℝ)
    (f : Fin K → ℝ) (β : ℝ) : RWTree n (Fin K → ℝ) :=
  runFin K (fun j => TrialToolkit.TK.cutChartIntervalPoint bank 0 r rvals (cumFrac f j * β))

/-- Running maximum of the raw cut points (monotone cut points). -/
noncomputable def runMax {K : ℕ} (y : Fin K → ℝ) (j : Fin K) : ℝ :=
  (Finset.univ.filter (fun i : Fin K => i ≤ j)).sup' ⟨j, by simp⟩ y

/-- Left end of box `j`: `0` for the first box, otherwise the previous monotone cut point. -/
noncomputable def boxLo {K : ℕ} (y : Fin K → ℝ) (j : Fin K) : ℝ :=
  if h : j.val = 0 then 0 else runMax y ⟨j.val - 1, by omega⟩

/-- Right end of box `j`: the sentinel `2` for the last box, otherwise the monotone cut point. -/
noncomputable def boxHi {K : ℕ} (y : Fin K → ℝ) (j : Fin K) : ℝ :=
  if j.val + 1 = K then 2 else runMax y j

/-- Box `j = [boxLo j, boxHi j)`. -/
noncomputable def cutBox {K : ℕ} (y : Fin K → ℝ) (j : Fin K) : ChartSeg :=
  ⟨boxLo y j, boxHi y j, false⟩

/-- Reference postcondition of the raw cut points. -/
def RawCutPost {K : ℕ} (w : CakeValuation) (f : Fin K → ℝ) (β : ℝ) (y : Fin K → ℝ) : Prop :=
  ∀ j, 0 ≤ y j ∧ y j ≤ 1 ∧ w.val (Set.Icc 0 (y j)) = cumFrac f j * β

lemma cumFrac_mono {K : ℕ} {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) {i j : Fin K} (hij : i ≤ j) :
    cumFrac f i ≤ cumFrac f j := by
  unfold cumFrac
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hf x
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.trans hij

lemma cumFrac_nonneg {K : ℕ} {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) (j : Fin K) :
    0 ≤ cumFrac f j :=
  Finset.sum_nonneg fun i _ => hf i

lemma cumFrac_le_sum {K : ℕ} {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) (j : Fin K) :
    cumFrac f j ≤ ∑ i, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hf x

lemma cumFrac_last {K : ℕ} (f : Fin K → ℝ) (j : Fin K) (hj : j.val + 1 = K) :
    cumFrac f j = ∑ i, f i := by
  unfold cumFrac
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Fin.le_def.mpr (by omega)

lemma cumFrac_succ {K : ℕ} (f : Fin K → ℝ) (j : Fin K) (hj : 0 < j.val) :
    cumFrac f j = cumFrac f ⟨j.val - 1, by omega⟩ + f j := by
  unfold cumFrac
  have hset : Finset.univ.filter (fun i : Fin K => i ≤ j) =
      insert j (Finset.univ.filter (fun i : Fin K => i ≤ ⟨j.val - 1, by omega⟩)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff]
    omega
  have hnot : j ∉ Finset.univ.filter (fun i : Fin K => i ≤ ⟨j.val - 1, by omega⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hset, Finset.sum_insert hnot, add_comm]

lemma cumFrac_zero {K : ℕ} (f : Fin K → ℝ) (j : Fin K) (hj : j.val = 0) :
    cumFrac f j = f j := by
  unfold cumFrac
  have hset : Finset.univ.filter (fun i : Fin K => i ≤ j) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
      Fin.ext_iff]
    omega
  rw [hset, Finset.sum_singleton]

theorem rawCutPoints_spec {n K : ℕ} (V : Fin n → CakeValuation) (bank : Chart) (r : Fin n)
    (rvals : List ℝ) (f : Fin K → ℝ) (β : ℝ) (hbank : bank.Valid)
    (hrvals : rvals = bank.segs.map (fun s => (V r).val (Set.Icc s.a s.b)))
    (hβ : β = (V r).val bank.toSet) (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i ≤ 1) :
    RWTree.Spec V (RawCutPost (rv (V r) bank) f β) (3 * K)
      (rawCutPoints bank r rvals f β) := by
  have hβ0 : 0 ≤ β := hβ ▸ (V r).val_nonneg _
  have h := spec_runFin (V := V) K
    (fun j x => 0 ≤ x ∧ x ≤ 1 ∧ (rv (V r) bank).val (Set.Icc 0 x) = cumFrac f j * β)
    (fun _ => 3)
    (fun j => TrialToolkit.TK.cutChartIntervalPoint bank 0 r rvals (cumFrac f j * β))
    (fun j => by
      have ht0 : 0 ≤ cumFrac f j * β := mul_nonneg (cumFrac_nonneg hf j) hβ0
      have ht1 : cumFrac f j * β ≤ (TrialToolkit.TK.restrictValuation (V r) bank).val
          (Set.Icc 0 1) := by
        change cumFrac f j * β ≤ (rv (V r) bank).val (Set.Icc 0 1)
        rw [rv_Icc_zero_one (V r) hbank, ← hβ]
        calc cumFrac f j * β ≤ 1 * β :=
              mul_le_mul_of_nonneg_right ((cumFrac_le_sum hf j).trans hsum) hβ0
          _ = β := one_mul β
      exact TrialToolkit.TK.cutChartIntervalPoint_spec V bank 0 r rvals _ hbank le_rfl
        zero_le_one hrvals ht0 ht1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [mul_comm]
  exact h.mono_post fun y hy j => hy j

lemma le_runMax {K : ℕ} (y : Fin K → ℝ) {i j : Fin K} (hij : i ≤ j) : y i ≤ runMax y j :=
  Finset.le_sup' y (by simp [hij])

lemma runMax_mono {K : ℕ} (y : Fin K → ℝ) {i j : Fin K} (hij : i ≤ j) :
    runMax y i ≤ runMax y j := by
  unfold runMax
  refine Finset.sup'_le _ _ fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact le_runMax y (hx.trans hij)

/-- Monotone cut points keep the reference value of their prefix. -/
lemma runMax_post {K : ℕ} {w : CakeValuation} {f : Fin K → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ i, 0 ≤ f i) {y : Fin K → ℝ} (hy : RawCutPost w f β y) (j : Fin K) :
    0 ≤ runMax y j ∧ runMax y j ≤ 1 ∧ w.val (Set.Icc 0 (runMax y j)) = cumFrac f j * β := by
  obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup'
    (⟨j, by simp⟩ : (Finset.univ.filter (fun i : Fin K => i ≤ j)).Nonempty) y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hrm : runMax y j = y i := hieq
  refine ⟨hrm ▸ (hy i).1, hrm ▸ (hy i).2.1, ?_⟩
  apply le_antisymm
  · rw [hrm, (hy i).2.2]
    exact mul_le_mul_of_nonneg_right (cumFrac_mono hf hi) hβ
  · rw [← (hy j).2.2]
    refine w.val_mono (Set.Icc_subset_Icc_right ?_)
    exact le_runMax y le_rfl

lemma boxLo_nonneg {K : ℕ} {w : CakeValuation} {f : Fin K → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ i, 0 ≤ f i) {y : Fin K → ℝ} (hy : RawCutPost w f β y) (j : Fin K) :
    0 ≤ boxLo y j := by
  unfold boxLo
  split_ifs
  · exact le_rfl
  · exact (runMax_post hβ hf hy _).1

lemma boxLo_le_boxHi {K : ℕ} {w : CakeValuation} {f : Fin K → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ i, 0 ≤ f i) {y : Fin K → ℝ} (hy : RawCutPost w f β y) (j : Fin K) :
    boxLo y j ≤ boxHi y j := by
  unfold boxLo boxHi
  split_ifs with h0 hl hl
  · norm_num
  · exact (runMax_post hβ hf hy j).1
  · linarith [(runMax_post hβ hf hy ⟨j.val - 1, by omega⟩).2.1]
  · exact runMax_mono y (Fin.le_def.mpr (by simp only; omega))

lemma boxHi_le_boxLo {K : ℕ} (y : Fin K → ℝ) {i j : Fin K} (hij : i < j) :
    boxHi y i ≤ boxLo y j := by
  have hj0 : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
  have hil : i.val + 1 ≠ K := by have := Fin.lt_def.mp hij; have := j.isLt; omega
  unfold boxHi boxLo
  rw [ite_eq_right hil, dite_eq_right hj0]
  exact runMax_mono y (Fin.le_def.mpr (by have := Fin.lt_def.mp hij; simp; omega))

lemma cutBox_precedes {K : ℕ} (y : Fin K → ℝ) {i j : Fin K} (hij : i < j) :
    ChartSeg.Precedes (cutBox y i) (cutBox y j) := by
  rcases lt_or_eq_of_le (boxHi_le_boxLo y hij) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, rfl⟩

lemma cutBox_toSet {K : ℕ} (y : Fin K → ℝ) (j : Fin K) :
    (cutBox y j).toSet = Set.Ico (boxLo y j) (boxHi y j) := by
  simp [cutBox, ChartSeg.toSet]

lemma cutBox_disjoint {K : ℕ} (y : Fin K → ℝ) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (cutBox y i).toSet (cutBox y j).toSet := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (cutBox_precedes y h).disjoint
  · exact ((cutBox_precedes y h).disjoint).symm

/-- The boxes cover `[0, 1]`. -/
lemma exists_cutBox_mem {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : ∃ j : Fin K, x ∈ (cutBox y j).toSet := by
  classical
  have hlast : ∃ j : Fin K, x < boxHi y j :=
    ⟨⟨K - 1, by omega⟩, by unfold boxHi; rw [ite_eq_left (by simp; omega)]; linarith⟩
  obtain ⟨j₀, hj₀, hmin⟩ : ∃ j₀ : Fin K, x < boxHi y j₀ ∧ ∀ i : Fin K, i < j₀ → ¬ x < boxHi y i := by
    have hne : (Finset.univ.filter (fun j : Fin K => x < boxHi y j)).Nonempty := by
      obtain ⟨j, hj⟩ := hlast
      exact ⟨j, by simp [hj]⟩
    refine ⟨(Finset.univ.filter (fun j : Fin K => x < boxHi y j)).min' hne, ?_, ?_⟩
    · have := Finset.min'_mem _ hne
      simpa using this
    · intro i hi hxi
      have hmem : i ∈ Finset.univ.filter (fun j : Fin K => x < boxHi y j) := by simp [hxi]
      exact absurd (Finset.min'_le _ i hmem) (not_le.mpr hi)
  refine ⟨j₀, ?_⟩
  rw [cutBox_toSet]
  refine ⟨?_, hj₀⟩
  unfold boxLo
  split_ifs with h0
  · exact hx0
  · have hprev := hmin ⟨j₀.val - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
    have hhi : boxHi y ⟨j₀.val - 1, by omega⟩ = runMax y ⟨j₀.val - 1, by omega⟩ := by
      unfold boxHi
      rw [ite_eq_right (by simp; omega)]
    rw [hhi] at hprev
    exact le_of_not_gt hprev

lemma bank_subset_iUnion_cutBox {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) {bank : Chart}
    (hbank : bank.Valid) : bank.toSet ⊆ ⋃ j : Fin K, (cutBox y j).toSet := by
  intro x hx
  have hc := hbank.subset_cake hx
  obtain ⟨j, hj⟩ := exists_cutBox_mem hK y hc.1 hc.2
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

lemma iUnion_restrict_cutBox {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) {bank : Chart}
    (hbank : bank.Valid) : (⋃ j : Fin K, (bank.restrict (cutBox y j)).toSet) = bank.toSet := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j => by rw [Chart.restrict_toSet]; exact Set.inter_subset_left
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (bank_subset_iUnion_cutBox hK y hbank hx)
    exact Set.mem_iUnion.mpr ⟨j, by rw [Chart.restrict_toSet]; exact ⟨hx, hj⟩⟩

/-- Reference value of box `j`: exactly `f j * β`, provided the fractions sum to `1`. -/
lemma cutBox_ref_val {K : ℕ} {v : CakeValuation} {bank : Chart} (hbank : bank.Valid)
    {f : Fin K → ℝ} {β : ℝ} (hβ : β = v.val bank.toSet) (hf : ∀ i, 0 ≤ f i)
    (hsum : ∑ i, f i = 1) {y : Fin K → ℝ} (hy : RawCutPost (rv v bank) f β y) (j : Fin K) :
    v.val (bank.restrict (cutBox y j)).toSet = f j * β := by
  have hβ0 : 0 ≤ β := hβ ▸ v.val_nonneg _
  rw [restrict_box_val, cutBox_toSet,
    val_Ico_eq_sub _ (boxLo_nonneg hβ0 hf hy j) (boxLo_le_boxHi hβ0 hf hy j)]
  have hhi : (rv v bank).val (Set.Icc 0 (boxHi y j)) = cumFrac f j * β := by
    unfold boxHi
    split_ifs with hl
    · rw [rv_Icc_zero_two v hbank, ← hβ, cumFrac_last f j hl, hsum, one_mul]
    · exact (runMax_post hβ0 hf hy j).2.2
  have hlo : (rv v bank).val (Set.Icc 0 (boxLo y j)) = (cumFrac f j - f j) * β := by
    unfold boxLo
    split_ifs with h0
    · rw [Set.Icc_self, (rv v bank).val_singleton, cumFrac_zero f j h0, sub_self, zero_mul]
    · rw [(runMax_post hβ0 hf hy _).2.2, cumFrac_succ f j (Nat.pos_of_ne_zero h0)]
      ring
  rw [hhi, hlo]
  ring

/-! ## Section 3: Reading the open edges -/

/-- Read `v_a(bank.restrict (boxOf b))` on every listed incidence `(a, b)` (`≤ 2` queries each). -/
noncomputable def evalEdgeVals {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (boxOf : Fin k → ChartSeg) :
    List (Fin k × Fin k) → RWTree n (Fin k → Fin k → ℝ)
  | [] => .pure (fun _ _ => 0)
  | e :: es =>
      (evalChartInterval bank (boxOf e.2) (buyers e.1) (bankVals e.1)).bind fun v =>
        (evalEdgeVals bank bankVals buyers boxOf es).map fun g a b =>
          if (a, b) = e then v else g a b

theorem evalEdgeVals_spec {n k : ℕ} (V : Fin n → CakeValuation) (bank : Chart)
    (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (boxOf : Fin k → ChartSeg)
    (hbank : bank.Valid) (hbvals : SegValsOf V buyers bank bankVals) :
    ∀ es : List (Fin k × Fin k),
      RWTree.Spec V (fun g => ∀ e ∈ es,
          g e.1 e.2 = (V (buyers e.1)).val (bank.restrict (boxOf e.2)).toSet)
        (2 * es.length) (evalEdgeVals bank bankVals buyers boxOf es)
  | [] => .pure fun e he => absurd he List.not_mem_nil
  | e :: es => by
      have hq : 2 * (e :: es).length = 2 + 2 * es.length := by simp only [List.length_cons]; ring
      rw [hq]
      refine (evalChartInterval_spec V bank (boxOf e.2) (buyers e.1) (bankVals e.1) hbank
        (hbvals e.1)).bind fun v hv => ?_
      refine (evalEdgeVals_spec V bank bankVals buyers boxOf hbank hbvals es).map fun g hg e' he' => ?_
      split_ifs with heq
      · rw [hv, ← heq]
      · rcases List.mem_cons.mp he' with h | h
        · exact absurd (by rw [h]) heq
        · exact hg e' h


/-! ## Section 4: Semantic validity of a trial outcome, separated from its query charge -/

/-- All conjuncts of `TrialOutcome.Valid` except the two query-charge conjuncts at the end of each
case. `valid_of_outcomeSem` adds the charge back. -/
def OutcomeSem (c_r c_gap C_ref C_atom : ℕ) {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) : TrialOutcome k → Prop
  | .completion grants M_fin =>
      (∀ b : Fin k, (grants b).Valid) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (⋃ b : Fin k, (grants b).toSet) = bank.toSet ∧
      G.IsPerfectMatching M_fin ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + (V (buyers a)).val (grants b).toSet ≤
          scores a (M_fin a) + (V (buyers a)).val (grants (M_fin a)).toSet)
  | .continuation grants tail tailVals G' newScores M' =>
      (∀ b : Fin k, (grants b).Valid) ∧
      tail.Valid ∧
      (∀ a : Fin k, 0 < (V (buyers a)).val tail.toSet) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (∀ b : Fin k, Disjoint (grants b).toSet tail.toSet) ∧
      (⋃ b : Fin k, (grants b).toSet) ∪ tail.toSet = bank.toSet ∧
      (∀ a : Fin k, tailVals a =
        tail.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      (∀ a b : Fin k, (a, b) ∈ G'.edges →
        newScores a b = scores a b + (V (buyers a)).val (grants b).toSet) ∧
      G'.edges ⊆ G.edges ∧
      G'.numEdges < G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a : Fin k, G'.rowShortfall newScores M' a ≤
        tauParam k * (V (buyers a)).val tail.toSet) ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
        12 * (V (buyers a)).val tail.toSet <
          (scores a (M' a) + (V (buyers a)).val (grants (M' a)).toSet) -
            (scores a b + (V (buyers a)).val (grants b).toSet))
  | .division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev =>
      (∀ b : Fin k, (preGrants b).Valid) ∧
      remBank.Valid ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (preGrants b₁).toSet (preGrants b₂).toSet) ∧
      (∀ b : Fin k, Disjoint (preGrants b).toSet remBank.toSet) ∧
      (⋃ b : Fin k, (preGrants b).toSet) ∪ remBank.toSet = bank.toSet ∧
      (∀ a : Fin k, remBankVals a =
        remBank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      (∀ a b : Fin k, (a, b) ∈ G_div.edges →
        preScores a b = scores a b + (V (buyers a)).val (preGrants b).toSet) ∧
      G_div.edges ⊆ G.edges ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
        ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
          (V (buyers a)).val remBank.toSet ≤
            (scores a w + (V (buyers a)).val (preGrants w).toSet) -
              (scores a b + (V (buyers a)).val (preGrants b).toSet)) ∧
      (∀ b r, 0 ≤ refund b r) ∧
      (1000 * (k : ℝ)) ^ (-(c_r : ℤ)) ≤ w_star ∧
      (∀ r, w_star ≤ 1 - ∑ b : Fin k, refund b r) ∧
      (Finset.univ.filter (fun b : Fin k => ∃ r, refund b r ≠ 0)).card ≤
        2 * H_levels k + C_ref ∧
      G_div.IsPerfectMatching M_acct ∧
      (∀ a : Fin k,
        G_div.rowShortfall
          (fun a' b' => preScores a' b' + stepIntegral remBank (refund b') (V (buyers a')))
          M_acct a ≤
          tauParam k *
            stepIntegral remBank (fun r => 1 - ∑ b : Fin k, refund b r) (V (buyers a))) ∧
      ev.Valid c_gap C_atom refund G_div (fun a => V (buyers a))

/-- The query-charge conjuncts of `TrialOutcome.Valid`. -/
def OutcomeCharge (C_star C_w c_ord c_sp : ℝ) (q_small : ℕ) {K k : ℕ}
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) :
    TrialOutcome k → ℕ → Prop
  | .completion _ _, m =>
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1)
  | .continuation _ _ _ G' _ _, m =>
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K →
        ∃ totalCharge : ℝ,
          (m : ℝ) ≤ totalCharge ∧
          PhaseProgressChain C_w c_ord c_sp inPB inPT G G' totalCharge)
  | .division _ _ _ _ _ _ _ _ _, m =>
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1)

/-- Semantic validity plus the query charge is exactly `TrialOutcome.Valid`. -/
theorem valid_of_outcomeSem {C_star C_w c_ord c_sp : ℝ} {q_small c_r c_gap C_ref C_atom : ℕ}
    {n K k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {scores : Fin k → Fin k → ℝ}
    {out : TrialOutcome k} {m : ℕ}
    (hsem : OutcomeSem c_r c_gap C_ref C_atom V buyers G bank scores out)
    (hcharge : OutcomeCharge C_star C_w c_ord c_sp q_small inPB inPT G out m) :
    TrialOutcome.Valid C_star C_w c_ord c_sp q_small c_r c_gap C_ref C_atom
      V buyers inPB inPT G bank scores out m := by
  cases out with
  | completion grants M_fin =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hsem
      obtain ⟨c1, c2⟩ := hcharge
      exact ⟨h1, h2, h3, h4, h5, c1, c2⟩
  | continuation grants tail tailVals G' newScores M' =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hsem
      obtain ⟨c1, c2⟩ := hcharge
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, c1, c2⟩
  | division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hsem
      obtain ⟨c1, c2⟩ := hcharge
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, c1, c2⟩

/-- A batch of at least `c_sp m_H` deletions on a sparse entrance is a single charged leaf at
level `H + 1`, so it pays `trialW C_w K (H + 1)` for the continuation. -/
theorem chain_of_sparseLargeBatch {C_w c_ord c_sp : ℝ} {K k : ℕ} (inPB inPT : Fin k ↪ Fin K)
    {G G' : BipOpenGraph (Fin k) (Fin k)} (hsub : G'.edges ⊆ G.edges)
    (hsparse : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hbatch : c_sp * (GlobalComplexity.stockM K (GlobalComplexity.levelsH K) : ℝ) ≤
      (G.numEdges : ℝ) - (G'.numEdges : ℝ)) :
    PhaseProgressChain C_w c_ord c_sp inPB inPT G G'
      (GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1)) := by
  have hev : PhaseLeafEvent c_ord c_sp inPB inPT G G' (GlobalComplexity.levelsH K + 1) :=
    .sparseLargeBatch (by rwa [embedToPhase_numEdges])
      (by rwa [embedToPhase_numEdges, embedToPhase_numEdges])
  have h := PhaseProgressChain.step (C_w := C_w) hsub hev (.refl G')
  simpa using h

/-! ## Section 5: The subsidy model of the reference allocation -/

/-- Recorded bank totals `β_a = v_a(bank)`. -/
noncomputable def bankTot {k : ℕ} (bankVals : Fin k → List ℝ) (a : Fin k) : ℝ :=
  (bankVals a).sum

/-- The table in bank units, `σ a b = scores a b / β_a`. -/
noncomputable def normTable {k : ℕ} (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (a b : Fin k) : ℝ :=
  scores a b / bankTot bankVals a

open scoped Classical in
/-- An optimal matching of the normalized table (`M₀` if `G` has no perfect matching). -/
noncomputable def modelMatching {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (σ : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : Fin k ≃ Fin k :=
  if hM : G.perfectMatchings.Nonempty then Classical.choose (G.exists_max_matching hM σ) else M₀

open scoped Classical in
/-- The incidences of forcing loss at least `h` in the normalized table. -/
noncomputable def prunedEdges {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (σ : Fin k → Fin k → ℝ) (h : ℝ) : Finset (Fin k × Fin k) :=
  if hM : G.perfectMatchings.Nonempty then
    G.edges.filter (fun e => G.HasForcingLossAtLeast hM σ h e.1 e.2)
  else ∅

/-- The graph that survives the omission of a set `D` of incidences. -/
def survivorGraph {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (D : Finset (Fin k × Fin k)) :
    BipOpenGraph (Fin k) (Fin k) :=
  ⟨G.edges \ D⟩

/-- The subsidies of the model: minimum subsidies of the optimal matching in the table raised by
`h` on the pruned incidences. -/
noncomputable def modelSubsidy {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (σ : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (h : ℝ) : Fin k → ℝ :=
  G.minSubsidy (raisedTable σ (prunedEdges G σ h) h) (modelMatching G σ M₀)

/-- Everything the model guarantees, given an entrance matching of shortfall at most `t`. -/
theorem model_spec {k : ℕ} (hk : 1 ≤ k) {G : BipOpenGraph (Fin k) (Fin k)}
    {σ : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} (hM₀ : G.IsPerfectMatching M₀)
    {t h : ℝ} (ht : 0 ≤ t) (hshort : ∀ a, G.rowShortfall σ M₀ a ≤ t) (hh : 0 < h) :
    G.IsPerfectMatching (modelMatching G σ M₀) ∧
    (∀ a, (a, modelMatching G σ M₀ a) ∉ prunedEdges G σ h) ∧
    prunedEdges G σ h ⊆ G.edges ∧
    G.IsSupportingSubsidy σ (modelMatching G σ M₀) (modelSubsidy G σ M₀ h) ∧
    (∀ a b, (a, b) ∈ prunedEdges G σ h →
      h / (k : ℝ) ≤ BipOpenGraph.supportSlack σ (modelMatching G σ M₀) (modelSubsidy G σ M₀ h) a b) ∧
    ∑ b, modelSubsidy G σ M₀ h b ≤ (k : ℝ) ^ 3 * (t + h / (k : ℝ)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hM : G.perfectMatchings.Nonempty := ⟨M₀, G.mem_perfectMatchings.mpr hM₀⟩
  have hMdef : modelMatching G σ M₀ = Classical.choose (G.exists_max_matching hM σ) := by
    unfold modelMatching; rw [dite_eq_left hM]
  have hDdef : prunedEdges G σ h =
      G.edges.filter (fun e => G.HasForcingLossAtLeast hM σ h e.1 e.2) := by
    unfold prunedEdges; rw [dite_eq_left hM]
  obtain ⟨hMm, hopt⟩ := Classical.choose_spec (G.exists_max_matching hM σ)
  rw [← hMdef] at hMm hopt
  have hD : prunedEdges G σ h ⊆ G.edges := by rw [hDdef]; exact Finset.filter_subset _ _
  have hloss : ∀ i l, (i, l) ∈ prunedEdges G σ h → G.HasForcingLossAtLeast hM σ h i l := by
    intro i l hil; rw [hDdef] at hil; exact (Finset.mem_filter.mp hil).2
  obtain ⟨hnot, -, hsupp, hslack, -, hcube⟩ :=
    G.raisedTable_minSubsidy_properties hM σ (G.mem_perfectMatchings.mpr hM₀) hMm hopt ht hshort
      hh hD hloss
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by simp
  rw [hcard] at hslack hcube
  exact ⟨G.mem_perfectMatchings.mp hMm, hnot, hD, hsupp, hslack, hcube⟩

/-- The payment inequality: if every open reading is within `θ` of the modeled fraction, the
matched title leads each open rival by at least `β_a (slack - 2θ)`. -/
theorem pay_core {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {σ scores : Fin k → Fin k → ℝ}
    {β : Fin k → ℝ} (hβ : ∀ a, 0 < β a) (hσ : ∀ a b, σ a b = scores a b / β a)
    {M : Fin k ≃ Fin k} (hMe : G.IsPerfectMatching M) {p x : Fin k → ℝ} {c : ℝ}
    (hx : ∀ b, x b = p b + c) {obs : Fin k → Fin k → ℝ} {θ : ℝ}
    (hdev : ∀ a b, (a, b) ∈ G.edges → |obs a b / β a - x b| ≤ θ)
    {a b : Fin k} (hab : (a, b) ∈ G.edges) :
    β a * (BipOpenGraph.supportSlack σ M p a b - 2 * θ) ≤
      (scores a (M a) + obs a (M a)) - (scores a b + obs a b) := by
  have hβa := hβ a
  have h1 := abs_le.mp (hdev a b hab)
  have h2 := abs_le.mp (hdev a (M a) (hMe a))
  have e1 : obs a b ≤ β a * (x b + θ) := by
    have := h1.2
    rw [div_sub' hβa.ne', div_le_iff₀ hβa] at this
    linarith
  have e2 : β a * (x (M a) - θ) ≤ obs a (M a) := by
    have := h2.1
    rw [div_sub' hβa.ne', le_div_iff₀ hβa] at this
    linarith
  have hs1 : scores a b = β a * σ a b := by rw [hσ, mul_div_cancel₀ _ hβa.ne']
  have hs2 : scores a (M a) = β a * σ a (M a) := by rw [hσ, mul_div_cancel₀ _ hβa.ne']
  unfold BipOpenGraph.supportSlack
  rw [hx b, hx (M a)] at *
  nlinarith

/-! ## Section 6: The measured division on a discrepant piece -/

/-- Indicator step function of the middle block of `concatRestrict bank [L, P, R]`. -/
noncomputable def blockIndicator (bank : Chart) (L P R : ChartSeg) :
    StepFn (concatRestrict bank [L, P, R]) :=
  fun r => if (bank.restrict L).segs.length ≤ r.val ∧
      r.val < (bank.restrict L).segs.length + (bank.restrict P).segs.length then 1 else 0

lemma concatRestrict_three_segs (bank : Chart) (L P R : ChartSeg) :
    (concatRestrict bank [L, P, R]).segs =
      (bank.restrict L).segs ++ (bank.restrict P).segs ++ (bank.restrict R).segs := by
  simp [concatRestrict]

lemma sum_prefix_block {α : Type*} (w : α → ℝ) :
    ∀ (B C : List α), ∑ r : Fin (B ++ C).length,
      (if r.val < B.length then (1 : ℝ) else 0) * w ((B ++ C).get r) = (B.map w).sum
  | [], C => by simp
  | b :: B, C => by
      have h := sum_prefix_block w B C
      rw [List.cons_append]
      erw [Fin.sum_univ_succ]
      rw [ite_eq_left (by simp), one_mul, List.map_cons, List.sum_cons, ← h]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; simp [Fin.val_succ] at *; omega)

lemma sum_shift_block {α : Type*} (w : α → ℝ) (m : ℕ) :
    ∀ (A L : List α), ∑ r : Fin (A ++ L).length,
      (if A.length ≤ r.val ∧ r.val < A.length + m then (1 : ℝ) else 0) * w ((A ++ L).get r) =
      ∑ r : Fin L.length, (if r.val < m then (1 : ℝ) else 0) * w (L.get r)
  | [], L => by simp
  | a :: A, L => by
      have h := sum_shift_block w m A L
      rw [List.cons_append]; erw [Fin.sum_univ_succ]
      rw [ite_eq_right (by simp), zero_mul, zero_add, ← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; simp [Fin.val_succ] at *; omega)

lemma sum_fin_ite_block {α : Type*} (w : α → ℝ) (A B C : List α) :
    ∑ r : Fin (A ++ B ++ C).length,
        (if A.length ≤ r.val ∧ r.val < A.length + B.length then (1 : ℝ) else 0) *
          w ((A ++ B ++ C).get r) = (B.map w).sum := by
  rw [List.append_assoc, sum_shift_block w B.length A (B ++ C), sum_prefix_block]

lemma stepIntegral_blockIndicator {bank : Chart} (hbank : bank.Valid) (L P R : ChartSeg)
    (v : CakeValuation) :
    stepIntegral (concatRestrict bank [L, P, R]) (blockIndicator bank L P R) v =
      v.val (bank.restrict P).toSet := by
  rw [(bank.restrict_valid hbank P).val_toSet v]
  unfold stepIntegral blockIndicator
  have hC := concatRestrict_three_segs bank L P R
  generalize concatRestrict bank [L, P, R] = C at hC ⊢
  obtain ⟨segs⟩ := C
  simp only at hC
  subst hC
  exact sum_fin_ite_block (fun s : ChartSeg => v.val s.toSet) _ _ _

lemma blockIndicator_mem_Icc (bank : Chart) (L P R : ChartSeg) (r) :
    0 ≤ blockIndicator bank L P R r ∧ blockIndicator bank L P R r ≤ 1 := by
  unfold blockIndicator
  split_ifs <;> norm_num

lemma numLogicalAtoms_blockIndicator {k : ℕ} (bank : Chart) (L P R : ChartSeg) :
    numLogicalAtoms (concatRestrict bank [L, P, R])
      (consStepFn (blockIndicator bank L P R) (fun (_ : Fin k) _ => (0 : ℝ))) ≤ 3 := by
  set A := (bank.restrict L).segs.length
  set B := (bank.restrict P).segs.length
  unfold numLogicalAtoms
  set N := (concatRestrict bank [L, P, R]).segs.length
  have key : ∀ s : Finset (Fin (N - 1)), (∀ i ∈ s, i.1 + 1 = A ∨ i.1 + 1 = A + B) →
      s.card ≤ 2 := by
    intro s hs
    have hsub : s ⊆ (Finset.univ.filter fun i : Fin (N - 1) => i.1 + 1 = A) ∪
        (Finset.univ.filter fun i : Fin (N - 1) => i.1 + 1 = A + B) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs i hi
    have hcard1 : ∀ c : ℕ, (Finset.univ.filter fun i : Fin (N - 1) => i.1 + 1 = c).card ≤ 1 := by
      intro c
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Fin.ext (by omega)
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := hcard1 A
    have h2 := hcard1 (A + B)
    omega
  refine Nat.add_le_add_left (key _ fun i hi => ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨b, hb⟩ := hi
  by_contra hcon
  push Not at hcon
  apply hb
  revert b
  refine Fin.cases ?_ (fun b' => ?_)
  · intro _
    change blockIndicator bank L P R _ = blockIndicator bank L P R _
    unfold blockIndicator
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; simp only at h1 h2; omega)
  · intro _
    rfl

/-- The outcome is a division. -/
def IsDivisionOutcome {k : ℕ} : TrialOutcome k → Prop
  | .division _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- The left and right complements of a half-open piece `P = [P.a, P.b)` inside `[0, 2)`. -/
def lowBox (P : ChartSeg) : ChartSeg := ⟨0, P.a, false⟩

def highBox (P : ChartSeg) : ChartSeg := ⟨P.b, 2, false⟩

/-- The three-part chart of `bank` that makes the piece `P` a union of segments. -/
noncomputable def splitBank (bank : Chart) (P : ChartSeg) : Chart :=
  concatRestrict bank [lowBox P, P, highBox P]

/-- **Measured division on a discrepant piece.** Keep the whole bank (no prefix grants, no
refunds, entrance matching `M₀`), refine it so that `P` is a union of segments (`≤ 6 k` queries),
and report the indicator of `P` with range `θ` between buyers `i₁` and `i₂`. -/
noncomputable def measuredExit {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k) (P : ChartSeg) (i₁ i₂ : Fin k) (θ : ℝ) : RWTree n (TrialOutcome k) :=
  (evalConcatRestrictSegVals bank bankVals buyers [lowBox P, P, highBox P]).map fun vals =>
    .division (fun _ => ⟨[]⟩) (splitBank bank P) vals scores G M₀ (fun _ _ => 0) 1
      (.measured (blockIndicator bank (lowBox P) P (highBox P)) θ i₁ i₂)

lemma splitBank_valid {bank : Chart} (hbank : bank.Valid) {P : ChartSeg} (hab : P.a ≤ P.b)
    (hrc : P.rc = false) : (splitBank bank P).Valid := by
  apply concatRestrict_valid hbank
  have hLP : ChartSeg.Precedes (lowBox P) P := Or.inr ⟨rfl, rfl⟩
  have hPR : ChartSeg.Precedes P (highBox P) := Or.inr ⟨rfl, hrc⟩
  have hLR : ChartSeg.Precedes (lowBox P) (highBox P) := hLP.trans_of_valid hab hPR
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true]
  exact ⟨⟨hLP, hLR⟩, hPR⟩

lemma splitBank_toSet {bank : Chart} (hbank : bank.Valid) {P : ChartSeg} (hrc : P.rc = false) :
    (splitBank bank P).toSet = bank.toSet := by
  unfold splitBank
  rw [concatRestrict_toSet]
  refine Set.inter_eq_left.mpr fun x hx => ?_
  have hc := hbank.subset_cake hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion, exists_prop]
  have hPset : P.toSet = Set.Ico P.a P.b := by simp [ChartSeg.toSet, hrc]
  by_cases h1 : x < P.a
  · exact ⟨lowBox P, Or.inl rfl, by simp [lowBox, ChartSeg.toSet]; exact ⟨hc.1, h1⟩⟩
  · by_cases h2 : x < P.b
    · exact ⟨P, Or.inr (Or.inl rfl), by rw [hPset]; exact ⟨le_of_not_gt h1, h2⟩⟩
    · refine ⟨highBox P, Or.inr (Or.inr rfl), ?_⟩
      simp only [highBox, ChartSeg.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico]
      exact ⟨le_of_not_gt h2, by linarith [hc.2]⟩

/-- `(1000 k)^{-c} ≤ θ` from a power bound `θ ≥ (N_prec k)⁻¹ ^ m` with `m ≤ 19000`. -/
lemma cgap_le_of_inv_pow {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 19000) {θ : ℝ}
    (hθ : (N_prec k)⁻¹ ^ m ≤ θ) :
    (1000 * (k : ℝ)) ^ (-(TrialToolkit.TK.c_gap_trial : ℤ)) ≤ θ := by
  have h := TrialToolkit.TK.inv_pow_c_gap_le_of_le hk hm
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact h.trans hθ

theorem measuredExit_spec {n k : ℕ} (hk : 1 ≤ k) {c_r C_ref C_atom : ℕ} (hC_atom : 1 ≤ C_atom)
    (V : Fin n → CakeValuation) (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k) (hbank : bank.Valid) (hbvals : SegValsOf V buyers bank bankVals)
    (hpos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet)
    {P : ChartSeg} (hab : P.a ≤ P.b) (hrc : P.rc = false)
    {i₁ i₂ : Fin k} {θ : ℝ}
    (hθ : (1000 * (k : ℝ)) ^ (-(TrialToolkit.TK.c_gap_trial : ℤ)) ≤ θ)
    (hgap : θ ≤ |(V (buyers i₁)).val (bank.restrict P).toSet / (V (buyers i₁)).val bank.toSet -
      (V (buyers i₂)).val (bank.restrict P).toSet / (V (buyers i₂)).val bank.toSet|) :
    RWTree.Spec V
      (fun out => OutcomeSem c_r TrialToolkit.TK.c_gap_trial C_ref C_atom V buyers G bank scores
        out ∧ IsDivisionOutcome out)
      (6 * k) (measuredExit bank bankVals buyers G scores M₀ P i₁ i₂ θ) := by
  have hspec := evalConcatRestrictSegVals_spec V bank bankVals buyers hbank hbvals
    [lowBox P, P, highBox P]
  simp only [List.length_cons, List.length_nil] at hspec
  have hq : 2 * k * (0 + 1 + 1 + 1) = 6 * k := by ring
  rw [hq] at hspec
  refine hspec.map fun vals hvals => ?_
  have hBv : (splitBank bank P).Valid := splitBank_valid hbank hab hrc
  have hBset : (splitBank bank P).toSet = bank.toSet := splitBank_toSet hbank hrc
  have hzero := UnspentAccount.zero_valid (c_r := c_r) (C_ref := C_ref) hk hBv (G := G)
    (scores := scores) (v := fun a => V (buyers a)) hM₀ (fun a => by rw [hBset]; exact hshort a)
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hzero
  have hw : (fun r : Fin (splitBank bank P).segs.length =>
      1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin (splitBank bank P).segs.length) => (0 : ℝ)) b r) =
      fun _ => 1 := by funext r; simp
  have hstep1 : ∀ a : Fin k, stepIntegral (splitBank bank P)
      (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin (splitBank bank P).segs.length) =>
        (0 : ℝ)) b r) (V (buyers a)) = (V (buyers a)).val bank.toSet := by
    intro a
    rw [hw, stepIntegral_const hBv, one_mul, hBset]
  have hstepQ : ∀ a : Fin k, stepIntegral (splitBank bank P)
      (fun r => (fun r : Fin (splitBank bank P).segs.length =>
        1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin (splitBank bank P).segs.length) =>
          (0 : ℝ)) b r) r * blockIndicator bank (lowBox P) P (highBox P) r) (V (buyers a)) =
        (V (buyers a)).val (bank.restrict P).toSet := by
    intro a
    rw [hw]
    simp only [one_mul]
    exact stepIntegral_blockIndicator hbank _ P _ _
  refine ⟨⟨fun _ => Chart.empty_valid, hBv, fun _ _ _ => by simp, fun _ => by simp, ?_, hvals,
    fun a b _ => by simp, subset_rfl, fun a b hab' hnot => absurd hab' hnot, z1, z2, z3, z4, z5,
    z6, ?_⟩, ?_⟩
  · simp [hBset]
  · refine ⟨fun a => by rw [hstep1]; exact hpos a, blockIndicator_mem_Icc bank _ P _, hθ, ?_, ?_⟩
    · rw [hstepQ, hstepQ, hstep1, hstep1]
      exact hgap
    · refine (numLogicalAtoms_blockIndicator (k := k) bank (lowBox P) P (highBox P)).trans ?_
      calc (3 : ℕ) ≤ 1000 * (k + 2) := by omega
        _ = (1000 * (k + 2)) ^ 1 := (pow_one _).symm
        _ ≤ (1000 * (k + 2)) ^ C_atom := Nat.pow_le_pow_right (by omega) hC_atom
  · trivial

/-! ## Section 7: The reference payment test -/

/-- Raw readings of a reference payment test with `K` pieces: the raw cut points, the open-edge
readings of the grants and the segment values of one designated piece in every buyer. -/
structure PayTestData (k K : ℕ) where
  y : Fin K → ℝ
  obs : Fin k → Fin k → ℝ
  lastVals : Fin k → List ℝ

/-- The reference buyer `r` cuts the bank into `K` consecutive boxes of reference fractions `f`
(`3 K` queries), every buyer reads its open grants (`2 |G|` queries), and every buyer records the
segments of the piece `lastIdx` (`2 k` queries). -/
noncomputable def payTest {n k K : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (r : Fin k)
    (f : Fin K → ℝ) (pieceOf : Fin k → Fin K) (lastIdx : Fin K) :
    RWTree n (PayTestData k K) :=
  (rawCutPoints bank (buyers r) (bankVals r) f (bankTot bankVals r)).bind fun y =>
    (evalEdgeVals bank bankVals buyers (fun b => cutBox y (pieceOf b)) G.edges.toList).bind
      fun obs =>
        (evalRestrictedChartSegVals bank bankVals buyers (cutBox y lastIdx)).map fun lv =>
          ⟨y, obs, lv⟩

/-- Postcondition of `payTest`. -/
def PayTestPost {n k K : ℕ} (V : Fin n → CakeValuation) (bank : Chart)
    (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (r : Fin k) (f : Fin K → ℝ) (pieceOf : Fin k → Fin K) (lastIdx : Fin K)
    (d : PayTestData k K) : Prop :=
  RawCutPost (rv (V (buyers r)) bank) f (bankTot bankVals r) d.y ∧
  (∀ a b, (a, b) ∈ G.edges →
    d.obs a b = (V (buyers a)).val (bank.restrict (cutBox d.y (pieceOf b))).toSet) ∧
  SegValsOf V buyers (bank.restrict (cutBox d.y lastIdx)) d.lastVals

lemma bankTot_eq {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {bank : Chart} (hbank : bank.Valid) {bankVals : Fin k → List ℝ}
    (hbvals : SegValsOf V buyers bank bankVals) (a : Fin k) :
    bankTot bankVals a = (V (buyers a)).val bank.toSet :=
  sum_segVals_eq_val hbank hbvals a

theorem payTest_spec {n k K : ℕ} (V : Fin n → CakeValuation) (bank : Chart)
    (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (r : Fin k) (f : Fin K → ℝ) (pieceOf : Fin k → Fin K) (lastIdx : Fin K)
    (hbank : bank.Valid) (hbvals : SegValsOf V buyers bank bankVals)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i ≤ 1) :
    RWTree.Spec V (PayTestPost V bank bankVals buyers G r f pieceOf lastIdx)
      (3 * K + 2 * G.numEdges + 2 * k)
      (payTest bank bankVals buyers G r f pieceOf lastIdx) := by
  have hcut := rawCutPoints_spec V bank (buyers r) (bankVals r) f (bankTot bankVals r) hbank
    (hbvals r) (bankTot_eq hbank hbvals r) hf hsum
  have hq : 3 * K + 2 * G.numEdges + 2 * k = 3 * K + (2 * G.edges.toList.length + 2 * k) := by
    simp only [Finset.length_toList, BipOpenGraph.numEdges]; ring
  rw [hq]
  refine hcut.bind fun y hy => ?_
  refine (evalEdgeVals_spec V bank bankVals buyers (fun b => cutBox y (pieceOf b)) hbank hbvals
    G.edges.toList).bind fun obs hobs => ?_
  refine (evalRestrictedChartSegVals_spec V bank bankVals buyers (cutBox y lastIdx) hbank
    hbvals).map fun lv hlv => ⟨hy, fun a b hab => hobs (a, b) (Finset.mem_toList.mpr hab), hlv⟩

/-! ## Section 8: Constants of the three cheap exits -/

/-- Forcing-loss threshold of the pruning payment, `h_P = (1000 k)^{-20}` in bank units. -/
noncomputable def pruneThr (k : ℕ) : ℝ := ((1000 * (k : ℝ)) ^ 20)⁻¹

/-- Tail fraction of the pruning payment, `h_P / (64 k)`. -/
noncomputable def pruneTail (k : ℕ) : ℝ := pruneThr k / k / 64

/-- Reading tolerance of the pruning payment, `τ_k h_P / (256 k)`. -/
noncomputable def pruneTol (k : ℕ) : ℝ := tauParam k * (pruneThr k / k) / 256

/-- Reading tolerance of the completion check, `(1000 k)^{-40}`. -/
noncomputable def complTol (k : ℕ) : ℝ := ((1000 * (k : ℝ)) ^ 40)⁻¹

/-- Reading tolerance of the shortfall tightener, `τ_0 / 4` with `τ_0 = (1000 k)^{-35}`. -/
noncomputable def tightTol (k : ℕ) : ℝ := tau_0_tol 35 k / 4

lemma pow_div_N_pow_le {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    x ^ a / (1000 * x) ^ b ≤ 1 / 1000 ^ b := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) (by positivity)

lemma N_prec_eq (k : ℕ) : N_prec k = 1000 * (k : ℝ) := rfl

lemma tauParam_eq (k : ℕ) : tauParam k = ((1000 * (k : ℝ)) ^ 12)⁻¹ := rfl

section Constants

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma kpos_real : (0 : ℝ) < k := by exact_mod_cast hk

lemma one_le_k_real : (1 : ℝ) ≤ k := by exact_mod_cast hk

lemma tauParam_pos' : 0 < tauParam k := tauParam_pos (by omega)

lemma tauParam_le_one : tauParam k ≤ 1 := by
  rw [tauParam_eq]
  apply inv_le_one_of_one_le₀
  have : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith [one_le_k_real hk]
  exact one_le_pow₀ this

lemma pruneThr_pos : 0 < pruneThr k := by
  unfold pruneThr; have := kpos_real hk; positivity

lemma pruneThr_div_pos : 0 < pruneThr k / k := div_pos (pruneThr_pos hk) (kpos_real hk)

/-- The model subsidies fit in one eighth of the bank. -/
lemma cube_bound_le : (k : ℝ) ^ 3 * (tauParam k + pruneThr k / k) ≤ 1 / 8 := by
  have hx := one_le_k_real hk
  have hkpos := kpos_real hk
  have h1 : (k : ℝ) ^ 3 * tauParam k ≤ 1 / 1000 ^ 12 := by
    rw [tauParam_eq, ← div_eq_mul_inv]
    exact pow_div_N_pow_le hx (by norm_num)
  have h2 : (k : ℝ) ^ 3 * (pruneThr k / k) ≤ 1 / 1000 ^ 20 := by
    have : (k : ℝ) ^ 3 * (pruneThr k / k) = (k : ℝ) ^ 2 / (1000 * (k : ℝ)) ^ 20 := by
      unfold pruneThr; field_simp
    rw [this]
    exact pow_div_N_pow_le hx (by norm_num)
  rw [mul_add]
  have : (1 : ℝ) / 1000 ^ 12 + 1 / 1000 ^ 20 ≤ 1 / 8 := by norm_num
  linarith

lemma pruneTail_pos : 0 < pruneTail k := by
  unfold pruneTail; have := pruneThr_div_pos hk; positivity

lemma pruneTol_pos : 0 < pruneTol k := by
  unfold pruneTol; have := pruneThr_div_pos hk; have := tauParam_pos' hk; positivity

lemma pruneTol_le_half_tail : pruneTol k ≤ pruneTail k / 2 := by
  unfold pruneTol pruneTail
  have hu := pruneThr_div_pos hk
  have ht := tauParam_le_one hk
  have ht0 := (tauParam_pos' hk).le
  have : tauParam k * (pruneThr k / k) ≤ pruneThr k / k := by nlinarith
  linarith

lemma pruneTail_le : pruneTail k ≤ 1 / 4 := by
  unfold pruneTail pruneThr
  have hx := one_le_k_real hk
  have h1 : ((1000 * (k : ℝ)) ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h2 : ((1000 * (k : ℝ)) ^ 20)⁻¹ / (k : ℝ) ≤ 1 :=
    (div_le_one (kpos_real hk)).mpr (h1.trans hx)
  linarith

/-- The pruning payment's tail is small enough for the pruned leads and large enough for the
reading errors. -/
lemma prune_lead_gap :
    12 * (pruneTail k + pruneTol k) < pruneThr k / k - 2 * pruneTol k := by
  unfold pruneTail pruneTol
  have hu := pruneThr_div_pos hk
  have ht := tauParam_le_one hk
  have ht0 := (tauParam_pos' hk).le
  have : tauParam k * (pruneThr k / k) ≤ pruneThr k / k := by nlinarith
  have e : pruneThr k / k / 64 = (pruneThr k / k) / 64 := rfl
  linarith

lemma prune_short_fit : 2 * pruneTol k ≤ tauParam k * (pruneTail k - pruneTol k) := by
  have h := pruneTol_le_half_tail hk
  have ht0 := (tauParam_pos' hk).le
  have e : 2 * pruneTol k = tauParam k * (pruneTail k / 2) := by
    unfold pruneTol pruneTail; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) ht0

lemma pruneTol_ge : (N_prec k)⁻¹ ^ 34 ≤ pruneTol k := by
  have hx := one_le_k_real hk
  have hkpos := kpos_real hk
  unfold pruneTol pruneThr
  rw [tauParam_eq, N_prec_eq]
  have hN : (0 : ℝ) < 1000 * k := by positivity
  rw [inv_pow]
  have e : ((1000 * (k : ℝ)) ^ 12)⁻¹ * (((1000 * (k : ℝ)) ^ 20)⁻¹ / (k : ℝ)) / 256 =
      ((1000 * (k : ℝ)) ^ 32 * (256 * (k : ℝ)))⁻¹ := by
    field_simp
  rw [e]
  apply inv_anti₀ (by positivity)
  have h2 : 256 * (k : ℝ) ≤ (1000 * k) ^ 2 := by nlinarith
  calc (1000 * (k : ℝ)) ^ 32 * (256 * k) ≤ (1000 * k) ^ 32 * (1000 * k) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1000 * k) ^ 34 := by ring

omit hk in
lemma complTol_ge : (N_prec k)⁻¹ ^ 40 ≤ complTol k := by
  unfold complTol; rw [N_prec_eq, inv_pow]

lemma complTol_pos : 0 < complTol k := by
  unfold complTol; have := kpos_real hk; positivity

lemma tightTol_ge : (N_prec k)⁻¹ ^ 36 ≤ tightTol k := by
  unfold tightTol tau_0_tol
  rw [N_prec_eq]
  have hx := one_le_k_real hk
  have hN : (1000 : ℝ) ≤ 1000 * k := by linarith
  have hNi : (1000 * (k : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [pow_succ]
  have h0 : 0 ≤ (1000 * (k : ℝ))⁻¹ ^ 35 := by positivity
  nlinarith

lemma tightTol_pos : 0 < tightTol k := by
  unfold tightTol tau_0_tol; rw [N_prec_eq]; have := kpos_real hk; positivity

lemma tightTol_le : tightTol k ≤ 1 / 4 := by
  unfold tightTol tau_0_tol
  rw [N_prec_eq]
  have hx := one_le_k_real hk
  have h1 : (1000 * (k : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : (1000 * (k : ℝ))⁻¹ ^ 35 ≤ 1 := pow_le_one₀ (by positivity) h1
  linarith

end Constants

/-! ## Section 9: Grant fractions -/

/-- Completion fractions: subsidy plus an equal share of the whole bank. -/
noncomputable def complFrac {k : ℕ} (p : Fin k → ℝ) : Fin k → ℝ :=
  LastScale.slotGrant k 1 p

/-- Tail-test fractions: the `k` grants share `1 - t`, and the last piece is the tail `t`. -/
noncomputable def tailFrac {k : ℕ} (p : Fin k → ℝ) (t : ℝ) : Fin (k + 1) → ℝ :=
  fun j => if h : j.val < k then LastScale.slotGrant k (1 - t) p ⟨j.val, h⟩ else t

lemma tailFrac_castSucc {k : ℕ} (p : Fin k → ℝ) (t : ℝ) (b : Fin k) :
    tailFrac p t b.castSucc = LastScale.slotGrant k (1 - t) p b := by
  simp [tailFrac]

lemma tailFrac_last {k : ℕ} (p : Fin k → ℝ) (t : ℝ) : tailFrac p t (Fin.last k) = t := by
  simp [tailFrac]

lemma slotGrant_facts {k : ℕ} (hk : 1 ≤ k) {G : BipOpenGraph (Fin k) (Fin k)}
    {σ : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {p : Fin k → ℝ}
    (hp : G.IsSupportingSubsidy σ M p) {s : ℝ} (hP : ∑ b, p b ≤ s) :
    (∀ b, 0 ≤ LastScale.slotGrant k s p b) ∧ ∑ b, LastScale.slotGrant k s p b = s := by
  obtain ⟨h1, h2, -, -⟩ := LastScale.slotGrant_properties (G := G) (A := σ) (M := M)
    (Fintype.card_fin k) hk hp hP
  exact ⟨h1, h2⟩

lemma tailFrac_facts {k : ℕ} (hk : 1 ≤ k) {G : BipOpenGraph (Fin k) (Fin k)}
    {σ : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {p : Fin k → ℝ}
    (hp : G.IsSupportingSubsidy σ M p) {t : ℝ} (ht : 0 ≤ t) (hP : ∑ b, p b ≤ 1 - t) :
    (∀ j, 0 ≤ tailFrac p t j) ∧ ∑ j, tailFrac p t j = 1 := by
  obtain ⟨h1, h2⟩ := slotGrant_facts hk hp hP
  refine ⟨fun j => ?_, ?_⟩
  · unfold tailFrac; split_ifs
    · exact h1 _
    · exact ht
  · rw [Fin.sum_univ_castSucc, tailFrac_last]
    simp only [tailFrac_castSucc]
    rw [h2]; ring

lemma slotGrant_eq_add {k : ℕ} (s : ℝ) (p : Fin k → ℝ) (b : Fin k) :
    LastScale.slotGrant k s p b = p b + (s - ∑ b', p b') / k := rfl

/-! ## Section 10: Physical facts of a passed tail test -/

lemma iUnion_castSucc_union_last {α : Type*} {k : ℕ} (S : Fin (k + 1) → Set α) :
    (⋃ b : Fin k, S b.castSucc) ∪ S (Fin.last k) = ⋃ j, S j := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨b, hb⟩ | h)
    · exact ⟨_, hb⟩
    · exact ⟨_, h⟩
  · rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last => exact Or.inr hj
    | cast b => exact Or.inl ⟨b, hj⟩

/-- Grants of a tail test. -/
noncomputable def tailGrants {k : ℕ} (bank : Chart) (y : Fin (k + 1) → ℝ) (b : Fin k) : Chart :=
  bank.restrict (cutBox y b.castSucc)

/-- Tail (or remainder) of a tail test. -/
noncomputable def tailChart {k : ℕ} (bank : Chart) (y : Fin (k + 1) → ℝ) : Chart :=
  bank.restrict (cutBox y (Fin.last k))

lemma tail_partition {k : ℕ} {bank : Chart} (hbank : bank.Valid) (y : Fin (k + 1) → ℝ) :
    (∀ b, (tailGrants bank y b).Valid) ∧ (tailChart bank y).Valid ∧
    (Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (tailGrants bank y b₁).toSet (tailGrants bank y b₂).toSet) ∧
    (∀ b, Disjoint (tailGrants bank y b).toSet (tailChart bank y).toSet) ∧
    (⋃ b, (tailGrants bank y b).toSet) ∪ (tailChart bank y).toSet = bank.toSet := by
  refine ⟨fun b => bank.restrict_valid hbank _, bank.restrict_valid hbank _, ?_, ?_, ?_⟩
  · intro b₁ b₂ hne
    exact bank.restrict_disjoint (cutBox_disjoint y (fun h => hne (Fin.castSucc_injective _ h)))
  · intro b
    exact bank.restrict_disjoint (cutBox_disjoint y (Fin.castSucc_lt_last b).ne)
  · unfold tailGrants tailChart
    rw [iUnion_castSucc_union_last (fun j => (bank.restrict (cutBox y j)).toSet)]
    exact iUnion_restrict_cutBox (Nat.succ_pos k) y hbank

/-- Common hypotheses of the cheap exits. -/
structure ExitCtx {n k : ℕ} (V : Fin n → CakeValuation) (bank : Chart)
    (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : Prop where
  hk : 1 ≤ k
  hbank : bank.Valid
  hbvals : SegValsOf V buyers bank bankVals
  hpos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet
  hM₀ : G.IsPerfectMatching M₀
  hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤ tauParam k * (V (buyers a)).val bank.toSet

namespace ExitCtx

variable {n k : ℕ} {V : Fin n → CakeValuation} {bank : Chart} {bankVals : Fin k → List ℝ}
  {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
  {M₀ : Fin k ≃ Fin k} (C : ExitCtx V bank bankVals buyers G scores M₀)
include C

lemma β_eq (a : Fin k) : bankTot bankVals a = (V (buyers a)).val bank.toSet :=
  bankTot_eq C.hbank C.hbvals a

lemma β_pos (a : Fin k) : 0 < bankTot bankVals a := by rw [C.β_eq]; exact C.hpos a

lemma σ_short (a : Fin k) :
    G.rowShortfall (normTable bankVals scores) M₀ a ≤ tauParam k := by
  have hβ := C.β_pos a
  refine rowShortfall_le_of_forall (tauParam_pos' C.hk).le fun l hl => ?_
  have h := G.sub_le_rowShortfall scores M₀ hl
  have h2 := (h.trans (C.hshort a))
  rw [← C.β_eq] at h2
  unfold normTable
  rw [← sub_div, div_le_iff₀ hβ]
  linarith

/-- The facts of the model at the pruning threshold. -/
lemma model :
    G.IsPerfectMatching (modelMatching G (normTable bankVals scores) M₀) ∧
    (∀ a, (a, modelMatching G (normTable bankVals scores) M₀ a) ∉
      prunedEdges G (normTable bankVals scores) (pruneThr k)) ∧
    prunedEdges G (normTable bankVals scores) (pruneThr k) ⊆ G.edges ∧
    G.IsSupportingSubsidy (normTable bankVals scores) (modelMatching G (normTable bankVals scores) M₀)
      (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) ∧
    (∀ a b, (a, b) ∈ prunedEdges G (normTable bankVals scores) (pruneThr k) →
      pruneThr k / (k : ℝ) ≤ BipOpenGraph.supportSlack (normTable bankVals scores)
        (modelMatching G (normTable bankVals scores) M₀)
        (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) a b) ∧
    ∑ b, modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k) b ≤ 1 / 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := model_spec C.hk C.hM₀ (tauParam_pos' C.hk).le C.σ_short
    (pruneThr_pos C.hk)
  exact ⟨h1, h2, h3, h4, h5, h6.trans (cube_bound_le C.hk)⟩

/-- A passed tail test: the readings bound the leads and the tail. -/
lemma tail_pass {t θ : ℝ} (r : Fin k) (d : PayTestData k (k + 1))
    (hd : PayTestPost V bank bankVals buyers G r
      (tailFrac (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) t)
      Fin.castSucc (Fin.last k) d)
    (hdev : ∀ e ∈ G.edges, ¬ θ < |d.obs e.1 e.2 / bankTot bankVals e.1 -
      LastScale.slotGrant k (1 - t)
        (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) e.2|)
    (hdevT : ∀ a, ¬ θ < |(d.lastVals a).sum / bankTot bankVals a - t|) :
    (∀ a b, (a, b) ∈ G.edges → d.obs a b = (V (buyers a)).val (tailGrants bank d.y b).toSet) ∧
    (∀ a, (t - θ) * (V (buyers a)).val bank.toSet ≤ (V (buyers a)).val (tailChart bank d.y).toSet ∧
      (V (buyers a)).val (tailChart bank d.y).toSet ≤ (t + θ) * (V (buyers a)).val bank.toSet) ∧
    (∀ a b, (a, b) ∈ G.edges →
      (V (buyers a)).val bank.toSet *
        (BipOpenGraph.supportSlack (normTable bankVals scores)
          (modelMatching G (normTable bankVals scores) M₀)
          (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) a b - 2 * θ) ≤
      (scores a (modelMatching G (normTable bankVals scores) M₀ a) +
          d.obs a (modelMatching G (normTable bankVals scores) M₀ a)) -
        (scores a b + d.obs a b)) := by
  obtain ⟨hMe, -, -, hsupp, -, -⟩ := C.model
  obtain ⟨-, hobs, hlv⟩ := hd
  refine ⟨hobs, fun a => ?_, fun a b hab => ?_⟩
  · have hβ := C.β_pos a
    have hsum := sum_segVals_eq_val (bank.restrict_valid C.hbank _) hlv a
    have h := abs_le.mp (le_of_not_gt (hdevT a))
    rw [hsum, C.β_eq] at h
    rw [C.β_eq] at hβ
    constructor
    · have := h.1
      rw [le_sub_iff_add_le, le_div_iff₀ hβ] at this
      unfold tailChart; linarith
    · have := h.2
      rw [sub_le_iff_le_add, div_le_iff₀ hβ] at this
      unfold tailChart; linarith
  · have h := pay_core (σ := normTable bankVals scores) (scores := scores)
      (β := bankTot bankVals) (obs := d.obs) C.β_pos (fun a b => rfl) hMe
      (x := LastScale.slotGrant k (1 - t)
        (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)))
      (fun b => slotGrant_eq_add _ _ b)
      (fun a' b' hab' => le_of_not_gt (hdev (a', b') hab')) hab
    rw [C.β_eq] at h
    exact h

end ExitCtx

/-! ## Section 11: The three cheap exits and the tightened state -/

/-- State after the shortfall tightener: the first quarter (in reference measure) is granted by
supporting subsidies, and the remaining three quarters `rem` carry an entrance shortfall at most
`τ_0 = (1000 k)^{-35}` of their value. -/
structure TightState (k : ℕ) where
  preGrants : Fin k → Chart
  rem : Chart
  remVals : Fin k → List ℝ
  table : Fin k → Fin k → ℝ
  M : Fin k ≃ Fin k

/-- Validity of a tightened state relative to the original bank and scores. -/
def TightState.Valid {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (scores : Fin k → Fin k → ℝ)
    (st : TightState k) : Prop :=
  (∀ b, (st.preGrants b).Valid) ∧ st.rem.Valid ∧
  (Pairwise fun b₁ b₂ : Fin k => Disjoint (st.preGrants b₁).toSet (st.preGrants b₂).toSet) ∧
  (∀ b, Disjoint (st.preGrants b).toSet st.rem.toSet) ∧
  (⋃ b, (st.preGrants b).toSet) ∪ st.rem.toSet = bank.toSet ∧
  SegValsOf V buyers st.rem st.remVals ∧
  (∀ a b, (a, b) ∈ G.edges →
    st.table a b = scores a b + (V (buyers a)).val (st.preGrants b).toSet) ∧
  G.IsPerfectMatching st.M ∧
  (∀ a, G.rowShortfall st.table st.M a ≤ tau_0_tol 35 k * (V (buyers a)).val st.rem.toSet) ∧
  (∀ a, (V (buyers a)).val bank.toSet / 2 ≤ (V (buyers a)).val st.rem.toSet)

/-- Result of the cheap-exit stage: a verified trial outcome, or the tightened state. -/
inductive Step1Result (k : ℕ)
  | exit (out : TrialOutcome k)
  | proceed (st : TightState k)

/-- The pruning payment applies when some incidence has forcing loss at least `h_P` and either the
survivors are not elementary or the pruned batch has at least `batchThr` incidences. -/
def PruneApplies {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (D : Finset (Fin k × Fin k))
    (batchThr : ℝ) : Prop :=
  D.Nonempty ∧ (¬ (survivorGraph G D).IsElementary ∨ batchThr ≤ (D.card : ℝ))

/-- Extra charge information of a continuation exit: the size of its deleted batch. -/
def ContExtra {k : ℕ} (batchThr : ℝ) (G : BipOpenGraph (Fin k) (Fin k)) :
    TrialOutcome k → Prop
  | .continuation _ _ _ G' _ _ => batchThr ≤ (G.numEdges : ℝ) - (G'.numEdges : ℝ)
  | _ => True

/-- Postcondition of the cheap-exit stage. -/
def Step1Post {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (batchThr : ℝ) : Step1Result k → Prop
  | .exit out =>
      OutcomeSem TrialToolkit.TK.c_r_trial TrialToolkit.TK.c_gap_trial
        TrialToolkit.TK.C_ref_trial 10 V buyers G bank scores out ∧
      ContExtra batchThr G out
  | .proceed st =>
      st.Valid V buyers G bank scores ∧
      ¬ PruneApplies G (prunedEdges G (normTable bankVals scores) (pruneThr k)) batchThr

open scoped Classical in
/-- A tail test: cut `k` grants of share `1 - t` and a tail of share `t`, read them, and either
leave through a measured division or apply `onPass`. -/
noncomputable def tailTest {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k) (r : Fin k) (p : Fin k → ℝ) (t θ : ℝ)
    (onPass : PayTestData k (k + 1) → Step1Result k) : RWTree n (Step1Result k) :=
  (payTest bank bankVals buyers G r (tailFrac p t) Fin.castSucc (Fin.last k)).bind fun d =>
    if h : ∃ e ∈ G.edges,
        θ < |d.obs e.1 e.2 / bankTot bankVals e.1 - LastScale.slotGrant k (1 - t) p e.2| then
      (measuredExit bank bankVals buyers G scores M₀ (cutBox d.y (Classical.choose h).2.castSucc)
        (Classical.choose h).1 r θ).map Step1Result.exit
    else if h' : ∃ a, θ < |(d.lastVals a).sum / bankTot bankVals a - t| then
      (measuredExit bank bankVals buyers G scores M₀ (cutBox d.y (Fin.last k))
        (Classical.choose h') r θ).map Step1Result.exit
    else .pure (onPass d)

open scoped Classical in
/-- Outcome of a passed pruning payment: a graph division if the survivors are not elementary,
and otherwise a continuation that deletes the pruned batch. -/
noncomputable def pruneOutcome {k : ℕ} (bank : Chart) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (D : Finset (Fin k × Fin k))
    (d : PayTestData k (k + 1)) : Step1Result k :=
  if ¬ (survivorGraph G D).IsElementary then
    .exit (.division (tailGrants bank d.y) (tailChart bank d.y) d.lastVals
      (fun a b => scores a b + d.obs a b) (survivorGraph G D) M (fun _ _ => 0) 1 .graph)
  else
    .exit (.continuation (tailGrants bank d.y) (tailChart bank d.y) d.lastVals
      (survivorGraph G D) (fun a b => scores a b + d.obs a b) M)

/-- Outcome of a passed tightener: the tightened state. -/
noncomputable def tightOutcome {k : ℕ} (bank : Chart) (scores : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (d : PayTestData k (k + 1)) : Step1Result k :=
  .proceed ⟨tailGrants bank d.y, tailChart bank d.y, d.lastVals,
    fun a b => scores a b + d.obs a b, M⟩

open scoped Classical in
/-- **The cheap exits at the last scale.**
1. Completion check: the reference buyer `r` cuts the whole bank into the subsidy-supported grants
   of the model; if the open readings make the model matching an exact favorite, complete.
   A reading off by more than `(1000 k)^{-40}` gives a measured division.
2. Pruning payment: if some incidence has forcing loss at least `h_P = (1000 k)^{-20}` and either
   the survivors are not elementary or at least `batchThr` incidences are pruned, pay them from a
   tail of share `h_P / (64 k)`: a graph division or a continuation (or a measured division).
3. Shortfall tightener: grant the first quarter by the model and keep the remaining three quarters
   with entrance shortfall at most `(1000 k)^{-35}` of their value (or a measured division). -/
noncomputable def runLastStep1 {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k) (r : Fin k) (batchThr : ℝ) : RWTree n (Step1Result k) :=
  let σ := normTable bankVals scores
  let M := modelMatching G σ M₀
  let p := modelSubsidy G σ M₀ (pruneThr k)
  let D := prunedEdges G σ (pruneThr k)
  (payTest bank bankVals buyers G r (complFrac p) id r).bind fun d =>
    if ∀ a b, (a, b) ∈ G.edges → scores a b + d.obs a b ≤ scores a (M a) + d.obs a (M a) then
      .pure (.exit (.completion (fun b => bank.restrict (cutBox d.y b)) M))
    else if h : ∃ e ∈ G.edges, complTol k < |d.obs e.1 e.2 / bankTot bankVals e.1 - complFrac p e.2| then
      (measuredExit bank bankVals buyers G scores M₀ (cutBox d.y (Classical.choose h).2)
        (Classical.choose h).1 r (complTol k)).map Step1Result.exit
    else if PruneApplies G D batchThr then
      tailTest bank bankVals buyers G scores M₀ r p (pruneTail k) (pruneTol k)
        (pruneOutcome bank G scores M D)
    else
      tailTest bank bankVals buyers G scores M₀ r p (3 / 4) (tightTol k) (tightOutcome bank scores M)

/-- Query bound of the cheap-exit stage. -/
def step1Bound (k e : ℕ) : ℕ := 4 * e + 16 * k + 3

theorem tailTest_spec {n k : ℕ} {V : Fin n → CakeValuation} {bank : Chart}
    {bankVals : Fin k → List ℝ} {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k}
    (C : ExitCtx V bank bankVals buyers G scores M₀) (r : Fin k) {t θ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4)
    (hθ : (1000 * (k : ℝ)) ^ (-(TrialToolkit.TK.c_gap_trial : ℤ)) ≤ θ)
    (onPass : PayTestData k (k + 1) → Step1Result k) (post : Step1Result k → Prop)
    (hexit : ∀ out, OutcomeSem TrialToolkit.TK.c_r_trial TrialToolkit.TK.c_gap_trial
      TrialToolkit.TK.C_ref_trial 10 V buyers G bank scores out → IsDivisionOutcome out →
      post (.exit out))
    (hpass : ∀ d, PayTestPost V bank bankVals buyers G r
        (tailFrac (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) t)
        Fin.castSucc (Fin.last k) d →
      (∀ e ∈ G.edges, ¬ θ < |d.obs e.1 e.2 / bankTot bankVals e.1 -
        LastScale.slotGrant k (1 - t)
          (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) e.2|) →
      (∀ a, ¬ θ < |(d.lastVals a).sum / bankTot bankVals a - t|) →
      post (onPass d)) :
    RWTree.Spec V post (2 * G.numEdges + 11 * k + 3)
      (tailTest bank bankVals buyers G scores M₀ r
        (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) t θ onPass) := by
  classical
  set p := modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k) with hp_def
  obtain ⟨-, -, -, hsupp, -, hP⟩ := C.model
  have hPt : ∑ b, p b ≤ 1 - t := by rw [← hp_def] at hP; linarith
  obtain ⟨hf0, hf1⟩ := tailFrac_facts C.hk hsupp ht0 hPt
  have hq : 2 * G.numEdges + 11 * k + 3 = (3 * (k + 1) + 2 * G.numEdges + 2 * k) + 6 * k := by
    ring
  rw [hq]
  refine (payTest_spec V bank bankVals buyers G r (tailFrac p t) Fin.castSucc (Fin.last k)
    C.hbank C.hbvals hf0 hf1.le).bind fun d hd => ?_
  have hβr := C.β_pos r
  have hy := hd.1
  have hβ0 : 0 ≤ bankTot bankVals r := hβr.le
  split_ifs with h h'
  · -- a grant reading deviates
    obtain ⟨he, hgt⟩ := Classical.choose_spec h
    set e := Classical.choose h
    have hobs := hd.2.1 e.1 e.2 he
    have href := cutBox_ref_val C.hbank (C.β_eq r) hf0 hf1 hy e.2.castSucc
    rw [tailFrac_castSucc] at href
    refine ((measuredExit_spec C.hk (by norm_num) V bank bankVals buyers G scores M₀ C.hbank
      C.hbvals C.hpos C.hM₀ C.hshort (boxLo_le_boxHi hβ0 hf0 hy _) rfl hθ ?_).map
        fun out hout => hexit out hout.1 hout.2)
    rw [href, ← C.β_eq, ← C.β_eq, ← hobs, mul_div_cancel_right₀ _ hβr.ne']
    exact hgt.le
  · -- the tail reading deviates
    have hgt := Classical.choose_spec h'
    set a := Classical.choose h'
    have hsum := sum_segVals_eq_val (bank.restrict_valid C.hbank _) hd.2.2 a
    have href := cutBox_ref_val C.hbank (C.β_eq r) hf0 hf1 hy (Fin.last k)
    rw [tailFrac_last] at href
    refine ((measuredExit_spec C.hk (by norm_num) V bank bankVals buyers G scores M₀ C.hbank
      C.hbvals C.hpos C.hM₀ C.hshort (boxLo_le_boxHi hβ0 hf0 hy _) rfl hθ ?_).map
        fun out hout => hexit out hout.1 hout.2).mono_budget (by omega)
    rw [href, ← C.β_eq, ← C.β_eq, ← hsum, mul_div_cancel_right₀ _ hβr.ne']
    exact hgt.le
  · push Not at h h'
    exact .pure (hpass d hd (fun e he => not_lt.mpr (h e he)) (fun a => not_lt.mpr (h' a)))

namespace ExitCtx

variable {n k : ℕ} {V : Fin n → CakeValuation} {bank : Chart} {bankVals : Fin k → List ℝ}
  {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
  {M₀ : Fin k ≃ Fin k} (C : ExitCtx V bank bankVals buyers G scores M₀)
include C

/-- A passed pruning payment is a valid graph division or a valid continuation. -/
lemma prune_pass (batchThr : ℝ) (r : Fin k) (d : PayTestData k (k + 1))
    (happ : PruneApplies G (prunedEdges G (normTable bankVals scores) (pruneThr k)) batchThr)
    (hd : PayTestPost V bank bankVals buyers G r
      (tailFrac (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) (pruneTail k))
      Fin.castSucc (Fin.last k) d)
    (hdev : ∀ e ∈ G.edges, ¬ pruneTol k < |d.obs e.1 e.2 / bankTot bankVals e.1 -
      LastScale.slotGrant k (1 - pruneTail k)
        (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) e.2|)
    (hdevT : ∀ a, ¬ pruneTol k < |(d.lastVals a).sum / bankTot bankVals a - pruneTail k|) :
    Step1Post V buyers G bank bankVals scores batchThr
      (pruneOutcome bank G scores (modelMatching G (normTable bankVals scores) M₀)
        (prunedEdges G (normTable bankVals scores) (pruneThr k)) d) := by
  classical
  obtain ⟨hMe, hMD, hDG, hsupp, hslackD, -⟩ := C.model
  obtain ⟨hobs, htail, hlead⟩ := C.tail_pass r d hd hdev hdevT
  set σ := normTable bankVals scores
  set M := modelMatching G σ M₀
  set p := modelSubsidy G σ M₀ (pruneThr k)
  set D := prunedEdges G σ (pruneThr k)
  obtain ⟨hgv, htv, hgd, hgt, hun⟩ := tail_partition C.hbank d.y
  have hk := C.hk
  have hτ := tauParam_pos' hk
  have hθ0 := pruneTol_pos hk
  have hgap := prune_lead_gap hk
  have hfit := prune_short_fit hk
  have hhalf := pruneTol_le_half_tail hk
  have hslack0 : ∀ a b, (a, b) ∈ G.edges → 0 ≤ BipOpenGraph.supportSlack σ M p a b :=
    fun a b hab => G.supportSlack_nonneg hsupp hab
  have hG'sub : (survivorGraph G D).edges ⊆ G.edges := Finset.sdiff_subset
  have hG'mem : ∀ a b, (a, b) ∈ (survivorGraph G D).edges ↔ (a, b) ∈ G.edges ∧ (a, b) ∉ D :=
    fun a b => Finset.mem_sdiff
  have hM' : (survivorGraph G D).IsPerfectMatching M := fun a => (hG'mem _ _).mpr ⟨hMe a, hMD a⟩
  have htailpos : ∀ a, 0 < (V (buyers a)).val (tailChart bank d.y).toSet := by
    intro a
    have h1 := (htail a).1
    have hpos := C.hpos a
    have : 0 < (pruneTail k - pruneTol k) * (V (buyers a)).val bank.toSet :=
      mul_pos (by linarith [pruneTail_pos hk]) hpos
    linarith
  -- the renewed shortfall on survivors is within `τ` of the tail
  have hshort' : ∀ a, (survivorGraph G D).rowShortfall (fun a b => scores a b + d.obs a b) M a ≤
      tauParam k * (V (buyers a)).val (tailChart bank d.y).toSet := by
    intro a
    refine rowShortfall_le_of_forall (mul_nonneg hτ.le ((V (buyers a)).val_nonneg _)) fun b hb => ?_
    have hab := hG'sub hb
    have h1 := hlead a b hab
    have h2 := hslack0 a b hab
    have hpos := C.hpos a
    have h3 := (htail a).1
    have h4 : (V (buyers a)).val bank.toSet *
        (BipOpenGraph.supportSlack σ M p a b - 2 * pruneTol k) ≥
        -(2 * pruneTol k) * (V (buyers a)).val bank.toSet := by nlinarith
    have h5 : 2 * pruneTol k * (V (buyers a)).val bank.toSet ≤
        tauParam k * ((pruneTail k - pruneTol k) * (V (buyers a)).val bank.toSet) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfit hpos.le
    have h6 : tauParam k * ((pruneTail k - pruneTol k) * (V (buyers a)).val bank.toSet) ≤
        tauParam k * (V (buyers a)).val (tailChart bank d.y).toSet :=
      mul_le_mul_of_nonneg_left h3 hτ.le
    linarith
  -- the pruned leads
  have hlead' : ∀ a b, (a, b) ∈ D →
      12 * (V (buyers a)).val (tailChart bank d.y).toSet <
        (scores a (M a) + d.obs a (M a)) - (scores a b + d.obs a b) := by
    intro a b hD
    have hab := hDG hD
    have h1 := hlead a b hab
    have h2 := hslackD a b hD
    have hpos := C.hpos a
    have h3 := (htail a).2
    have h4 : (V (buyers a)).val bank.toSet * (pruneThr k / k - 2 * pruneTol k) ≤
        (V (buyers a)).val bank.toSet *
          (BipOpenGraph.supportSlack σ M p a b - 2 * pruneTol k) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    have h5 : 12 * ((pruneTail k + pruneTol k) * (V (buyers a)).val bank.toSet) <
        (V (buyers a)).val bank.toSet * (pruneThr k / k - 2 * pruneTol k) := by
      rw [← mul_assoc, mul_comm ((V (buyers a)).val bank.toSet)]
      exact mul_lt_mul_of_pos_right (by linarith) hpos
    linarith
  have hobsG : ∀ a b, (a, b) ∈ (survivorGraph G D).edges →
      (fun a b => scores a b + d.obs a b) a b =
        scores a b + (V (buyers a)).val (tailGrants bank d.y b).toSet :=
    fun a b hb => by simp only; rw [hobs a b (hG'sub hb)]
  have hDne : D.Nonempty := happ.1
  have hcardlt : (survivorGraph G D).numEdges < G.numEdges := by
    unfold BipOpenGraph.numEdges survivorGraph
    rw [Finset.card_sdiff_of_subset hDG]
    have := Finset.card_pos.mpr hDne
    have := Finset.card_le_card hDG
    omega
  unfold pruneOutcome
  split_ifs with hel
  · -- continuation
    refine ⟨⟨hgv, htv, htailpos, hgd, hgt, hun, hd.2.2, hobsG, hG'sub, hcardlt, hM', hshort', ?_⟩, ?_⟩
    · intro a b hab hnot
      have hD : (a, b) ∈ D := by
        by_contra hD; exact hnot ((hG'mem a b).mpr ⟨hab, hD⟩)
      have h := hlead' a b hD
      rw [hobs a b hab, hobs a (M a) (hMe a)] at h
      exact h
    · rcases happ.2 with h | h
      · exact absurd hel h
      · show batchThr ≤ (G.numEdges : ℝ) - ((survivorGraph G D).numEdges : ℝ)
        have : ((survivorGraph G D).numEdges : ℝ) = (G.numEdges : ℝ) - (D.card : ℝ) := by
          unfold BipOpenGraph.numEdges survivorGraph
          rw [Finset.card_sdiff_of_subset hDG, Nat.cast_sub (Finset.card_le_card hDG)]
        rw [this]
        linarith
  · -- graph division
    have hzero := UnspentAccount.zero_valid (c_r := TrialToolkit.TK.c_r_trial)
      (C_ref := TrialToolkit.TK.C_ref_trial) hk htv (G := survivorGraph G D)
      (scores := fun a b => scores a b + d.obs a b) (v := fun a => V (buyers a)) hM' hshort'
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hzero
    refine ⟨⟨hgv, htv, hgd, hgt, hun, hd.2.2, hobsG, hG'sub, ?_, z1, z2, z3, z4, z5, z6, ?_⟩,
      trivial⟩
    · intro a b hab hnot
      have hD : (a, b) ∈ D := by
        by_contra hD; exact hnot ((hG'mem a b).mpr ⟨hab, hD⟩)
      refine ⟨M a, hM' a, ?_⟩
      have h := hlead' a b hD
      have hp := (htailpos a).le
      rw [hobs a b hab, hobs a (M a) (hMe a)] at h
      linarith
    · refine ⟨fun a => ?_, hel, ?_⟩
      · have hw : (fun r : Fin (tailChart bank d.y).segs.length =>
            1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin (tailChart bank d.y).segs.length) =>
              (0 : ℝ)) b r) = fun _ => 1 := by funext r; simp
        simp only
        rw [hw, stepIntegral_const htv, one_mul]
        exact htailpos a
      · rw [numLogicalAtoms_eq_one_of_const (tailChart bank d.y) (fun _ => (0 : ℝ))]
        exact one_le_atomBound k 10

/-- A passed tightener is a valid tightened state. -/
lemma tight_pass (r : Fin k) (d : PayTestData k (k + 1))
    (hd : PayTestPost V bank bankVals buyers G r
      (tailFrac (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) (3 / 4))
      Fin.castSucc (Fin.last k) d)
    (hdev : ∀ e ∈ G.edges, ¬ tightTol k < |d.obs e.1 e.2 / bankTot bankVals e.1 -
      LastScale.slotGrant k (1 - 3 / 4)
        (modelSubsidy G (normTable bankVals scores) M₀ (pruneThr k)) e.2|)
    (hdevT : ∀ a, ¬ tightTol k < |(d.lastVals a).sum / bankTot bankVals a - 3 / 4|) :
    (TightState.Valid V buyers G bank scores
      ⟨tailGrants bank d.y, tailChart bank d.y, d.lastVals,
        fun a b => scores a b + d.obs a b, modelMatching G (normTable bankVals scores) M₀⟩) := by
  obtain ⟨hMe, -, -, hsupp, -, -⟩ := C.model
  obtain ⟨hobs, htail, hlead⟩ := C.tail_pass r d hd hdev hdevT
  set σ := normTable bankVals scores
  set M := modelMatching G σ M₀
  set p := modelSubsidy G σ M₀ (pruneThr k)
  obtain ⟨hgv, htv, hgd, hgt, hun⟩ := tail_partition C.hbank d.y
  have hk := C.hk
  have hθ := tightTol_le hk
  have hθ0 := tightTol_pos hk
  have hτ0 : 0 ≤ tau_0_tol 35 k := by unfold tau_0_tol; rw [N_prec_eq]; positivity
  have hrem : ∀ a, (V (buyers a)).val bank.toSet / 2 ≤ (V (buyers a)).val (tailChart bank d.y).toSet := by
    intro a
    have h1 := (htail a).1
    have hpos := C.hpos a
    have : (V (buyers a)).val bank.toSet / 2 ≤ (3 / 4 - tightTol k) * (V (buyers a)).val bank.toSet := by
      nlinarith
    linarith
  refine ⟨hgv, htv, hgd, hgt, hun, hd.2.2, fun a b hab => by simp only; rw [hobs a b hab],
    hMe, fun a => ?_, hrem⟩
  refine rowShortfall_le_of_forall (mul_nonneg hτ0 ((V (buyers a)).val_nonneg _)) fun b hab => ?_
  have h1 := hlead a b hab
  have h2 := G.supportSlack_nonneg hsupp hab
  have hpos := C.hpos a
  have h3 := hrem a
  have e : 2 * tightTol k = tau_0_tol 35 k / 2 := by unfold tightTol; ring
  have h4 : (V (buyers a)).val bank.toSet * (BipOpenGraph.supportSlack σ M p a b - 2 * tightTol k) ≥
      -(2 * tightTol k) * (V (buyers a)).val bank.toSet := by nlinarith
  have h5 : tau_0_tol 35 k / 2 * (V (buyers a)).val bank.toSet ≤
      tau_0_tol 35 k * (V (buyers a)).val (tailChart bank d.y).toSet := by
    have := mul_le_mul_of_nonneg_left h3 hτ0
    linarith
  have h6 : -(2 * tightTol k) * (V (buyers a)).val bank.toSet =
      -(tau_0_tol 35 k / 2) * (V (buyers a)).val bank.toSet := by rw [e]
  simp only
  linarith

end ExitCtx

theorem runLastStep1_spec {n k : ℕ} (V : Fin n → CakeValuation) (bank : Chart)
    (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (r : Fin k) (batchThr : ℝ)
    (hk : 1 ≤ k) (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bankVals a =
      bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hpos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet) :
    RWTree.Spec V (Step1Post V buyers G bank bankVals scores batchThr) (step1Bound k G.numEdges)
      (runLastStep1 bank bankVals buyers G scores M₀ r batchThr) := by
  classical
  have C : ExitCtx V bank bankVals buyers G scores M₀ := ⟨hk, hbank, hbvals, hpos, hM₀, hshort⟩
  obtain ⟨hMe, -, -, hsupp, -, hP⟩ := C.model
  set σ := normTable bankVals scores
  set M := modelMatching G σ M₀
  set p := modelSubsidy G σ M₀ (pruneThr k)
  set D := prunedEdges G σ (pruneThr k)
  obtain ⟨hf0, hf1⟩ := slotGrant_facts (s := 1) hk hsupp (by linarith)
  have hq : step1Bound k G.numEdges =
      (3 * k + 2 * G.numEdges + 2 * k) + (2 * G.numEdges + 11 * k + 3) := by
    unfold step1Bound; ring
  rw [hq]
  refine (payTest_spec V bank bankVals buyers G r (complFrac p) id r hbank hbvals hf0
    hf1.le).bind fun d hd => ?_
  have hβr := C.β_pos r
  have hβ0 : 0 ≤ bankTot bankVals r := hβr.le
  have hy := hd.1
  have hexit : ∀ out, OutcomeSem TrialToolkit.TK.c_r_trial TrialToolkit.TK.c_gap_trial
      TrialToolkit.TK.C_ref_trial 10 V buyers G bank scores out → IsDivisionOutcome out →
      Step1Post V buyers G bank bankVals scores batchThr (.exit out) := by
    intro out hsem hdiv
    refine ⟨hsem, ?_⟩
    cases out <;> simp_all [IsDivisionOutcome, ContExtra]
  split_ifs with hEF hdev happ
  · -- exact completion
    refine .pure ⟨⟨fun b => bank.restrict_valid hbank _, fun b₁ b₂ hne =>
      bank.restrict_disjoint (cutBox_disjoint d.y hne), iUnion_restrict_cutBox (by omega) d.y hbank,
      hMe, fun a b hab => ?_⟩, trivial⟩
    have h := hEF a b hab
    rw [hd.2.1 a b hab, hd.2.1 a (M a) (hMe a)] at h
    exact h
  · -- the completion check measured a discrepancy
    obtain ⟨he, hgt⟩ := Classical.choose_spec hdev
    set e := Classical.choose hdev
    have hobs := hd.2.1 e.1 e.2 he
    have href := cutBox_ref_val hbank (C.β_eq r) hf0 hf1 hy e.2
    have hθ := cgap_le_of_inv_pow hk (by norm_num) (complTol_ge (k := k))
    refine ((measuredExit_spec hk (by norm_num) V bank bankVals buyers G scores M₀ hbank
      hbvals hpos hM₀ hshort (boxLo_le_boxHi hβ0 hf0 hy _) rfl hθ ?_).map
        fun out hout => hexit out hout.1 hout.2).mono_budget (by omega)
    rw [href, ← C.β_eq, ← C.β_eq, mul_div_cancel_right₀ _ hβr.ne']
    simp only [id] at hobs
    rw [← hobs]
    exact hgt.le
  · -- the pruning payment
    have hθ := cgap_le_of_inv_pow hk (by norm_num) (pruneTol_ge hk)
    exact tailTest_spec C r (pruneTail_pos hk).le ((pruneTail_le hk).trans (by norm_num)) hθ
      _ _ hexit fun d' hd' hdev' hdevT' => C.prune_pass batchThr r d' happ hd' hdev' hdevT'
  · -- the shortfall tightener
    have hθ := cgap_le_of_inv_pow hk (by norm_num) (tightTol_ge hk)
    exact tailTest_spec C r (by norm_num) le_rfl hθ _ _ hexit
      fun d' hd' hdev' hdevT' => ⟨C.tight_pass r d' hd' hdev' hdevT', happ⟩

/-! ## Section 12: Step 2 — stock, orientation and calibration on the remaining bank

The stock subroutines of Sections C.2–C.3 run on a `[0, 1]` slot against normalized valuations.
We run them on the remaining chart `rem` through the restricted profile
`a ↦ restrictValuation (V (buyers a)) rem` (relabeled to `Fin k` buyers), lift the queries back to
`rem` with `liftToChart` (`× 3` queries, independent of `rem.segs.length`), and relabel the buyers.
-/

/-- The unit slot `(0, 1]`. -/
def unitSlot : CakeSlot := ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

/-- Entrance bank of the remaining chart in its restricted coordinates. -/
noncomputable def remEntrance {k : ℕ} (remVals : Fin k → List ℝ) : EntranceBank k (Fin k) where
  bank := unitSlot
  buyerIdx := id
  rawBankVal a := if 0 < (remVals a).sum then (remVals a).sum else 1
  hRawPos a := by
    split_ifs with h
    · exact h
    · exact one_pos

/-- The restricted (relabeled) profile on the remaining chart. -/
noncomputable def remProfile {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (rem : Chart) : Fin k → CakeValuation :=
  fun a => rv (V (buyers a)) rem

lemma rv_unitSlot (v : CakeValuation) {rem : Chart} (hrem : rem.Valid) :
    (rv v rem).val unitSlot.toSet = v.val rem.toSet := by
  change (rv v rem).val (Set.Ioc 0 1) = _
  rw [val_Ioc_eq_val_Icc _ zero_le_one, rv_Icc_zero_one v hrem]

lemma remEntrance_validFor {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {rem : Chart} (hrem : rem.Valid) {remVals : Fin k → List ℝ}
    (hvals : SegValsOf V buyers rem remVals) (hpos : ∀ a, 0 < (V (buyers a)).val rem.toSet) :
    (remEntrance remVals).ValidFor (remProfile V buyers rem) := by
  intro a
  have hs := sum_segVals_eq_val hrem hvals a
  change (if 0 < (remVals a).sum then (remVals a).sum else 1) =
    (rv (V (buyers a)) rem).val unitSlot.toSet
  rw [rv_unitSlot _ hrem, ← hs, ite_eq_left (hs ▸ hpos a)]

/-- In the restricted coordinates, a normalized value is a value of `rem ∩ S` relative to `rem`. -/
lemma remEntrance_normVal {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {rem : Chart} (hrem : rem.Valid) {remVals : Fin k → List ℝ}
    (hvals : SegValsOf V buyers rem remVals) (hpos : ∀ a, 0 < (V (buyers a)).val rem.toSet)
    (a : Fin k) {S : Set ℝ} (hS : MeasurableSet S) :
    (remEntrance remVals).normVal (remProfile V buyers rem) a S =
      (V (buyers a)).val (rem.toSet ∩ S) / (V (buyers a)).val rem.toSet := by
  unfold EntranceBank.normVal
  rw [remEntrance_validFor hrem hvals hpos a]
  change (rv (V (buyers a)) rem).val S / (rv (V (buyers a)) rem).val unitSlot.toSet = _
  rw [rv_unitSlot _ hrem, rv_val _ _ hS]

/-- Normalized scores of the foreground pairs, `z s i = (v_i(P_s) - v_i(Q_s)) / c_i`. -/
noncomputable def zScore {k m : ℕ} (fgL fgR : Fin m → Fin k → ℝ) (c : Fin k → ℝ)
    (s : Fin m) (i : Fin k) : ℝ :=
  (fgL s i - fgR s i) / c i

open scoped Classical in
/-- The site property of Lemma C.2 for comparable stock (the conclusion of
`LastScale.comparable_stock_placement`). -/
def SitesProp {k m : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (z : Fin m → Fin k → ℝ) (η q : ℝ)
    (site₁ site₂ : Fin m → Fin k) : Prop :=
  ∀ (base : Fin k → Fin k → ℝ) (valP valQ : Fin m → Fin k → ℝ),
    (∀ s i, valP s i - valQ s i = z s i) →
    ∃ (e : Fin m → Bool) (hM : G.perfectMatchings.Nonempty),
      (min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (G.edges.filter (fun p : Fin k × Fin k =>
          G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
            (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).card ∨
        (G.filterEdges (fun p : Fin k × Fin k => ¬ G.HasForcingLossAtLeast hM
          (physPairTable base valP valQ site₁ site₂ e)
            (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).HasDivision) ∧
      (∀ i l, |physPairTable base valP valQ site₁ site₂ e i l -
          physPairTable base valP valQ site₁ site₂ (fun _ => false) i l| ≤ (m : ℝ) * q) ∧
      (∀ M₀ : Fin k ≃ Fin k,
        ∑ i : Fin k, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤
          ∑ i : Fin k, G.rowShortfall (physPairTable base valP valQ site₁ site₂ (fun _ => false))
            M₀ i + 2 * (k : ℝ) * ((m : ℝ) * q)) ∧
      (∀ M₀ ∈ G.perfectMatchings, ∀ S : ℝ,
        ∑ i : Fin k, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤ S →
        ∃ M ∈ G.perfectMatchings,
          G.IsSupportingSubsidy (physPairTable base valP valQ site₁ site₂ e) M
            (G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
              (G.edges.filter (fun p : Fin k × Fin k =>
                G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                  (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M) ∧
          (∀ i l, (i, l) ∈ G.edges.filter (fun p : Fin k × Fin k =>
                G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                  (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2) →
            η / (1000 * (k : ℝ) ^ 2) / (k : ℝ) ≤
              BipOpenGraph.supportSlack (physPairTable base valP valQ site₁ site₂ e) M
                (G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                  (G.edges.filter (fun p : Fin k × Fin k =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M) i l) ∧
          ∑ l : Fin k, G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
              (G.edges.filter (fun p : Fin k × Fin k =>
                G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                  (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M l ≤
            (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) ∧
          (S ≤ 1 / (1000 * (k : ℝ)) ^ 14 → (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) < 1 / 4))

open scoped Classical in
/-- Comparable-stock sites: chosen by Lemma C.2 whenever they exist. -/
noncomputable def chooseSites {k m : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (z : Fin m → Fin k → ℝ) (η q : ℝ) (dflt : Fin k) : (Fin m → Fin k) × (Fin m → Fin k) :=
  if h : ∃ site₁ site₂ : Fin m → Fin k, SitesProp G z η q site₁ site₂ then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (fun _ => dflt, fun _ => dflt)

lemma chooseSites_spec {k m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {z : Fin m → Fin k → ℝ} {η q : ℝ} (dflt : Fin k)
    (h : ∃ site₁ site₂ : Fin m → Fin k, SitesProp G z η q site₁ site₂) :
    SitesProp G z η q (chooseSites G z η q dflt).1 (chooseSites G z η q dflt).2 := by
  classical
  unfold chooseSites
  rw [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

lemma exists_sites {k m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} (hElem : G.IsElementary)
    (z : Fin m → Fin k → ℝ) {η q : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hRange : ∀ s : Fin m, ∃ i₁ i₂ : Fin k, η ≤ z s i₂ - z s i₁)
    (hzq : ∀ s i, |z s i| ≤ q) :
    ∃ site₁ site₂ : Fin m → Fin k, SitesProp G z η q site₁ site₂ :=
  LastScale.comparable_stock_placement G hElem (Fintype.card_fin k) (Fintype.card_fin k) z hη hη1
    hRange hzq

/-- Orientation of a fine pair: flip it so that its witness scores at least `q`. -/
noncomputable def fineOrient {k m : ℕ} (z : Fin m → Fin k → ℝ) (wit : Fin m → Fin k)
    (s : Fin m) (i : Fin k) : ℝ :=
  if 0 ≤ z s (wit s) then z s i else -z s i

/-- The threshold of Section F.4 for a fine pair: away from every oriented score by
`α = q / (30 (k + 1))`. -/
noncomputable def fineThreshold {k m : ℕ} (q : ℝ) (zo : Fin m → Fin k → ℝ) (s : Fin m) : ℝ :=
  if hq : 0 < q then Classical.choose (exists_fine_threshold_avoiding_scores hq (zo s)) else 0

lemma fineThreshold_spec {k m : ℕ} {q : ℝ} (hq : 0 < q) (zo : Fin m → Fin k → ℝ) (s : Fin m) :
    fineThreshold q zo s ∈ Set.Icc (q / 8) (q / 4) ∧
      (∀ i : Fin k, fineThresholdAlpha q k ≤ |zo s i - fineThreshold q zo s|) ∧
      (∀ i_ref : Fin k, zo s i_ref = 0 →
        ¬ (fineThreshold q zo s < zo s i_ref) ∧ zo s i_ref < fineThreshold q zo s) ∧
      (∀ i_wit : Fin k, q ≤ zo s i_wit → fineThreshold q zo s < zo s i_wit) := by
  unfold fineThreshold
  rw [dite_eq_left hq]
  have h := Classical.choose_spec (exists_fine_threshold_avoiding_scores hq (zo s))
  simpa using h

/-- Verified state after the Section F.4 preparation at the last scale. -/
inductive CalibratedLastState {k : ℕ} (P : StockParams (Fin k) (Fin k))
  /-- A stock slot failed the `F`-test: a discrepant slot read by every buyer. -/
  | discrepant (W : DiscrepantSlotWitness (Fin k))
  /-- Equal stock: no cutoff reserve and no foreground. -/
  | equal (S : PreparedStock P)
  /-- Some buyer is null on the cutoff reserve `C`. -/
  | nullReserve (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ) (i₀ : Fin k)
  /-- Comparable stock with all readers positive on `C`, and its Lemma C.2 sites. -/
  | comparable (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
      (site₁ site₂ : Fin S.numForeground → Fin k)
  /-- Fine stock whose calibration host is read below some reserve value. -/
  | excessReserve (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
      (zHost : Fin k → ℝ) (i₀ : Fin k)
  /-- Fine stock with oriented pairs, thresholds and the Lemma C.3 calibration prefix. -/
  | fine (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
      (thr : Fin S.numForeground → ℝ) (zHost : Fin k → ℝ) (cal : CalibrationPrefixResult (Fin k))

/-- Read both arms of every foreground pair in every buyer (`2 k` queries per pair). -/
noncomputable def readForeground {k : ℕ} (B : EntranceBank k (Fin k)) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) :
    RWTree k ((Fin S.numForeground → Fin k → ℝ) × (Fin S.numForeground → Fin k → ℝ)) :=
  (runFin S.numForeground fun s => B.evalSlotOnFinset (S.fgLeft s) Finset.univ).bind fun fgL =>
    (runFin S.numForeground fun s => B.evalSlotOnFinset (S.fgRight s) Finset.univ).map fun fgR =>
      (fgL, fgR)

open scoped Classical in
/-- The Section F.4 preparation in restricted coordinates (a tree on the `k` buyers). -/
noncomputable def calibrateInner {k : ℕ} (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) : RWTree k (CalibratedLastState P) :=
  (TrialToolkit.TK.prepareStockMemo B P).bind fun out =>
    match out with
    | .inl W => .pure (.discrepant W)
    | .inr S =>
        if S.kind = .equal then .pure (.equal S)
        else
          (readForeground B S).bind fun fg =>
            if h : ∃ i, S.bVal i = 0 then .pure (.nullReserve S fg.1 fg.2 (Classical.choose h))
            else if S.kind = .comparable then
              .pure (.comparable S fg.1 fg.2
                (chooseSites P.G (zScore fg.1 fg.2 S.bVal) P.η (2 * P.q) P.d_dep).1
                (chooseSites P.G (zScore fg.1 fg.2 S.bVal) P.η (2 * P.q) P.d_dep).2)
            else
              (B.evalSlotOnFinset S.specialSlots.calHostZ Finset.univ).bind fun zHost =>
                if h' : ∃ i, zHost i < S.bVal i then
                  .pure (.excessReserve S fg.1 fg.2 zHost (Classical.choose h'))
                else
                  (cutCalibrationPrefixTree B Finset.univ P.r_ref (Finset.mem_univ _)
                    S.specialSlots.calHostZ zHost S.bVal).map fun cal =>
                    .fine S fg.1 fg.2
                      (fineThreshold P.q (fineOrient (zScore fg.1 fg.2 S.bVal) S.fgWitness))
                      zHost cal

/-- **Step 2 (Section F.4 at the last scale).** Prepare the stock of Section C.2 on the remaining
chart `rem` with the parameters `P` (`m = P.m ≥ 1` stock size), read the foreground pairs, and
orient them: Lemma C.2 sites for comparable stock; oriented thresholds and the Lemma C.3
calibration prefix for fine stock. -/
noncomputable def runCalibratedLast {n k : ℕ} (buyers : Fin k ↪ Fin n) (rem : Chart)
    (remVals : Fin k → List ℝ) (P : StockParams (Fin k) (Fin k)) :
    RWTree n (CalibratedLastState P) :=
  relabel buyers (TrialToolkit.TK.liftToChart rem remVals (calibrateInner (remEntrance remVals) P))

/-- All foreground readings are the normalized values of the arms. -/
def FgRead {n k : ℕ} (B : EntranceBank n (Fin k)) (W : Fin n → CakeValuation)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) : Prop :=
  ∀ s i, fgL s i = B.normVal W i (S.fgLeft s).toSet ∧ fgR s i = B.normVal W i (S.fgRight s).toSet

/-- Postcondition of the Section F.4 preparation (in restricted, normalized coordinates). -/
def CalibratedPost {n k : ℕ} (B : EntranceBank n (Fin k)) (W : Fin n → CakeValuation)
    (P : StockParams (Fin k) (Fin k)) : CalibratedLastState P → Prop
  | .discrepant Wt => DiscrepantSlotValid B W P Wt
  | .equal S => PreparedStockValid B W P S ∧ S.kind = .equal
  | .nullReserve S fgL fgR i₀ =>
      PreparedStockValid B W P S ∧ S.kind ≠ .equal ∧ FgRead B W S fgL fgR ∧ S.bVal i₀ = 0
  | .comparable S fgL fgR site₁ site₂ =>
      PreparedStockValid B W P S ∧ S.kind = .comparable ∧ FgRead B W S fgL fgR ∧
      (∀ i, 0 < S.bVal i) ∧
      (P.G.IsElementary → P.η ≤ 1 →
        SitesProp P.G (zScore fgL fgR S.bVal) P.η (2 * P.q) site₁ site₂)
  | .excessReserve S fgL fgR zHost i₀ =>
      PreparedStockValid B W P S ∧ S.kind = .fine ∧ FgRead B W S fgL fgR ∧
      (∀ i, 0 < S.bVal i) ∧
      (∀ i, zHost i = B.normVal W i S.specialSlots.calHostZ.toSet) ∧ zHost i₀ < S.bVal i₀
  | .fine S fgL fgR thr zHost cal =>
      PreparedStockValid B W P S ∧ S.kind = .fine ∧ FgRead B W S fgL fgR ∧
      (∀ i, 0 < S.bVal i) ∧
      (∀ s, thr s ∈ Set.Icc (P.q / 8) (P.q / 4) ∧
        (∀ i, fineThresholdAlpha P.q k ≤
          |fineOrient (zScore fgL fgR S.bVal) S.fgWitness s i - thr s|) ∧
        (∀ i, P.q ≤ fineOrient (zScore fgL fgR S.bVal) S.fgWitness s i →
          thr s < fineOrient (zScore fgL fgR S.bVal) S.fgWitness s i)) ∧
      (∀ s, P.q ≤ fineOrient (zScore fgL fgR S.bVal) S.fgWitness s (S.fgWitness s)) ∧
      (∀ i, zHost i = B.normVal W i S.specialSlots.calHostZ.toSet) ∧
      (∀ i, S.bVal i ≤ zHost i) ∧
      cal.Z.toSet ⊆ S.specialSlots.calHostZ.toSet ∧
      (∀ i, cal.zVal i = B.normVal W i cal.Z.toSet) ∧
      B.normVal W cal.attainer cal.Z.toSet = S.bVal cal.attainer ∧
      (∀ i, S.bVal i ≤ B.normVal W i cal.Z.toSet) ∧
      0 < B.normVal W P.r_ref cal.Z.toSet ∧
      (cal.passed = true → ∀ i, S.bVal i ≤ B.normVal W i cal.Z.toSet ∧
        B.normVal W i cal.Z.toSet ≤ 2 * S.bVal i) ∧
      (cal.passed = false → ∃ w, 2 * S.bVal w < B.normVal W w cal.Z.toSet)

/-- Query bound of the inner preparation. -/
def calibrateInnerBound {k : ℕ} (P : StockParams (Fin k) (Fin k)) : ℕ :=
  4000 * k * P.m + 6 * P.G.numEdges + 6 * k * P.G.titleDeg P.d_dep + 2 * k * P.m + 3 * k

lemma readForeground_spec {k : ℕ} (B : EntranceBank k (Fin k)) (W : Fin k → CakeValuation)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    RWTree.Spec W (fun fg => FgRead B W S fg.1 fg.2) (2 * k * S.numForeground)
      (readForeground B S) := by
  have hL := spec_runFin (V := W) S.numForeground
    (fun s fn => ∀ j ∈ (Finset.univ : Finset (Fin k)), fn j = B.normVal W j (S.fgLeft s).toSet)
    (fun _ => (Finset.univ : Finset (Fin k)).card)
    (fun s => B.evalSlotOnFinset (S.fgLeft s) Finset.univ)
    (fun s => B.spec_evalSlotOnFinset W (S.fgLeft s) Finset.univ)
  have hR := spec_runFin (V := W) S.numForeground
    (fun s fn => ∀ j ∈ (Finset.univ : Finset (Fin k)), fn j = B.normVal W j (S.fgRight s).toSet)
    (fun _ => (Finset.univ : Finset (Fin k)).card)
    (fun s => B.evalSlotOnFinset (S.fgRight s) Finset.univ)
    (fun s => B.spec_evalSlotOnFinset W (S.fgRight s) Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at hL hR
  have hq : 2 * k * S.numForeground = S.numForeground * k + S.numForeground * k := by ring
  rw [hq]
  exact hL.bind fun fgL hfgL => hR.map fun fgR hfgR s i =>
    ⟨hfgL s i (Finset.mem_univ i), hfgR s i (Finset.mem_univ i)⟩

lemma zScore_ref {k : ℕ} {B : EntranceBank k (Fin k)} {W : Fin k → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid B W P S) {fgL fgR : Fin S.numForeground → Fin k → ℝ}
    (hfg : FgRead B W S fgL fgR) (s : Fin S.numForeground) :
    zScore fgL fgR S.bVal s P.r_ref = 0 := by
  unfold zScore
  rw [(hfg s P.r_ref).1, (hfg s P.r_ref).2, (hS.hFgRef s).1, (hS.hFgRef s).2, sub_self, zero_div]

lemma abs_zScore_wit {k : ℕ} {B : EntranceBank k (Fin k)} {W : Fin k → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} (hfg : FgRead B W S fgL fgR)
    (hpos : ∀ i, 0 < S.bVal i) {c : ℝ} (s : Fin S.numForeground)
    (h : c * S.bVal (S.fgWitness s) ≤
      |B.normVal W (S.fgWitness s) (S.fgLeft s).toSet -
        B.normVal W (S.fgWitness s) (S.fgRight s).toSet|) :
    c ≤ |zScore fgL fgR S.bVal s (S.fgWitness s)| := by
  unfold zScore
  rw [(hfg s _).1, (hfg s _).2, abs_div, abs_of_pos (hpos _), le_div_iff₀ (hpos _)]
  exact h

lemma calibrateInner_spec {k : ℕ} (B : EntranceBank k (Fin k)) (W : Fin k → CakeValuation)
    (hV : B.ValidFor W) (P : StockParams (Fin k) (Fin k)) :
    RWTree.Spec W (CalibratedPost B W P) (calibrateInnerBound P) (calibrateInner B P) := by
  classical
  have hPk : P.k = k := by rw [← P.hCardBuyer, Fintype.card_fin]
  have hstock := TrialToolkit.TK.prepareStockMemo_spec B hV P
  have hle1 : (∑ j : Fin k, ((P.G.readers j).image B.buyerIdx).card) ≤ P.G.numEdges := by
    rw [← P.G.sum_titleDeg]
    exact Finset.sum_le_sum fun j _ => Finset.card_image_le
  have hle2 : ((P.G.readers P.d_dep).image B.buyerIdx).card ≤ P.G.titleDeg P.d_dep :=
    Finset.card_image_le
  have hbound : (4000 * P.k * P.m +
      6 * (∑ j : Fin k, ((P.G.readers j).image B.buyerIdx).card) +
      6 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card) + (2 * k * P.m + 3 * k) ≤
      calibrateInnerBound P := by
    unfold calibrateInnerBound
    rw [hPk]
    have := Nat.mul_le_mul_left (6 * k) hle2
    omega
  refine (hstock.bind (q₂ := 2 * k * P.m + 3 * k) fun out hout => ?_).mono_budget hbound
  rcases out with Wt | S
  · exact .pure hout
  · dsimp only
    have hS : PreparedStockValid B W P S := hout
    by_cases heq : S.kind = .equal
    · rw [ite_eq_left heq]
      exact .pure ⟨hS, heq⟩
    · rw [ite_eq_right heq]
      have hfgm : S.numForeground = P.m := (hS.hNonemptyCutoff heq).2.2.1
      have hfgspec := (readForeground_spec B W S).mono_budget
        (show 2 * k * S.numForeground ≤ 2 * k * P.m by rw [hfgm])
      refine hfgspec.bind (q₂ := 3 * k) fun fg hfg => ?_
      split_ifs with hnull hcomp
      · exact .pure ⟨hS, heq, hfg, Classical.choose_spec hnull⟩
      · push Not at hnull
        have hpos : ∀ i, 0 < S.bVal i := fun i =>
          lt_of_le_of_ne (by rw [hS.hbVal i]; exact B.normVal_nonneg W i _) (hnull i).symm
        refine .pure ⟨hS, hcomp, hfg, hpos, fun hElem hη1 => ?_⟩
        apply chooseSites_spec
        obtain ⟨-, hfgC⟩ := hS.hComparable hcomp
        refine exists_sites hElem _ P.hη_pos hη1 (fun s => ?_) (fun s i => ?_)
        · obtain ⟨-, hwit, -⟩ := hfgC s
          have hw := abs_zScore_wit hfg hpos s hwit
          have hr := zScore_ref hS hfg s
          rcases le_total 0 (zScore fg.1 fg.2 S.bVal s (S.fgWitness s)) with h0 | h0
          · rw [abs_of_nonneg h0] at hw
            exact ⟨P.r_ref, S.fgWitness s, by rw [hr]; linarith⟩
          · rw [abs_of_nonpos h0] at hw
            exact ⟨S.fgWitness s, P.r_ref, by rw [hr]; linarith⟩
        · obtain ⟨hnear, -, -⟩ := hfgC s
          obtain ⟨h1, h2⟩ := hnear i
          unfold zScore
          rw [(hfg s i).1, (hfg s i).2, abs_div, abs_of_pos (hpos i), div_le_iff₀ (hpos i)]
          have := abs_sub_le (B.normVal W i (S.fgLeft s).toSet) (S.wMedian i)
            (B.normVal W i (S.fgRight s).toSet)
          rw [abs_sub_comm (S.wMedian i)] at this
          linarith
      · -- fine stock
        push Not at hnull
        have hpos : ∀ i, 0 < S.bVal i := fun i =>
          lt_of_le_of_ne (by rw [hS.hbVal i]; exact B.normVal_nonneg W i _) (hnull i).symm
        have hfine : S.kind = .fine := by
          cases hk : S.kind
          · exact absurd hk heq
          · exact absurd hk hcomp
          · rfl
        have hz := B.spec_evalSlotOnFinset W S.specialSlots.calHostZ Finset.univ
        rw [Finset.card_univ, Fintype.card_fin] at hz
        have hq3 : 3 * k = k + 2 * k := by ring
        rw [hq3]
        refine hz.bind (q₂ := 2 * k) fun zHost hzHost => ?_
        have hzHost' : ∀ i, zHost i = B.normVal W i S.specialSlots.calHostZ.toSet :=
          fun i => hzHost i (Finset.mem_univ i)
        split_ifs with hexc
        · exact .pure ⟨hS, hfine, hfg, hpos, hzHost', Classical.choose_spec hexc⟩
        · push Not at hexc
          have hcal := spec_cutCalibrationPrefixTree B W (Fintype.card_fin k) Finset.univ P.r_ref
            (Finset.mem_univ _) S.specialSlots.calHostZ zHost S.bVal
            (fun i _ => hpos i) (fun i _ => ⟨hzHost' i, hexc i⟩)
          refine hcal.map fun cal hc => ?_
          obtain ⟨c1, c2, -, c4, c5, c6, c7, c8⟩ := hc
          obtain ⟨-, hfgF⟩ := hS.hFine hfine
          refine ⟨hS, hfine, hfg, hpos, fun s => ?_, fun s => ?_, hzHost', hexc, c1, c2, c4,
            fun i => c5 i (Finset.mem_univ i), c6, fun hp i => c7 hp i (Finset.mem_univ i), ?_⟩
          · obtain ⟨t1, t2, -, t4⟩ := fineThreshold_spec P.hq_pos
              (fineOrient (zScore fg.1 fg.2 S.bVal) S.fgWitness) s
            exact ⟨t1, t2, t4⟩
          · have hw := abs_zScore_wit hfg hpos s (hfgF s).1
            unfold fineOrient
            split_ifs with h0
            · rwa [abs_of_nonneg h0] at hw
            · rw [abs_of_neg (lt_of_not_ge h0)] at hw; exact hw
          · intro hp
            obtain ⟨w, -, hw⟩ := c8 hp
            exact ⟨w, hw⟩

/-- Query bound of `runCalibratedLast`. -/
def calibratedBound {k : ℕ} (P : StockParams (Fin k) (Fin k)) : ℕ :=
  3 * calibrateInnerBound P

/-- **Specification of Step 2.** On the remaining chart `rem` (valid, recorded in `remVals`,
positive for every buyer), `runCalibratedLast` uses at most
`3 (4002 k m + 6 |G| + 6 k deg(d_dep) + 3 k)` queries and returns a `CalibratedLastState` satisfying
`CalibratedPost` in the coordinates of `rem` (normalized values `v_a(rem ∩ S) / v_a(rem)`). -/
theorem runCalibratedLast_spec {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (rem : Chart) (remVals : Fin k → List ℝ) (P : StockParams (Fin k) (Fin k))
    (hrem : rem.Valid) (hvals : SegValsOf V buyers rem remVals)
    (hpos : ∀ a, 0 < (V (buyers a)).val rem.toSet) :
    RWTree.Spec V (CalibratedPost (remEntrance remVals) (remProfile V buyers rem) P)
      (calibratedBound P) (runCalibratedLast buyers rem remVals P) := by
  unfold runCalibratedLast calibratedBound
  apply relabel_spec
  exact TrialToolkit.TK.liftToChart_spec (fun a => V (buyers a)) rem remVals hrem hvals
    (calibrateInner_spec (remEntrance remVals) (remProfile V buyers rem)
      (remEntrance_validFor hrem hvals hpos) P)

/-- With a minimum-degree depot the Step 2 cost is `O(k m + |G|)`. -/
theorem calibratedBound_le_of_minDegree {k : ℕ} (P : StockParams (Fin k) (Fin k))
    (hdep : ∀ l, P.G.titleDeg P.d_dep ≤ P.G.titleDeg l) :
    calibratedBound P ≤ 12015 * (k * P.m) + 36 * P.G.numEdges := by
  have h := LastScale.minDegree_depot_mul_le P.G hdep
  rw [Fintype.card_fin] at h
  have hkm : k ≤ k * P.m := Nat.le_mul_of_pos_right k P.hm1
  unfold calibratedBound calibrateInnerBound BipOpenGraph.numEdges at *
  have e : 3 * (4000 * k * P.m + 6 * P.G.edges.card + 6 * k * P.G.titleDeg P.d_dep +
      2 * k * P.m + 3 * k) = 12006 * (k * P.m) + 18 * P.G.edges.card +
        18 * (k * P.G.titleDeg P.d_dep) + 9 * k := by ring
  rw [e]
  omega

/-! ## Section 13: Default last-scale stock parameters and the combined preparation -/

/-- The precision base `x = (1000 k)^{-83}` of Appendix G.4. -/
noncomputable def xBase (k : ℕ) : ℝ := ((1000 * (k : ℝ))⁻¹) ^ 83

lemma xBase_pos {k : ℕ} (hk : 1 ≤ k) : 0 < xBase k := by
  unfold xBase; have := kpos_real hk; positivity

lemma xBase_le_one {k : ℕ} (hk : 1 ≤ k) : xBase k ≤ 1 := by
  unfold xBase
  have hx := one_le_k_real hk
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))

lemma xBase_le_pow_four {k : ℕ} (hk : 1 ≤ k) : xBase k ≤ ((1000 * (k : ℝ))⁻¹) ^ 4 := by
  unfold xBase
  have hx := one_le_k_real hk
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)

attribute [irreducible] xBase

/-- Comparable-stock scale `q = x^6`. -/
noncomputable def lastQ (k : ℕ) : ℝ := xBase k ^ 6

/-- Fine-stock scale `η = x^17`. -/
noncomputable def lastEta (k : ℕ) : ℝ := xBase k ^ 17

/-- Stock test tolerance `δ_raw = x^100`. -/
noncomputable def lastDelta (k : ℕ) : ℝ := xBase k ^ 100

/-- The mark fit of the stock: `2 δ_raw / η < F - δ_raw` with `q = x^6`, `η = x^17`,
`δ_raw = x^100` and `F = (1000 k)^{-3}`. -/
lemma last_markFit {k : ℕ} (hk : 1 ≤ k) :
    2 * lastDelta k / lastEta k < stockSlotValF k - lastDelta k := by
  unfold lastDelta lastEta
  have hx0 := xBase_pos hk
  have hx1 := xBase_le_one hk
  have hkr := one_le_k_real hk
  set y : ℝ := (1000 * (k : ℝ))⁻¹ with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 1000 := by
    rw [hy, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hF : stockSlotValF k = y ^ 3 := by rw [stockSlotValF_eq_inv_cube, hy, inv_pow]
  set x := xBase k with hxdef
  have h1 : 2 * x ^ 100 / x ^ 17 = 2 * x ^ 83 := by
    rw [mul_div_assoc, show x ^ 100 = x ^ 83 * x ^ 17 by ring, mul_div_cancel_right₀ _
      (pow_pos hx0 17).ne']
  rw [h1, hF]
  have h2 : x ^ 100 ≤ x ^ 83 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have h3 : x ^ 83 ≤ x := by
    simpa using pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 1 ≤ 83)
  have h4 : x ≤ y ^ 4 := xBase_le_pow_four hk
  have h6 : y ^ 4 ≤ (1 / 1000) * y ^ 3 := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hy1 (by positivity)
  have h7 : 0 < y ^ 3 := by positivity
  generalize x ^ 100 = a at h2 ⊢
  generalize x ^ 83 = b at h2 h3 ⊢
  generalize y ^ 4 = c at h4 h6
  generalize y ^ 3 = e at h6 h7 ⊢
  linarith

lemma lastEta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < lastEta k := by
  unfold lastEta; exact pow_pos (xBase_pos hk) 17

lemma lastDelta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < lastDelta k := by
  unfold lastDelta
  have h := pow_pos (pow_pos (xBase_pos hk) 10) 10
  rwa [← pow_mul] at h

lemma lastEta_le_lastQ {k : ℕ} (hk : 1 ≤ k) : lastEta k ≤ lastQ k := by
  unfold lastEta lastQ
  exact pow_le_pow_of_le_one (xBase_pos hk).le (xBase_le_one hk) (by norm_num)

lemma lastEta_le_one {k : ℕ} (hk : 1 ≤ k) : lastEta k ≤ 1 := by
  unfold lastEta
  exact pow_le_one₀ (xBase_pos hk).le (xBase_le_one hk)

attribute [irreducible] lastQ lastEta lastDelta

/-- Default stock parameters at the last scale: `q = x^6`, `η = x^17`, `δ_raw = x^100` from the
precision table of Appendix G.4, stock size `m` with `1 ≤ m ≤ k`. -/
noncomputable def lastStockParams (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r_ref d_dep : Fin k) : StockParams (Fin k) (Fin k) where
  k := k
  m := m
  hm1 := hm1
  hmk := hmk
  hCardBuyer := Fintype.card_fin k
  hCardTitle := Fintype.card_fin k
  q := lastQ k
  η := lastEta k
  δ_raw := lastDelta k
  hη_pos := lastEta_pos (hm1.trans hmk)
  hη_le_q := lastEta_le_lastQ (hm1.trans hmk)
  hδ_pos := lastDelta_pos (hm1.trans hmk)
  hMarkFit := last_markFit (hm1.trans hmk)
  G := G
  r_ref := r_ref
  d_dep := d_dep

lemma lastStockParams_η_le_one {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r_ref d_dep : Fin k) :
    (lastStockParams k m hm1 hmk G r_ref d_dep).η ≤ 1 :=
  lastEta_le_one (hm1.trans hmk)

open scoped Classical in
/-- A minimum-degree title of `G` (the depot of a genuine entrance), `dflt` if none is found. -/
noncomputable def minDegTitle {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (dflt : Fin k) : Fin k :=
  if h : ∃ d : Fin k, ∀ l, G.titleDeg d ≤ G.titleDeg l then Classical.choose h else dflt

lemma minDegTitle_spec {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (dflt : Fin k) :
    ∀ l, G.titleDeg (minDegTitle G dflt) ≤ G.titleDeg l := by
  classical
  have : Nonempty (Fin k) := ⟨dflt⟩
  have h := LastScale.exists_minDegree_depot G
  unfold minDegTitle
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Result of the combined preparation: an exit of Step 1, or the tightened state together with
the Section F.4 state on its remaining chart. -/
inductive LastPrepResult {k : ℕ} (P : StockParams (Fin k) (Fin k))
  | exit (out : TrialOutcome k)
  | ready (st : TightState k) (cs : CalibratedLastState P)

/-- **Steps 1 and 2 combined.** Run the cheap exits; if the tightened state is reached, prepare
the stock, orientation and calibration on its remaining chart with parameters `P`. -/
noncomputable def runLastPrep {n k : ℕ} (bank : Chart) (bankVals : Fin k → List ℝ)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k) (r : Fin k) (batchThr : ℝ) (P : StockParams (Fin k) (Fin k)) :
    RWTree n (LastPrepResult P) :=
  (runLastStep1 bank bankVals buyers G scores M₀ r batchThr).bind fun res =>
    match res with
    | .exit out => .pure (.exit out)
    | .proceed st => (runCalibratedLast buyers st.rem st.remVals P).map (.ready st)

/-- Postcondition of the combined preparation. -/
def LastPrepPost {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (batchThr : ℝ) (P : StockParams (Fin k) (Fin k)) :
    LastPrepResult P → Prop
  | .exit out =>
      OutcomeSem TrialToolkit.TK.c_r_trial TrialToolkit.TK.c_gap_trial
        TrialToolkit.TK.C_ref_trial 10 V buyers G bank scores out ∧
      ContExtra batchThr G out
  | .ready st cs =>
      st.Valid V buyers G bank scores ∧
      ¬ PruneApplies G (prunedEdges G (normTable bankVals scores) (pruneThr k)) batchThr ∧
      CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem) P cs

theorem runLastPrep_spec {n k : ℕ} (V : Fin n → CakeValuation) (bank : Chart)
    (bankVals : Fin k → List ℝ) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (r : Fin k) (batchThr : ℝ)
    (P : StockParams (Fin k) (Fin k))
    (hk : 1 ≤ k) (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bankVals a =
      bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hpos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet) :
    RWTree.Spec V (LastPrepPost V buyers G bank bankVals scores batchThr P)
      (step1Bound k G.numEdges + calibratedBound P)
      (runLastPrep bank bankVals buyers G scores M₀ r batchThr P) := by
  refine (runLastStep1_spec V bank bankVals buyers G scores M₀ r batchThr hk hbank hbvals hpos
    hM₀ hshort).bind fun res hres => ?_
  rcases res with out | st
  · exact .pure hres
  · obtain ⟨hst, hnp⟩ := hres
    have hst' := hst
    obtain ⟨-, hremv, -, -, -, hvals, -, -, -, hhalf⟩ := hst'
    have hrempos : ∀ a, 0 < (V (buyers a)).val st.rem.toSet := fun a => by
      have := hhalf a; have := hpos a; linarith
    exact (runCalibratedLast_spec V buyers st.rem st.remVals P hremv hvals hrempos).map
      fun cs hcs => ⟨hst, hnp, hcs⟩

/-- The survivors of the pruning are exactly `LastScale.survivingGraph` at threshold `h`, so its
lemmas (`survivingGraph_isElementary_iff`, `pay_pruned_edges`, ...) apply to them. -/
lemma survivorGraph_prunedEdges_eq {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (hM : G.perfectMatchings.Nonempty) (σ : Fin k → Fin k → ℝ) (h : ℝ) :
    survivorGraph G (prunedEdges G σ h) = LastScale.survivingGraph G hM σ h := by
  classical
  unfold survivorGraph prunedEdges LastScale.survivingGraph BipOpenGraph.filterEdges
  rw [dite_eq_left hM]
  congr 1
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  tauto
end LeanCubic.UpperBound.OracleLastStep1
