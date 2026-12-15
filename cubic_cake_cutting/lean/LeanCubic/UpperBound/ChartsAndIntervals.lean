import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Sort

/-!
# Recorded Charts, Interval Subroutines, and Payment / Discrepancy Tests

This module formalizes:
* **Section 3.1 & Appendix A preamble** (PDF pp. 7–8, lines 318–326 & p. 21, lines 1088–1108):
  recorded charts (`ChartSeg`, `Chart`), step functions and step integrals (`StepFn`,
  `stepIntegral`), prefix cuts (`chartCutPrefix`), weighted step-density cuts (`chartCutWeighted`),
  chart intervals / runs (`Chart.restrict`), and at-most-2-query interval evaluation
  (`evalChartInterval`).
* **Appendix A.2 & Appendix F.5 Lemma F.2** (PDF pp. 22–24, lines 1148–1242 & p. 55,
  lines 2728–2742): fractional division plans (`WeightedDivisionPlan`, `FractionalDivisionPlan`),
  sorted mean-gap existence, **Lemma A.1** (splitting at a difference of means), effective-measure
  refund translation, **Lemma F.2** (measurement on the unspent account), bank-null separation,
  **Lemma A.2** (refunding two crops), and **Lemma A.3** (paying for closed comparisons).
* **Appendix A.3 & Appendix F.3 Lemma F.1** (PDF pp. 24–25, lines 1244–1304 & pp. 51–52,
  lines 2626–2658): **Lemma A.4** (two interval tests: list alignment / overlap cancellation and
  dyadic bisection), the low-window and high-window calibration checks, and **Lemma F.1**
  (transferring a signed comparison).
-/

namespace LeanCubic.UpperBound

open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: Chart Segments, Recorded Charts, Step Functions, and Prefix Cuts -/

/-- A physical segment `(a, b, rc)` on the cake `[0, 1]`, representing `[a, b]` when `rc = true`
and `[a, b)` when `rc = false`. Splitting `(a, b, rc)` at `x ∈ [a, b]` yields `(a, x, false)` on
the left and `(x, b, rc)` on the right, which are strictly disjoint as sets and have union equal
to the parent segment's set for all `x ∈ [a, b]`. -/
structure ChartSeg where
  a : ℝ
  b : ℝ
  rc : Bool

namespace ChartSeg

/-- Validity of a chart segment: `0 ≤ a ≤ b ≤ 1`. -/
def Valid (s : ChartSeg) : Prop :=
  0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 1

/-- The underlying subset of `[0, 1]` represented by `s`. -/
def toSet (s : ChartSeg) : Set ℝ :=
  if s.rc then Set.Icc s.a s.b else Set.Ico s.a s.b

/-- Strict left-to-right ordering of disjoint chart segments: `s₁` lies strictly to the left of
`s₂` as subsets of `ℝ` (either `s₁.b < s₂.a`, or `s₁.b = s₂.a` and `s₁` is right-open). -/
def Precedes (s₁ s₂ : ChartSeg) : Prop :=
  s₁.b < s₂.a ∨ (s₁.b = s₂.a ∧ s₁.rc = false)

/-- Split `s` at `x` into `[s.a, x)` and `[x, s.b]` (or `[x, s.b)`). -/
def splitAt (s : ChartSeg) (x : ℝ) : ChartSeg × ChartSeg :=
  (⟨s.a, x, false⟩, ⟨x, s.b, s.rc⟩)

/-- The empty chart segment `[0, 0)`. -/
def empty : ChartSeg := ⟨0, 0, false⟩

/-- The full cake segment `[0, 1]`. -/
def fullCake : ChartSeg := ⟨0, 1, true⟩

@[simp]
lemma empty_toSet : empty.toSet = ∅ := by
  simp [empty, toSet]

lemma empty_valid : empty.Valid :=
  ⟨le_rfl, le_rfl, zero_le_one⟩

@[simp]
lemma fullCake_toSet : fullCake.toSet = Cake := by
  simp [fullCake, toSet, Cake]

lemma fullCake_valid : fullCake.Valid :=
  ⟨le_rfl, zero_le_one, le_rfl⟩

lemma measurableSet_toSet (s : ChartSeg) : MeasurableSet s.toSet := by
  unfold toSet
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

lemma mem_toSet_bounds {s : ChartSeg} {y : ℝ} (hy : y ∈ s.toSet) :
    s.a ≤ y ∧ y ≤ s.b := by
  unfold toSet at hy
  split_ifs at hy with hrc
  · exact hy
  · exact ⟨hy.1, hy.2.le⟩

lemma mem_toSet_lt_of_rc_false {s : ChartSeg} {y : ℝ} (hrc : s.rc = false) (hy : y ∈ s.toSet) :
    y < s.b := by
  simp [toSet, hrc] at hy
  exact hy.2

lemma toSet_subset_Icc (s : ChartSeg) : s.toSet ⊆ Set.Icc s.a s.b :=
  fun _ hy => mem_toSet_bounds hy

lemma Valid.subset_cake {s : ChartSeg} (hs : s.Valid) : s.toSet ⊆ Cake := by
  intro y hy
  have hb := mem_toSet_bounds hy
  exact ⟨hs.1.trans hb.1, hb.2.trans hs.2.2⟩

lemma Valid.isCakeInterval {s : ChartSeg} (hs : s.Valid) : IsCakeInterval s.toSet := by
  refine ⟨hs.subset_cake, s.a, s.b, ?_⟩
  unfold toSet
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Every nonatomic `CakeValuation` assigns the same value to `s.toSet` as to `Set.Icc s.a s.b`
whenever `s.a ≤ s.b`. -/
lemma val_toSet (v : CakeValuation) {s : ChartSeg} (hab : s.a ≤ s.b) :
    v.val s.toSet = v.val (Set.Icc s.a s.b) := by
  unfold toSet
  split_ifs with hrc
  · rfl
  · have hunion : Set.Ico s.a s.b ∪ {s.b} = Set.Icc s.a s.b := Set.Ico_union_right hab
    have hdisj : Disjoint (Set.Ico s.a s.b) ({s.b} : Set ℝ) := by simp
    rw [← hunion, v.val_union_disjoint hdisj (measurableSet_singleton s.b),
      v.val_singleton, add_zero]

lemma Precedes.b_le_a {s₁ s₂ : ChartSeg} (hp : Precedes s₁ s₂) : s₁.b ≤ s₂.a := by
  rcases hp with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

lemma Precedes.lt_of_mem {s₁ s₂ : ChartSeg} (hp : Precedes s₁ s₂)
    {x y : ℝ} (hx : x ∈ s₁.toSet) (hy : y ∈ s₂.toSet) : x < y := by
  have hx' := mem_toSet_bounds hx
  have hy' := mem_toSet_bounds hy
  rcases hp with hlt | ⟨heq, hrc⟩
  · exact (hx'.2.trans_lt hlt).trans_le hy'.1
  · have hxlt : x < s₁.b := mem_toSet_lt_of_rc_false hrc hx
    linarith [hy'.1]

lemma Precedes.disjoint {s₁ s₂ : ChartSeg} (hp : Precedes s₁ s₂) :
    Disjoint s₁.toSet s₂.toSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact (hp.lt_of_mem hx₁ hx₂).false

lemma Precedes.trans_of_valid {s₁ s₂ s₃ : ChartSeg}
    (h12 : Precedes s₁ s₂) (hs₂ : s₂.a ≤ s₂.b) (h23 : Precedes s₂ s₃) :
    Precedes s₁ s₃ := by
  have h23_le := h23.b_le_a
  rcases h12 with hlt | ⟨heq12, hrc1⟩
  · exact Or.inl (hlt.trans_le (hs₂.trans h23_le))
  · rcases eq_or_lt_of_le (hs₂.trans h23_le) with heq23 | hlt23
    · exact Or.inr ⟨heq12.trans heq23, hrc1⟩
    · exact Or.inl (heq12.symm ▸ hlt23)

lemma Precedes.mono_right {s₁ s₂ s₂' : ChartSeg}
    (hp : Precedes s₁ s₂) (hle : s₂.a ≤ s₂'.a) : Precedes s₁ s₂' := by
  rcases hp with hlt | ⟨heq, hrc⟩
  · exact Or.inl (hlt.trans_le hle)
  · rcases eq_or_lt_of_le hle with heq' | hlt'
    · exact Or.inr ⟨heq.trans heq', hrc⟩
    · exact Or.inl (heq.symm ▸ hlt')

lemma Precedes.mono_left {s₁' s₁ s₂ : ChartSeg}
    (hp : Precedes s₁ s₂) (hle : s₁'.b ≤ s₁.b)
    (hrc : s₁'.b = s₁.b → s₁'.rc = true → s₁.rc = true) : Precedes s₁' s₂ := by
  rcases hp with hlt | ⟨heq, hrc₁⟩
  · exact Or.inl (hle.trans_lt hlt)
  · rcases eq_or_lt_of_le hle with heq' | hlt'
    · refine Or.inr ⟨heq'.trans heq, ?_⟩
      cases h1 : s₁'.rc
      · rfl
      · have := hrc heq' h1
        rw [this] at hrc₁
        cases hrc₁
    · exact Or.inl (hlt'.trans_eq heq)

lemma splitAt_valid {s : ChartSeg} (hs : s.Valid) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.splitAt x).1.Valid ∧ (s.splitAt x).2.Valid := by
  refine ⟨⟨hs.1, hax, hxb.trans hs.2.2⟩, ⟨hs.1.trans hax, hxb, hs.2.2⟩⟩

lemma splitAt_precedes (s : ChartSeg) (x : ℝ) :
    Precedes (s.splitAt x).1 (s.splitAt x).2 :=
  Or.inr ⟨rfl, rfl⟩

lemma splitAt_disjoint (s : ChartSeg) (x : ℝ) :
    Disjoint (s.splitAt x).1.toSet (s.splitAt x).2.toSet :=
  (splitAt_precedes s x).disjoint

lemma splitAt_union {s : ChartSeg} {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.splitAt x).1.toSet ∪ (s.splitAt x).2.toSet = s.toSet := by
  cases hrc : s.rc
  · simp [splitAt, toSet, hrc, Set.Ico_union_Ico_eq_Ico hax hxb]
  · simp [splitAt, toSet, hrc, Set.Ico_union_Icc_eq_Icc hax hxb]

end ChartSeg

/-! ### Recorded Charts -/

/-- A chart lists disjoint physical segments on `[0, 1]` in increasing order. -/
structure Chart where
  segs : List ChartSeg

namespace Chart

/-- A chart is valid if every segment lies in `[0, 1]` with `a ≤ b` and the segments are
pairwise strictly ordered and disjoint via `ChartSeg.Precedes`. -/
def Valid (C : Chart) : Prop :=
  (∀ s ∈ C.segs, s.Valid) ∧ C.segs.Pairwise ChartSeg.Precedes

/-- The subset of `[0, 1]` covered by `C`. -/
def toSet (C : Chart) : Set ℝ :=
  ⋃ s ∈ C.segs, s.toSet

/-- The empty chart. -/
def empty : Chart := ⟨[]⟩

/-- The full cake chart `[0, 1]`. -/
def cake : Chart := ⟨[ChartSeg.fullCake]⟩

@[simp]
lemma empty_toSet : empty.toSet = ∅ := by
  simp [empty, toSet]

lemma empty_valid : empty.Valid := by
  simp [empty, Valid]

@[simp]
lemma cake_toSet : cake.toSet = Cake := by
  simp [cake, toSet]

lemma cake_valid : cake.Valid := by
  simp [cake, Valid, ChartSeg.fullCake_valid]

@[simp]
lemma toSet_nil : (⟨[]⟩ : Chart).toSet = ∅ := by
  simp [toSet]

@[simp]
lemma toSet_cons (s : ChartSeg) (ss : List ChartSeg) :
    (⟨s :: ss⟩ : Chart).toSet = s.toSet ∪ (⟨ss⟩ : Chart).toSet := by
  simp [toSet]

@[simp]
lemma toSet_append (l₁ l₂ : List ChartSeg) :
    (⟨l₁ ++ l₂⟩ : Chart).toSet = (⟨l₁⟩ : Chart).toSet ∪ (⟨l₂⟩ : Chart).toSet := by
  ext x
  simp [toSet, or_and_right, exists_or]

lemma measurableSet_toSet (C : Chart) : MeasurableSet C.toSet := by
  rcases C with ⟨segs⟩
  induction segs with
  | nil => simp [toSet]
  | cons s ss ih =>
      rw [toSet_cons]
      exact s.measurableSet_toSet.union ih

lemma Valid.tail {s : ChartSeg} {ss : List ChartSeg} (h : (⟨s :: ss⟩ : Chart).Valid) :
    (⟨ss⟩ : Chart).Valid := by
  rcases h with ⟨hv, hp⟩
  exact ⟨fun s' hs' => hv s' (List.mem_cons_of_mem s hs'), (List.pairwise_cons.mp hp).2⟩

lemma Valid.sublist {l₁ l₂ : List ChartSeg} (hsub : l₁.Sublist l₂)
    (h : (⟨l₂⟩ : Chart).Valid) : (⟨l₁⟩ : Chart).Valid :=
  ⟨fun s hs => h.1 s (hsub.subset hs), h.2.sublist hsub⟩

lemma Valid.isCakeBundle {C : Chart} (hC : C.Valid) : IsCakeBundle C.toSet := by
  refine ⟨C.segs.map ChartSeg.toSet, ?_, ?_⟩
  · intro I hI
    rcases List.mem_map.mp hI with ⟨s, hs, rfl⟩
    exact (hC.1 s hs).isCakeInterval
  · ext x
    simp [toSet]

lemma Valid.subset_cake {C : Chart} (hC : C.Valid) : C.toSet ⊆ Cake :=
  hC.isCakeBundle.subset_cake

lemma Valid.disjoint_cons {s : ChartSeg} {ss : List ChartSeg} (h : (⟨s :: ss⟩ : Chart).Valid) :
    Disjoint s.toSet (⟨ss⟩ : Chart).toSet := by
  rw [toSet, Set.disjoint_iUnion₂_right]
  intro s' hs'
  exact ((List.pairwise_cons.mp h.2).1 s' hs').disjoint

/-- Value of a valid chart equals the sum of its segment values `v.val s.toSet`. -/
lemma Valid.val_toSet (v : CakeValuation) {C : Chart} (hC : C.Valid) :
    v.val C.toSet = (C.segs.map (fun s => v.val s.toSet)).sum := by
  rcases C with ⟨segs⟩
  induction segs with
  | nil => simp
  | cons s ss ih =>
      have htail : (⟨ss⟩ : Chart).Valid := hC.tail
      rw [toSet_cons, v.val_union_disjoint hC.disjoint_cons (measurableSet_toSet ⟨ss⟩),
        List.map_cons, List.sum_cons, ih htail]

/-- Value of a valid chart equals the sum of `v.val (Set.Icc s.a s.b)` across its segments. -/
lemma Valid.val_toSet_Icc (v : CakeValuation) {C : Chart} (hC : C.Valid) :
    v.val C.toSet = (C.segs.map (fun s => v.val (Set.Icc s.a s.b))).sum := by
  rw [hC.val_toSet v]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  exact s.val_toSet v (hC.1 s hs).2.1

lemma Valid.append {l₁ l₂ : List ChartSeg}
    (h₁ : (⟨l₁⟩ : Chart).Valid) (h₂ : (⟨l₂⟩ : Chart).Valid)
    (h12 : ∀ s₁ ∈ l₁, ∀ s₂ ∈ l₂, ChartSeg.Precedes s₁ s₂) :
    (⟨l₁ ++ l₂⟩ : Chart).Valid := by
  refine ⟨?_, List.pairwise_append.mpr ⟨h₁.2, h₂.2, h12⟩⟩
  intro s hs
  rcases List.mem_append.mp hs with hs₁ | hs₂
  · exact h₁.1 s hs₁
  · exact h₂.1 s hs₂

lemma disjoint_of_precedes_lists {l₁ l₂ : List ChartSeg}
    (h12 : ∀ s₁ ∈ l₁, ∀ s₂ ∈ l₂, ChartSeg.Precedes s₁ s₂) :
    Disjoint (⟨l₁⟩ : Chart).toSet (⟨l₂⟩ : Chart).toSet := by
  rw [toSet, toSet, Set.disjoint_iUnion₂_left]
  intro s₁ hs₁
  rw [Set.disjoint_iUnion₂_right]
  intro s₂ hs₂
  exact (h12 s₁ hs₁ s₂ hs₂).disjoint

end Chart

/-! ### Step Functions and Weighted Integrals on a Chart -/

/-- A recorded step function on chart `C`, taking constant value `f r` on segment `r` of `C`
(lines 1093–1096 & 1099–1101). -/
abbrev StepFn (C : Chart) : Type := Fin C.segs.length → ℝ

/-- Integral `∫_C f dv = ∑_r f_r * v(seg_r)` of a step function `f` on chart `C` against
valuation `v`. -/
noncomputable def stepIntegral (C : Chart) (f : StepFn C) (v : CakeValuation) : ℝ :=
  ∑ r : Fin C.segs.length, f r * v.val (C.segs.get r).toSet

@[simp]
lemma stepIntegral_zero (C : Chart) (v : CakeValuation) :
    stepIntegral C 0 v = 0 := by
  simp [stepIntegral]

lemma stepIntegral_add (C : Chart) (f g : StepFn C) (v : CakeValuation) :
    stepIntegral C (f + g) v = stepIntegral C f v + stepIntegral C g v := by
  simp [stepIntegral, add_mul, Finset.sum_add_distrib]

lemma stepIntegral_sub (C : Chart) (f g : StepFn C) (v : CakeValuation) :
    stepIntegral C (f - g) v = stepIntegral C f v - stepIntegral C g v := by
  simp [stepIntegral, sub_mul, Finset.sum_sub_distrib]

lemma stepIntegral_smul (C : Chart) (c : ℝ) (f : StepFn C) (v : CakeValuation) :
    stepIntegral C (fun r => c * f r) v = c * stepIntegral C f v := by
  simp [stepIntegral, mul_assoc, ← Finset.mul_sum]

lemma stepIntegral_sum {ι : Type*} (s : Finset ι) (C : Chart)
    (f : ι → StepFn C) (v : CakeValuation) :
    stepIntegral C (fun r => ∑ j ∈ s, f j r) v = ∑ j ∈ s, stepIntegral C (f j) v := by
  unfold stepIntegral
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma stepIntegral_mono (C : Chart) {f g : StepFn C} (hfg : ∀ r, f r ≤ g r) (v : CakeValuation) :
    stepIntegral C f v ≤ stepIntegral C g v := by
  refine Finset.sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_right (hfg r) (v.val_nonneg _)

lemma stepIntegral_nonneg (C : Chart) {f : StepFn C} (hf : ∀ r, 0 ≤ f r) (v : CakeValuation) :
    0 ≤ stepIntegral C f v :=
  Finset.sum_nonneg fun r _ => mul_nonneg (hf r) (v.val_nonneg _)

lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ r : Fin l.length, g (l.get r) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.sum_cons, ih]
      symm
      exact Fin.sum_univ_succ (fun r : Fin (a :: as).length => g ((a :: as).get r))

lemma stepIntegral_const {C : Chart} (hC : C.Valid) (c : ℝ) (v : CakeValuation) :
    stepIntegral C (fun _ => c) v = c * v.val C.toSet := by
  rw [stepIntegral, ← Finset.mul_sum, hC.val_toSet v, list_sum_map_eq_fin_sum]

@[simp]
lemma stepIntegral_one {C : Chart} (hC : C.Valid) (v : CakeValuation) :
    stepIntegral C 1 v = v.val C.toSet := by
  change stepIntegral C (fun _ => (1 : ℝ)) v = v.val C.toSet
  rw [stepIntegral_const hC 1 v, one_mul]

/-! ### Prefix Cuts and Weighted Step-Density Cuts in `RWTree` (Section 3.1 & Appendix A) -/

/-- Auxiliary result for cutting a list of chart segments while also returning updated segment
values for the cutting buyer and an optional split witness `(idx, s, x)` if an interior segment
cut occurred. -/
structure CutSegsResult where
  leftSegs : List ChartSeg
  rightSegs : List ChartSeg
  leftVals : List ℝ
  rightVals : List ℝ
  /-- `some (a, x)` when an interior segment starting at `a` was split at `x`; `none` when split
  at an existing join. Allows another reader to update segment values with at most `1` eval! -/
  splitPoint : Option (ℝ × ℝ)

/-- Cut a prefix of target value `t` from `segs` with recorded values `vals` in buyer `i`'s
measure, using `0` queries at exact component boundaries and `1` `RWTree.askCut` query strictly
inside a component (Section 3.1, lines 320–325). -/
noncomputable def chartCutSegs {n : ℕ} (i : Fin n) :
    List ChartSeg → List ℝ → ℝ → RWTree n CutSegsResult
  | [], _, _ => .pure ⟨[], [], [], [], none⟩
  | s :: ss, [], _ => .pure ⟨s :: ss, [], [], [], none⟩
  | s :: ss, v_s :: vs, t =>
      if t ≤ 0 then
        .pure ⟨[], s :: ss, [], v_s :: vs, none⟩
      else if t < v_s then
        (RWTree.askCut i s.a t).map fun r =>
          let x := max s.a (min r s.b)
          let sp := s.splitAt x
          ⟨[sp.1], sp.2 :: ss, [t], (v_s - t) :: vs, some (s.a, x)⟩
      else if t ≤ v_s then
        .pure ⟨[s], ss, [v_s], vs, none⟩
      else
        (chartCutSegs i ss vs (t - v_s)).map fun res =>
          ⟨s :: res.leftSegs, res.rightSegs, v_s :: res.leftVals, res.rightVals, res.splitPoint⟩

/-- Cut chart `C` in buyer `i`'s measure at target `t` (`0 ≤ t ≤ vals.sum`), returning
`(leftChart, rightChart)` using at most `1` Robertson–Webb query. -/
noncomputable def chartCutPrefix {n : ℕ} (C : Chart) (i : Fin n) (vals : List ℝ) (t : ℝ) :
    RWTree n (Chart × Chart) :=
  (chartCutSegs i C.segs vals t).map fun res => (⟨res.leftSegs⟩, ⟨res.rightSegs⟩)

private lemma spec_map {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → Prop} {postB : β → Prop} {q : ℕ}
    {t : RWTree n α} {f : α → β}
    (ht : RWTree.Spec V postA q t)
    (hf : ∀ x, postA x → postB (f x)) :
    RWTree.Spec V postB q (t.map f) := by
  have h := ht.bind (q₂ := 0) (postB := postB) (fun x hx => .pure (hf x hx))
  simpa [RWTree.map] using h

/-- Full correctness and query-complexity specification of `chartCutSegs`, valid along *every*
legal cut reply (including zero-value plateaus). -/
lemma chartCutSegs_spec {n : ℕ} (V : Fin n → CakeValuation) (i : Fin n)
    (segs : List ChartSeg) (vals : List ℝ) (t : ℝ)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hvals : vals = segs.map (fun s => (V i).val s.toSet))
    (ht0 : 0 ≤ t) (ht1 : t ≤ vals.sum) :
    RWTree.Spec V (fun res =>
      (⟨res.leftSegs⟩ : Chart).Valid ∧
      (⟨res.rightSegs⟩ : Chart).Valid ∧
      (∀ s₁ ∈ res.leftSegs, ∀ s₂ ∈ res.rightSegs, ChartSeg.Precedes s₁ s₂) ∧
      (∀ s' ∈ res.leftSegs, ∃ s₀ ∈ segs, s₀.a ≤ s'.a) ∧
      (∀ s' ∈ res.rightSegs, ∃ s₀ ∈ segs, s₀.a ≤ s'.a) ∧
      Disjoint (⟨res.leftSegs⟩ : Chart).toSet (⟨res.rightSegs⟩ : Chart).toSet ∧
      (⟨res.leftSegs⟩ : Chart).toSet ∪ (⟨res.rightSegs⟩ : Chart).toSet = (⟨segs⟩ : Chart).toSet ∧
      res.leftVals = res.leftSegs.map (fun s => (V i).val s.toSet) ∧
      res.rightVals = res.rightSegs.map (fun s => (V i).val s.toSet) ∧
      (V i).val (⟨res.leftSegs⟩ : Chart).toSet = t ∧
      (V i).val (⟨res.rightSegs⟩ : Chart).toSet = vals.sum - t ∧
      res.leftSegs.length + res.rightSegs.length ≤ segs.length + 1)
      1 (chartCutSegs i segs vals t) := by
  induction segs generalizing vals t with
  | nil =>
      subst hvals
      simp only [List.map_nil, List.sum_nil] at ht1
      have ht_eq : t = 0 := le_antisymm ht1 ht0
      subst ht_eq
      dsimp [chartCutSegs]
      exact .pure ⟨hvalid, hvalid, by simp, by simp, by simp, by simp, by simp,
        rfl, rfl, by simp, by simp, by simp⟩
  | cons s ss ih =>
      subst hvals
      simp only [List.map_cons, List.sum_cons] at ht1 ⊢
      set v_s := (V i).val s.toSet
      set vs := ss.map (fun s' => (V i).val s'.toSet)
      have hs_val : s.Valid := hvalid.1 s List.mem_cons_self
      have hss_val : (⟨ss⟩ : Chart).Valid := hvalid.tail
      have hprec_ss : ∀ s' ∈ ss, ChartSeg.Precedes s s' := (List.pairwise_cons.mp hvalid.2).1
      dsimp [chartCutSegs]
      split_ifs with hle0 hlt hlev
      · -- Case 1: t = 0
        have ht_eq : t = 0 := le_antisymm hle0 ht0
        refine .pure ⟨Chart.empty_valid, hvalid, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
        · simp
        · simp
        · intro s' hs'
          exact ⟨s', hs', le_rfl⟩
        · simp
        · simp
        · simp [ht_eq]
        · rw [hvalid.val_toSet (V i)]
          simp [ht_eq, v_s, vs]
        · simp
      · -- Case 2: 0 < t < v_s (1 cut query)
        have ht_pos : 0 < t := lt_of_not_ge hle0
        have hv_s_icc : v_s = (V i).val (Set.Icc s.a s.b) := s.val_toSet (V i) hs_val.2.1
        have ht_le_a1 : t ≤ (V i).val (Set.Icc s.a 1) := by
          refine hlt.le.trans ?_
          rw [hv_s_icc]
          exact (V i).val_mono (Set.Icc_subset_Icc_right hs_val.2.2)
        refine spec_map (RWTree.Spec.askCut i hs_val.1 (hs_val.2.1.trans hs_val.2.2) ht0 ht_le_a1) ?_
        rintro r ⟨har, hr1, hval_r⟩
        -- Because t < v_s = V_i([s.a, s.b]), every legal reply r satisfies r ≤ s.b!
        have hrb : r ≤ s.b := by
          by_contra hnot
          have hgt : s.b < r := lt_of_not_ge hnot
          have hsub : Set.Icc s.a s.b ⊆ Set.Icc s.a r := Set.Icc_subset_Icc_right hgt.le
          have hle_val : v_s ≤ t := by
            rw [hv_s_icc, ← hval_r]
            exact (V i).val_mono hsub
          exact (not_le_of_gt hlt) hle_val
        have hx_eq : max s.a (min r s.b) = r := by
          rw [min_eq_left hrb, max_eq_right har]
        rw [hx_eq]
        have hsp_val := ChartSeg.splitAt_valid hs_val har hrb
        have hL_val : (⟨[(s.splitAt r).1]⟩ : Chart).Valid := by
          simp [Chart.Valid, hsp_val.1]
        have hR_val : (⟨(s.splitAt r).2 :: ss⟩ : Chart).Valid := by
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hss_val.2⟩⟩
          · intro s' hs'
            rcases List.mem_cons.mp hs' with rfl | hmem
            · exact hsp_val.2
            · exact hss_val.1 s' hmem
          · intro s' hs'
            have hp := hprec_ss s' hs'
            exact hp.mono_left le_rfl (fun _ h => h)
        have hLR_prec : ∀ s₁ ∈ [(s.splitAt r).1], ∀ s₂ ∈ (s.splitAt r).2 :: ss,
            ChartSeg.Precedes s₁ s₂ := by
          intro s₁ hs₁ s₂ hs₂
          simp only [List.mem_singleton] at hs₁
          subst hs₁
          rcases List.mem_cons.mp hs₂ with rfl | hmem
          · exact s.splitAt_precedes r
          · exact (s.splitAt_precedes r).trans_of_valid hsp_val.2.2.1
              ((hprec_ss s₂ hmem).mono_left le_rfl (fun _ h => h))
        have hsp1_val : (V i).val (s.splitAt r).1.toSet = t := by
          rw [(s.splitAt r).1.val_toSet (V i) har]
          exact hval_r
        have hsp2_val : (V i).val (s.splitAt r).2.toSet = v_s - t := by
          have hunion := ChartSeg.splitAt_union har hrb
          have hdisj := s.splitAt_disjoint r
          have hsum : v_s = (V i).val (s.splitAt r).1.toSet + (V i).val (s.splitAt r).2.toSet := by
            dsimp [v_s]
            rw [← hunion, (V i).val_union_disjoint hdisj (s.splitAt r).2.measurableSet_toSet]
          linarith
        refine ⟨hL_val, hR_val, hLR_prec, ?_, ?_,
          Chart.disjoint_of_precedes_lists hLR_prec, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s' hs'
          simp only [List.mem_singleton] at hs'
          rw [hs']
          exact ⟨s, List.mem_cons_self, le_rfl⟩
        · intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact ⟨s, List.mem_cons_self, har⟩
          · exact ⟨s', List.mem_cons_of_mem _ hmem, le_rfl⟩
        · simp only [Chart.toSet_cons, Chart.toSet_nil, Set.union_empty]
          rw [← Set.union_assoc, ChartSeg.splitAt_union har hrb]
        · simp [hsp1_val]
        · simp [hsp2_val, vs]
        · simp [Chart.toSet_cons, hsp1_val]
        · rw [hR_val.val_toSet (V i)]
          simp only [List.map_cons, List.sum_cons, hsp2_val]
          dsimp [vs]
          linarith
        · simp only [List.length_cons, List.length_nil]
          omega
      · -- Case 3: t = v_s (0 queries)
        have ht_eq : t = v_s := le_antisymm hlev (le_of_not_gt hlt)
        have hL_val : (⟨[s]⟩ : Chart).Valid := by
          simp [Chart.Valid, hs_val]
        have hLR_prec : ∀ s₁ ∈ [s], ∀ s₂ ∈ ss, ChartSeg.Precedes s₁ s₂ := by
          intro s₁ hs₁ s₂ hs₂
          simp only [List.mem_singleton] at hs₁
          subst hs₁
          exact hprec_ss s₂ hs₂
        refine .pure ⟨hL_val, hss_val, hLR_prec, ?_, ?_,
          Chart.disjoint_of_precedes_lists hLR_prec, ?_, rfl, rfl, ?_, ?_, ?_⟩
        · intro s' hs'
          simp only [List.mem_singleton] at hs'
          rw [hs']
          exact ⟨s, List.mem_cons_self, le_rfl⟩
        · intro s' hs'
          exact ⟨s', List.mem_cons_of_mem _ hs', le_rfl⟩
        · simp
        · simp [ht_eq, v_s]
        · rw [hss_val.val_toSet (V i), ht_eq]
          dsimp [vs]
          linarith
        · simp only [List.length_cons, List.length_nil]
          omega
      · -- Case 4: v_s < t (recurse on ss with t - v_s)
        have hgt : v_s < t := lt_of_not_ge hlev
        have ht'_0 : 0 ≤ t - v_s := sub_nonneg.mpr hgt.le
        have ht'_1 : t - v_s ≤ vs.sum := by linarith
        refine spec_map (ih vs (t - v_s) hss_val rfl ht'_0 ht'_1) ?_
        intro res hres
        rcases hres with ⟨hL, hR, hLR_prec, hLa, hRa, hdisj, hunion, hLv, hRv, hLval, hRval, hlen⟩
        have hs_prec_L : ∀ s' ∈ res.leftSegs, ChartSeg.Precedes s s' := by
          intro s' hs'
          rcases hLa s' hs' with ⟨s₀, hs₀, hle_a⟩
          exact (hprec_ss s₀ hs₀).mono_right hle_a
        have hs_prec_R : ∀ s' ∈ res.rightSegs, ChartSeg.Precedes s s' := by
          intro s' hs'
          rcases hRa s' hs' with ⟨s₀, hs₀, hle_a⟩
          exact (hprec_ss s₀ hs₀).mono_right hle_a
        have hL'_val : (⟨s :: res.leftSegs⟩ : Chart).Valid := by
          refine ⟨?_, List.pairwise_cons.mpr ⟨hs_prec_L, hL.2⟩⟩
          intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact hs_val
          · exact hL.1 s' hmem
        have hLR'_prec : ∀ s₁ ∈ s :: res.leftSegs, ∀ s₂ ∈ res.rightSegs,
            ChartSeg.Precedes s₁ s₂ := by
          intro s₁ hs₁ s₂ hs₂
          rcases List.mem_cons.mp hs₁ with rfl | hmem
          · exact hs_prec_R s₂ hs₂
          · exact hLR_prec s₁ hmem s₂ hs₂
        refine ⟨hL'_val, hR, hLR'_prec, ?_, ?_,
          Chart.disjoint_of_precedes_lists hLR'_prec, ?_, ?_, hRv, ?_, ?_, ?_⟩
        · intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact ⟨s', List.mem_cons_self, le_rfl⟩
          · rcases hLa s' hmem with ⟨s₀, hs₀, hle_a⟩
            exact ⟨s₀, List.mem_cons_of_mem _ hs₀, hle_a⟩
        · intro s' hs'
          rcases hRa s' hs' with ⟨s₀, hs₀, hle_a⟩
          exact ⟨s₀, List.mem_cons_of_mem _ hs₀, hle_a⟩
        · simp only [Chart.toSet_cons, Set.union_assoc, hunion]
        · simp [hLv, v_s]
        · rw [Chart.toSet_cons,
            (V i).val_union_disjoint hL'_val.disjoint_cons (Chart.measurableSet_toSet _),
            hLval]
          dsimp [v_s]
          linarith
        · rw [hRval]
          ring
        · simp only [List.length_cons]
          omega

/-- Specification of `chartCutPrefix`: splits `C` into two valid disjoint subcharts whose union
is `C.toSet` and whose values in `V i` are `t` and `vals.sum - t`, using at most `1` query. -/
theorem chartCutPrefix_spec {n : ℕ} (V : Fin n → CakeValuation)
    (C : Chart) (i : Fin n) (vals : List ℝ) (t : ℝ)
    (hC : C.Valid)
    (hvals : vals = C.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (ht0 : 0 ≤ t) (ht1 : t ≤ vals.sum) :
    RWTree.Spec V (fun LR =>
      LR.1.Valid ∧ LR.2.Valid ∧
      IsCakeBundle LR.1.toSet ∧ IsCakeBundle LR.2.toSet ∧
      Disjoint LR.1.toSet LR.2.toSet ∧
      LR.1.toSet ∪ LR.2.toSet = C.toSet ∧
      (V i).val LR.1.toSet = t ∧
      (V i).val LR.2.toSet = vals.sum - t)
      1 (chartCutPrefix C i vals t) := by
  have hvals' : vals = C.segs.map (fun s => (V i).val s.toSet) := by
    rw [hvals]
    refine List.map_congr_left fun s hs => ?_
    exact (s.val_toSet (V i) (hC.1 s hs).2.1).symm
  refine spec_map (chartCutSegs_spec V i C.segs vals t hC hvals' ht0 ht1) ?_
  intro res hres
  rcases hres with ⟨hL, hR, _, _, _, hdisj, hunion, _, _, hLval, hRval, _⟩
  exact ⟨hL, hR, hL.isCakeBundle, hR.isCakeBundle, hdisj, hunion, hLval, hRval⟩

/-- Step-density weighted prefix cut result, carrying the split charts and their corresponding
step-weight lists. -/
structure WeightedCutResult where
  leftChart : Chart
  rightChart : Chart
  leftWeights : List ℝ
  rightWeights : List ℝ

/-- Auxiliary recursion for cutting a prefix of weighted value `∫ f dV_i = t` from `segs` with
recorded component values `vals` in `V i` and nonnegative component step weights `weights`
(Appendix A, lines 1093–1096). -/
noncomputable def chartCutWeightedAux {n : ℕ} (i : Fin n) :
    List ChartSeg → List ℝ → List ℝ → ℝ →
      RWTree n (List ChartSeg × List ChartSeg × List ℝ × List ℝ)
  | [], _, _, _ => .pure ([], [], [], [])
  | segs, [], weights, _ => .pure (segs, [], weights, [])
  | segs, _, [], _ => .pure (segs, [], [], [])
  | s :: ss, v_s :: vs, w_s :: ws, t =>
      let wv := w_s * v_s
      if t ≤ 0 then
        .pure ([], s :: ss, [], w_s :: ws)
      else if t < wv then
        (RWTree.askCut i s.a (t / w_s)).map fun r =>
          let x := max s.a (min r s.b)
          let sp := s.splitAt x
          ([sp.1], sp.2 :: ss, [w_s], w_s :: ws)
      else if t ≤ wv then
        .pure ([s], ss, [w_s], ws)
      else
        (chartCutWeightedAux i ss vs ws (t - wv)).map fun (ls, rs, lw, rw) =>
          (s :: ls, rs, w_s :: lw, rw)

/-- Weighted prefix cut on chart `C` with nonnegative step weights `weights` (one per segment of
`C`) and recorded segment values `vals` in buyer `i`'s measure, for target
`0 ≤ t ≤ (List.zipWith (· * ·) weights vals).sum`. Uses at most `1` Robertson–Webb query. -/
noncomputable def chartCutWeighted {n : ℕ} (C : Chart) (i : Fin n)
    (vals weights : List ℝ) (t : ℝ) : RWTree n WeightedCutResult :=
  (chartCutWeightedAux i C.segs vals weights t).map fun (ls, rs, lw, rw) =>
    ⟨⟨ls⟩, ⟨rs⟩, lw, rw⟩

lemma zipWith_mul_eq_stepIntegral (C : Chart) (weights : List ℝ)
    (hlen : weights.length = C.segs.length) (v : CakeValuation) :
    (List.zipWith (· * ·) weights (C.segs.map (fun s => v.val s.toSet))).sum =
      stepIntegral C (fun r : Fin C.segs.length => weights.get (r.cast hlen.symm)) v := by
  rcases C with ⟨segs⟩
  induction segs generalizing weights with
  | nil =>
      cases weights with
      | nil => simp [stepIntegral]
      | cons _ _ => simp at hlen
  | cons s ss ih =>
      cases weights with
      | nil => simp at hlen
      | cons w ws =>
          have hlen' : ws.length = ss.length := Nat.succ.inj hlen
          simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
          rw [ih ws hlen']
          unfold stepIntegral
          dsimp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          rfl

lemma chartCutWeightedAux_spec {n : ℕ} (V : Fin n → CakeValuation) (i : Fin n)
    (segs : List ChartSeg) (vals weights : List ℝ) (t : ℝ)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hvals : vals = segs.map (fun s => (V i).val s.toSet))
    (hlen : weights.length = segs.length)
    (hw_nonneg : ∀ w ∈ weights, 0 ≤ w)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (List.zipWith (· * ·) weights vals).sum) :
    RWTree.Spec V (fun res =>
      let (ls, rs, lw, rw) := res
      (⟨ls⟩ : Chart).Valid ∧
      (⟨rs⟩ : Chart).Valid ∧
      (∀ s₁ ∈ ls, ∀ s₂ ∈ rs, ChartSeg.Precedes s₁ s₂) ∧
      (∀ s' ∈ ls, ∃ s₀ ∈ segs, s₀.a ≤ s'.a) ∧
      (∀ s' ∈ rs, ∃ s₀ ∈ segs, s₀.a ≤ s'.a) ∧
      Disjoint (⟨ls⟩ : Chart).toSet (⟨rs⟩ : Chart).toSet ∧
      (⟨ls⟩ : Chart).toSet ∪ (⟨rs⟩ : Chart).toSet = (⟨segs⟩ : Chart).toSet ∧
      lw.length = ls.length ∧
      rw.length = rs.length ∧
      (∀ w ∈ lw, 0 ≤ w) ∧
      (∀ w ∈ rw, 0 ≤ w) ∧
      (List.zipWith (· * ·) lw (ls.map (fun s => (V i).val s.toSet))).sum = t ∧
      (List.zipWith (· * ·) rw (rs.map (fun s => (V i).val s.toSet))).sum =
        (List.zipWith (· * ·) weights vals).sum - t)
      1 (chartCutWeightedAux i segs vals weights t) := by
  induction segs generalizing vals weights t with
  | nil =>
      subst hvals
      cases weights with
      | nil =>
          simp only [List.map_nil, List.zipWith_nil_left, List.sum_nil] at ht1
          have ht_eq : t = 0 := le_antisymm ht1 ht0
          subst ht_eq
          dsimp [chartCutWeightedAux]
          exact .pure ⟨hvalid, hvalid, by simp, by simp, by simp, by simp, by simp,
            rfl, rfl, by simp, by simp, by simp, by simp⟩
      | cons _ _ => simp at hlen
  | cons s ss ih =>
      subst hvals
      cases weights with
      | nil => simp at hlen
      | cons w_s ws =>
          have hlen' : ws.length = ss.length := Nat.succ.inj hlen
          have hw_s : 0 ≤ w_s := hw_nonneg w_s List.mem_cons_self
          have hws : ∀ w ∈ ws, 0 ≤ w := fun w hw => hw_nonneg w (List.mem_cons_of_mem _ hw)
          have hs_val : s.Valid := hvalid.1 s List.mem_cons_self
          have hss_val : (⟨ss⟩ : Chart).Valid := hvalid.tail
          have hprec_ss : ∀ s' ∈ ss, ChartSeg.Precedes s s' := (List.pairwise_cons.mp hvalid.2).1
          simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ht1 ⊢
          set v_s := (V i).val s.toSet
          set vs := ss.map (fun s' => (V i).val s'.toSet)
          set wv := w_s * v_s
          dsimp [chartCutWeightedAux]
          split_ifs with hle0 hlt hlev
          · -- t = 0
            have ht_eq : t = 0 := le_antisymm hle0 ht0
            refine .pure ⟨Chart.empty_valid, hvalid, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, hw_nonneg, ?_, ?_⟩
            · simp
            · simp
            · intro s' hs'
              exact ⟨s', hs', le_rfl⟩
            · simp
            · simp
            · simp [hlen']
            · simp
            · simp [ht_eq]
            · simp [ht_eq, v_s, vs, wv]
          · -- 0 < t < w_s * v_s
            have ht_pos : 0 < t := lt_of_not_ge hle0
            have hv_s_nonneg : 0 ≤ v_s := (V i).val_nonneg _
            have hw_s_pos : 0 < w_s := by
              by_contra hnot
              have hw0 : w_s = 0 := le_antisymm (le_of_not_gt hnot) hw_s
              have hwv0 : wv = 0 := by simp [wv, hw0]
              linarith
            have hdiv_lt : t / w_s < v_s := (div_lt_iff₀ hw_s_pos).mpr (by simpa [mul_comm, wv] using hlt)
            have hdiv_nonneg : 0 ≤ t / w_s := div_nonneg ht0 hw_s
            have hv_s_icc : v_s = (V i).val (Set.Icc s.a s.b) := s.val_toSet (V i) hs_val.2.1
            have hdiv_le_a1 : t / w_s ≤ (V i).val (Set.Icc s.a 1) := by
              refine hdiv_lt.le.trans ?_
              rw [hv_s_icc]
              exact (V i).val_mono (Set.Icc_subset_Icc_right hs_val.2.2)
            refine spec_map (RWTree.Spec.askCut i hs_val.1 (hs_val.2.1.trans hs_val.2.2)
              hdiv_nonneg hdiv_le_a1) ?_
            rintro r ⟨har, hr1, hval_r⟩
            have hrb : r ≤ s.b := by
              by_contra hnot
              have hgt : s.b < r := lt_of_not_ge hnot
              have hle_val : v_s ≤ t / w_s := by
                rw [hv_s_icc, ← hval_r]
                exact (V i).val_mono (Set.Icc_subset_Icc_right hgt.le)
              exact (not_le_of_gt hdiv_lt) hle_val
            have hx_eq : max s.a (min r s.b) = r := by
              rw [min_eq_left hrb, max_eq_right har]
            dsimp only
            rw [hx_eq]
            have hsp_val := ChartSeg.splitAt_valid hs_val har hrb
            have hL_val : (⟨[(s.splitAt r).1]⟩ : Chart).Valid := by
              simp [Chart.Valid, hsp_val.1]
            have hR_val : (⟨(s.splitAt r).2 :: ss⟩ : Chart).Valid := by
              refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hss_val.2⟩⟩
              · intro s' hs'
                rcases List.mem_cons.mp hs' with rfl | hmem
                · exact hsp_val.2
                · exact hss_val.1 s' hmem
              · intro s' hs'
                exact (hprec_ss s' hs').mono_left le_rfl (fun _ h => h)
            have hLR_prec : ∀ s₁ ∈ [(s.splitAt r).1], ∀ s₂ ∈ (s.splitAt r).2 :: ss,
                ChartSeg.Precedes s₁ s₂ := by
              intro s₁ hs₁ s₂ hs₂
              simp only [List.mem_singleton] at hs₁
              subst hs₁
              rcases List.mem_cons.mp hs₂ with rfl | hmem
              · exact s.splitAt_precedes r
              · exact (s.splitAt_precedes r).trans_of_valid hsp_val.2.2.1
                  ((hprec_ss s₂ hmem).mono_left le_rfl (fun _ h => h))
            have hsp1_val : (V i).val (s.splitAt r).1.toSet = t / w_s := by
              rw [(s.splitAt r).1.val_toSet (V i) har]
              exact hval_r
            have hsp2_val : (V i).val (s.splitAt r).2.toSet = v_s - t / w_s := by
              have hunion := ChartSeg.splitAt_union har hrb
              have hdisj := s.splitAt_disjoint r
              have hsum : v_s = (V i).val (s.splitAt r).1.toSet + (V i).val (s.splitAt r).2.toSet := by
                dsimp [v_s]
                rw [← hunion, (V i).val_union_disjoint hdisj (s.splitAt r).2.measurableSet_toSet]
              linarith
            refine ⟨hL_val, hR_val, hLR_prec, ?_, ?_,
              Chart.disjoint_of_precedes_lists hLR_prec, ?_, rfl, ?_, ?_, hw_nonneg, ?_, ?_⟩
            · intro s' hs'
              simp only [List.mem_singleton] at hs'
              rw [hs']
              exact ⟨s, List.mem_cons_self, le_rfl⟩
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hmem
              · exact ⟨s, List.mem_cons_self, har⟩
              · exact ⟨s', List.mem_cons_of_mem _ hmem, le_rfl⟩
            · simp only [Chart.toSet_cons, Chart.toSet_nil, Set.union_empty]
              rw [← Set.union_assoc, ChartSeg.splitAt_union har hrb]
            · simp [hlen']
            · intro w hw
              simp only [List.mem_singleton] at hw
              subst hw; exact hw_s
            · simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons,
                List.zipWith_nil_left, List.sum_cons, List.sum_nil, add_zero, hsp1_val]
              exact mul_div_cancel₀ t hw_s_pos.ne'
            · simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, hsp2_val]
              have hmul : w_s * (v_s - t / w_s) = wv - t := by
                rw [mul_sub, mul_div_cancel₀ t hw_s_pos.ne']
              dsimp [vs] at hmul ⊢
              linarith
          · -- t = wv
            have ht_eq : t = wv := le_antisymm hlev (le_of_not_gt hlt)
            have hL_val : (⟨[s]⟩ : Chart).Valid := by
              simp [Chart.Valid, hs_val]
            have hLR_prec : ∀ s₁ ∈ [s], ∀ s₂ ∈ ss, ChartSeg.Precedes s₁ s₂ := by
              intro s₁ hs₁ s₂ hs₂
              simp only [List.mem_singleton] at hs₁
              subst hs₁
              exact hprec_ss s₂ hs₂
            refine .pure ⟨hL_val, hss_val, hLR_prec, ?_, ?_,
              Chart.disjoint_of_precedes_lists hLR_prec, ?_, rfl, hlen', ?_, hws, ?_, ?_⟩
            · intro s' hs'
              simp only [List.mem_singleton] at hs'
              rw [hs']
              exact ⟨s, List.mem_cons_self, le_rfl⟩
            · intro s' hs'
              exact ⟨s', List.mem_cons_of_mem _ hs', le_rfl⟩
            · simp
            · intro w hw
              simp only [List.mem_singleton] at hw
              subst hw; exact hw_s
            · simp [ht_eq, wv, v_s]
            · simp [ht_eq, wv, vs]
          · -- wv < t
            have hgt : wv < t := lt_of_not_ge hlev
            have ht'_0 : 0 ≤ t - wv := sub_nonneg.mpr hgt.le
            have ht'_1 : t - wv ≤ (List.zipWith (· * ·) ws vs).sum := by linarith
            refine spec_map (ih vs ws (t - wv) hss_val rfl hlen' hws ht'_0 ht'_1) ?_
            rintro ⟨ls, rs, lw, rw⟩
              ⟨hL, hR, hLR_prec, hLa, hRa, hdisj, hunion, hlw_len, hrw_len, hlw_nn, hrw_nn, hLw, hRw⟩
            have hs_prec_L : ∀ s' ∈ ls, ChartSeg.Precedes s s' := by
              intro s' hs'
              rcases hLa s' hs' with ⟨s₀, hs₀, hle_a⟩
              exact (hprec_ss s₀ hs₀).mono_right hle_a
            have hs_prec_R : ∀ s' ∈ rs, ChartSeg.Precedes s s' := by
              intro s' hs'
              rcases hRa s' hs' with ⟨s₀, hs₀, hle_a⟩
              exact (hprec_ss s₀ hs₀).mono_right hle_a
            have hL'_val : (⟨s :: ls⟩ : Chart).Valid := by
              refine ⟨?_, List.pairwise_cons.mpr ⟨hs_prec_L, hL.2⟩⟩
              intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hmem
              · exact hs_val
              · exact hL.1 s' hmem
            have hLR'_prec : ∀ s₁ ∈ s :: ls, ∀ s₂ ∈ rs, ChartSeg.Precedes s₁ s₂ := by
              intro s₁ hs₁ s₂ hs₂
              rcases List.mem_cons.mp hs₁ with rfl | hmem
              · exact hs_prec_R s₂ hs₂
              · exact hLR_prec s₁ hmem s₂ hs₂
            refine ⟨hL'_val, hR, hLR'_prec, ?_, ?_,
              Chart.disjoint_of_precedes_lists hLR'_prec, ?_, ?_, hrw_len, ?_, hrw_nn, ?_, ?_⟩
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hmem
              · exact ⟨s', List.mem_cons_self, le_rfl⟩
              · rcases hLa s' hmem with ⟨s₀, hs₀, hle_a⟩
                exact ⟨s₀, List.mem_cons_of_mem _ hs₀, hle_a⟩
            · intro s' hs'
              rcases hRa s' hs' with ⟨s₀, hs₀, hle_a⟩
              exact ⟨s₀, List.mem_cons_of_mem _ hs₀, hle_a⟩
            · simp only [Chart.toSet_cons, Set.union_assoc, hunion]
            · simp [hlw_len]
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hmem
              · exact hw_s
              · exact hlw_nn w hmem
            · simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, hLw]
              dsimp [wv, v_s]
              linarith
            · rw [hRw]
              dsimp [wv, vs]
              ring

/-- Specification of `chartCutWeighted`: splits `C` into two valid disjoint subcharts whose
weighted step integrals in `V i` are `t` and `total - t`, using at most `1` query. -/
theorem chartCutWeighted_spec {n : ℕ} (V : Fin n → CakeValuation)
    (C : Chart) (i : Fin n) (vals weights : List ℝ) (t : ℝ)
    (hC : C.Valid)
    (hvals : vals = C.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (hlen : weights.length = C.segs.length)
    (hw_nonneg : ∀ w ∈ weights, 0 ≤ w)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (List.zipWith (· * ·) weights vals).sum) :
    RWTree.Spec V (fun res =>
      res.leftChart.Valid ∧ res.rightChart.Valid ∧
      Disjoint res.leftChart.toSet res.rightChart.toSet ∧
      res.leftChart.toSet ∪ res.rightChart.toSet = C.toSet ∧
      ∃ (hl : res.leftWeights.length = res.leftChart.segs.length)
        (hr : res.rightWeights.length = res.rightChart.segs.length),
        stepIntegral res.leftChart (fun r => res.leftWeights.get (r.cast hl.symm)) (V i) = t ∧
        stepIntegral res.rightChart (fun r => res.rightWeights.get (r.cast hr.symm)) (V i) =
          stepIntegral C (fun r => weights.get (r.cast hlen.symm)) (V i) - t)
      1 (chartCutWeighted C i vals weights t) := by
  have hvals' : vals = C.segs.map (fun s => (V i).val s.toSet) := by
    rw [hvals]
    refine List.map_congr_left fun s hs => ?_
    exact (s.val_toSet (V i) (hC.1 s hs).2.1).symm
  refine spec_map (chartCutWeightedAux_spec V i C.segs vals weights t hC hvals' hlen hw_nonneg ht0 ht1) ?_
  rintro ⟨ls, rs, lw, rw⟩ ⟨hL, hR, _, _, _, hdisj, hunion, hlw_len, hrw_len, _, _, hLw, hRw⟩
  dsimp only
  refine ⟨hL, hR, hdisj, hunion, hlw_len, hrw_len, ?_, ?_⟩
  · rw [← zipWith_mul_eq_stepIntegral ⟨ls⟩ lw hlw_len (V i)]
    exact hLw
  · rw [← zipWith_mul_eq_stepIntegral ⟨rs⟩ rw hrw_len (V i),
        ← zipWith_mul_eq_stepIntegral C weights hlen (V i), ← hvals']
    exact hRw

/-! ## Section 2: Chart Intervals (Runs), 2-Query Evaluation, and Chart-Interval Cuts -/

namespace ChartSeg

/-- Right-closedness flag of `s.toSet ∩ box.toSet` when nonempty. -/
noncomputable def interRC (s box : ChartSeg) : Bool :=
  (if min s.b box.b < s.b then true else s.rc) &&
  (if min s.b box.b < box.b then true else box.rc)

/-- Nonempty intersection of two `ChartSeg`s as an `Option ChartSeg`. -/
noncomputable def interOpt (s box : ChartSeg) : Option ChartSeg :=
  if max s.a box.a < min s.b box.b ∨
      (max s.a box.a = min s.b box.b ∧ interRC s box = true) then
    some ⟨max s.a box.a, min s.b box.b, interRC s box⟩
  else
    none

private lemma mem_toSet_iff_upper (s : ChartSeg) (y : ℝ) :
    y ∈ s.toSet ↔ s.a ≤ y ∧ (if s.rc then y ≤ s.b else y < s.b) := by
  unfold toSet
  split_ifs <;> rfl

lemma interRC_spec {s box : ChartSeg} {y : ℝ} :
    (if interRC s box then y ≤ min s.b box.b else y < min s.b box.b) ↔
      (if s.rc then y ≤ s.b else y < s.b) ∧ (if box.rc then y ≤ box.b else y < box.b) := by
  unfold interRC
  have hhi_s : min s.b box.b ≤ s.b := min_le_left _ _
  have hhi_b : min s.b box.b ≤ box.b := min_le_right _ _
  by_cases hlt_s : min s.b box.b < s.b
  · have hhi_eq : min s.b box.b = box.b := by
      rcases min_cases s.b box.b with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hnot_b : ¬ (min s.b box.b < box.b) := by rw [hhi_eq]; exact lt_irrefl _
    simp only [hlt_s, hnot_b, ↓reduceIte, Bool.true_and]
    rw [hhi_eq]
    have hblt : box.b < s.b := hhi_eq ▸ hlt_s
    cases s.rc <;> cases box.rc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun hy => ⟨hy.trans hblt, hy⟩, fun hy => hy.2⟩
    · exact ⟨fun hy => ⟨hy.trans_lt hblt, hy⟩, fun hy => hy.2⟩
    · exact ⟨fun hy => ⟨(hy.trans hblt).le, hy⟩, fun hy => hy.2⟩
    · exact ⟨fun hy => ⟨hy.trans hblt.le, hy⟩, fun hy => hy.2⟩
  · have hhi_eq : min s.b box.b = s.b := le_antisymm hhi_s (le_of_not_gt hlt_s)
    by_cases hlt_b : min s.b box.b < box.b
    · simp only [hlt_s, hlt_b, ↓reduceIte, Bool.and_true]
      rw [hhi_eq]
      have hslt : s.b < box.b := hhi_eq ▸ hlt_b
      cases s.rc <;> cases box.rc <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨fun hy => ⟨hy, hy.trans hslt⟩, fun hy => hy.1⟩
      · exact ⟨fun hy => ⟨hy, (hy.trans hslt).le⟩, fun hy => hy.1⟩
      · exact ⟨fun hy => ⟨hy, hy.trans_lt hslt⟩, fun hy => hy.1⟩
      · exact ⟨fun hy => ⟨hy, hy.trans hslt.le⟩, fun hy => hy.1⟩
    · have hhi_eq_b : min s.b box.b = box.b := le_antisymm hhi_b (le_of_not_gt hlt_b)
      simp only [hlt_s, hlt_b, ↓reduceIte]
      rw [hhi_eq, ← hhi_eq.symm.trans hhi_eq_b]
      cases s.rc <;> cases box.rc <;> simp <;> exact le_of_lt

lemma interOpt_some_iff {s box s' : ChartSeg} :
    s.interOpt box = some s' ↔
      (max s.a box.a < min s.b box.b ∨ (max s.a box.a = min s.b box.b ∧ interRC s box = true)) ∧
      s' = ⟨max s.a box.a, min s.b box.b, interRC s box⟩ := by
  unfold interOpt
  split_ifs with h
  · constructor
    · intro heq
      injection heq with hEq
      exact ⟨h, hEq.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  · constructor
    · intro heq
      cases heq
    · rintro ⟨h', _⟩
      exact False.elim (h h')

lemma interOpt_toSet_some {s box s' : ChartSeg} (h : s.interOpt box = some s') :
    s'.toSet = s.toSet ∩ box.toSet := by
  rcases (interOpt_some_iff.mp h) with ⟨_, rfl⟩
  ext y
  rw [Set.mem_inter_iff, mem_toSet_iff_upper, mem_toSet_iff_upper, mem_toSet_iff_upper]
  dsimp only
  rw [max_le_iff, interRC_spec]
  tauto

lemma interOpt_toSet_none {s box : ChartSeg} (h : s.interOpt box = none) :
    s.toSet ∩ box.toSet = ∅ := by
  unfold interOpt at h
  split_ifs at h with hcond
  push Not at hcond
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hys hyb
  rw [mem_toSet_iff_upper] at hys
  rw [mem_toSet_iff_upper] at hyb
  have hlo : max s.a box.a ≤ y := max_le hys.1 hyb.1
  have hup : if interRC s box then y ≤ min s.b box.b else y < min s.b box.b :=
    interRC_spec.mpr ⟨hys.2, hyb.2⟩
  rcases hcond with ⟨hge, heq_imp⟩
  cases hrc : interRC s box
  · rw [hrc] at hup
    simp only [Bool.false_eq_true, ↓reduceIte] at hup
    linarith
  · rw [hrc] at hup
    simp only [↓reduceIte] at hup
    have heq : max s.a box.a = min s.b box.b := le_antisymm (hlo.trans hup) hge
    exact (heq_imp heq) hrc

lemma interOpt_bounds {s box s' : ChartSeg} (h : s.interOpt box = some s') :
    s.a ≤ s'.a ∧ s'.a ≤ s'.b ∧ s'.b ≤ s.b ∧
    (s'.b = s.b → s'.rc = true → s.rc = true) := by
  rcases (interOpt_some_iff.mp h) with ⟨hcond, rfl⟩
  refine ⟨le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · rcases hcond with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  · intro heq hrc_true
    dsimp only at heq hrc_true
    unfold interRC at hrc_true
    rw [heq] at hrc_true
    simp only [lt_self_iff_false, ↓reduceIte, Bool.and_eq_true] at hrc_true
    exact hrc_true.1

lemma interOpt_valid {s box s' : ChartSeg} (hs : s.Valid) (h : s.interOpt box = some s') :
    s'.Valid := by
  obtain ⟨h1, h2, h3, _⟩ := interOpt_bounds h
  exact ⟨hs.1.trans h1, h2, h3.trans hs.2.2⟩

end ChartSeg

namespace Chart

/-- Restrict a chart `W` to a bounding segment `box : ChartSeg`, representing a contiguous chart
interval (run) of `W` (lines 1090–1092 & 2631). -/
noncomputable def restrict (W : Chart) (box : ChartSeg) : Chart :=
  ⟨W.segs.filterMap (fun s => s.interOpt box)⟩

lemma restrict_valid {W : Chart} (hW : W.Valid) (box : ChartSeg) :
    (W.restrict box).Valid := by
  rcases W with ⟨segs⟩
  rcases hW with ⟨hv, hp⟩
  dsimp only at hv hp
  unfold restrict Valid
  dsimp only
  refine ⟨?_, ?_⟩
  · intro s' hs'
    rcases List.mem_filterMap.mp hs' with ⟨s, hs, hopt⟩
    exact ChartSeg.interOpt_valid (hv s hs) hopt
  · induction hp with
    | nil => simp
    | @cons s ss hhead _ ih =>
        dsimp only [List.filterMap_cons]
        cases hopt : s.interOpt box with
        | none =>
            exact ih fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
        | some s' =>
            refine List.pairwise_cons.mpr ⟨?_, ih fun s₂ hs₂ => hv s₂ (List.mem_cons_of_mem _ hs₂)⟩
            intro s₂' hs₂'
            rcases List.mem_filterMap.mp hs₂' with ⟨s₂, hs₂, hopt₂⟩
            have hb₁ := ChartSeg.interOpt_bounds hopt
            have hb₂ := ChartSeg.interOpt_bounds hopt₂
            exact ((hhead s₂ hs₂).mono_left hb₁.2.2.1 hb₁.2.2.2).mono_right hb₂.1

@[simp]
lemma restrict_toSet (W : Chart) (box : ChartSeg) :
    (W.restrict box).toSet = W.toSet ∩ box.toSet := by
  rcases W with ⟨segs⟩
  induction segs with
  | nil => simp [restrict]
  | cons s ss ih =>
      unfold restrict at ih ⊢
      dsimp only [List.filterMap_cons]
      rw [toSet_cons, Set.union_inter_distrib_right, ← ih]
      cases hopt : s.interOpt box with
      | none =>
          rw [ChartSeg.interOpt_toSet_none hopt, Set.empty_union]
      | some s' =>
          rw [toSet_cons, ChartSeg.interOpt_toSet_some hopt]

@[simp]
lemma restrict_empty (W : Chart) : (W.restrict ChartSeg.empty).toSet = ∅ := by
  simp

@[simp]
lemma restrict_fullCake {W : Chart} (hW : W.Valid) :
    (W.restrict ChartSeg.fullCake).toSet = W.toSet := by
  rw [restrict_toSet, ChartSeg.fullCake_toSet, Set.inter_eq_left.mpr hW.subset_cake]

lemma restrict_disjoint (W : Chart) {box₁ box₂ : ChartSeg}
    (hd : Disjoint box₁.toSet box₂.toSet) :
    Disjoint (W.restrict box₁).toSet (W.restrict box₂).toSet := by
  rw [restrict_toSet, restrict_toSet]
  exact hd.mono Set.inter_subset_right Set.inter_subset_right

lemma restrict_union (W : Chart) (box₁ box₂ : ChartSeg) :
    (W.restrict box₁).toSet ∪ (W.restrict box₂).toSet =
      W.toSet ∩ (box₁.toSet ∪ box₂.toSet) := by
  rw [restrict_toSet, restrict_toSet, ← Set.inter_union_distrib_left]

lemma restrict_subset_of_subset (W : Chart) {box₁ box₂ : ChartSeg}
    (hsub : box₁.toSet ⊆ box₂.toSet) :
    (W.restrict box₁).toSet ⊆ (W.restrict box₂).toSet := by
  rw [restrict_toSet, restrict_toSet]
  exact Set.inter_subset_inter_right W.toSet hsub

end Chart

/-! ### Evaluating a Chart Interval with At Most 2 New Endpoint Readings (lines 1090–1092) -/

/-- Number of segments in `segs` whose open interior `(s.a, s.b)` contains `x`. For any valid
chart `⟨segs⟩`, this count is at most `1`. -/
noncomputable def hitsOpenSeg (x : ℝ) : List ChartSeg → ℕ
  | [] => 0
  | s :: ss => (if s.a < x ∧ x < s.b then 1 else 0) + hitsOpenSeg x ss

lemma hitsOpenSeg_eq_zero_of_le {x : ℝ} :
    ∀ {segs : List ChartSeg},
      (∀ s ∈ segs, s.Valid) →
      segs.Pairwise ChartSeg.Precedes →
      (∀ s ∈ segs, x ≤ s.a) →
      hitsOpenSeg x segs = 0
  | [], _, _, _ => rfl
  | s :: ss, hv, hp, hle => by
      have hxa : x ≤ s.a := hle s List.mem_cons_self
      have hnot : ¬ (s.a < x ∧ x < s.b) := fun h => (not_lt_of_ge hxa) h.1
      simp only [hitsOpenSeg, hnot, ↓reduceIte, zero_add]
      exact hitsOpenSeg_eq_zero_of_le
        (fun s' hs' => hv s' (List.mem_cons_of_mem _ hs'))
        (List.pairwise_cons.mp hp).2
        (fun s' hs' => hle s' (List.mem_cons_of_mem _ hs'))

lemma hitsOpenSeg_le_one {x : ℝ} :
    ∀ {segs : List ChartSeg},
      (∀ s ∈ segs, s.Valid) →
      segs.Pairwise ChartSeg.Precedes →
      hitsOpenSeg x segs ≤ 1
  | [], _, _ => Nat.zero_le 1
  | s :: ss, hv, hp => by
      dsimp only [hitsOpenSeg]
      have htail_v : ∀ s' ∈ ss, s'.Valid := fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
      have htail_p : ss.Pairwise ChartSeg.Precedes := (List.pairwise_cons.mp hp).2
      have hhead_p : ∀ s' ∈ ss, ChartSeg.Precedes s s' := (List.pairwise_cons.mp hp).1
      split_ifs with hhit
      · have hzero : hitsOpenSeg x ss = 0 :=
          hitsOpenSeg_eq_zero_of_le htail_v htail_p fun s' hs' =>
            hhit.2.le.trans (hhead_p s' hs').b_le_a
        omega
      · simpa using hitsOpenSeg_le_one htail_v htail_p

/-- Auxiliary subroutine computing the segment values `(W.restrict box).segs.map ((V j).val)`
from buyer `j`'s recorded `W`-segment values `wvals`, issuing an `askEval` query only at the (at
most two) partial end segments of `W.restrict box`. -/
noncomputable def evalRestrictSegs {n : ℕ} (j : Fin n) (box : ChartSeg) :
    List ChartSeg → List ℝ → RWTree n (List ℝ)
  | [], _ => .pure []
  | _, [] => .pure []
  | s :: ss, v_s :: vs =>
      match s.interOpt box with
      | none => evalRestrictSegs j box ss vs
      | some s' =>
          if s'.b ≤ s'.a then
            (evalRestrictSegs j box ss vs).map (fun rest => 0 :: rest)
          else if s'.a ≤ s.a ∧ s.b ≤ s'.b then
            (evalRestrictSegs j box ss vs).map (fun rest => v_s :: rest)
          else
            (RWTree.askEval j s'.a s'.b).bind fun r =>
              (evalRestrictSegs j box ss vs).map (fun rest => r :: rest)

/-- Evaluate a chart interval `(W, box)` in buyer `j`'s measure using buyer `j`'s recorded
`W`-segment values `wvals`, returning both the total value `(V j).val (W.restrict box).toSet` and
the full recorded segment-value list for `W.restrict box`, using **at most `2`** Robertson–Webb
queries (Appendix A, lines 1090–1092). -/
noncomputable def evalChartIntervalWithSegs {n : ℕ} (W : Chart) (box : ChartSeg)
    (j : Fin n) (wvals : List ℝ) : RWTree n (ℝ × List ℝ) :=
  (evalRestrictSegs j box W.segs wvals).map fun subVals => (subVals.sum, subVals)

/-- Evaluate `(V j).val (W.restrict box).toSet` in at most `2` Robertson–Webb queries. -/
noncomputable def evalChartInterval {n : ℕ} (W : Chart) (box : ChartSeg)
    (j : Fin n) (wvals : List ℝ) : RWTree n ℝ :=
  (evalChartIntervalWithSegs W box j wvals).map Prod.fst

lemma evalRestrictSegs_spec {n : ℕ} (V : Fin n → CakeValuation) (j : Fin n) (box : ChartSeg)
    (segs : List ChartSeg) (wvals : List ℝ)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hwvals : wvals = segs.map (fun s => (V j).val s.toSet)) :
    RWTree.Spec V
      (fun subVals =>
        subVals = (segs.filterMap (fun s => s.interOpt box)).map (fun s' => (V j).val s'.toSet))
      (hitsOpenSeg box.a segs + hitsOpenSeg box.b segs)
      (evalRestrictSegs j box segs wvals) := by
  induction segs generalizing wvals with
  | nil =>
      subst hwvals
      dsimp [evalRestrictSegs]
      exact .pure rfl
  | cons s ss ih =>
      subst hwvals
      have hs_val : s.Valid := hvalid.1 s List.mem_cons_self
      have hss_val : (⟨ss⟩ : Chart).Valid := hvalid.tail
      have hbud_mono :
          hitsOpenSeg box.a ss + hitsOpenSeg box.b ss ≤
            hitsOpenSeg box.a (s :: ss) + hitsOpenSeg box.b (s :: ss) := by
        dsimp only [hitsOpenSeg]
        omega
      simp only [List.map_cons, evalRestrictSegs, List.filterMap_cons]
      cases hopt : s.interOpt box with
      | none =>
          simp only
          exact (ih _ hss_val rfl).mono_budget hbud_mono
      | some s' =>
          simp only
          have hb := ChartSeg.interOpt_bounds hopt
          have hs'_val : s'.Valid := ChartSeg.interOpt_valid hs_val hopt
          split_ifs with hdeg hfull
          · -- Degenerate singleton s'.a = s'.b: value is 0, 0 queries
            have heq_ab : s'.a = s'.b := le_antisymm hb.2.1 hdeg
            have hval0 : (V j).val s'.toSet = 0 := by
              rw [s'.val_toSet (V j) hb.2.1, heq_ab, Set.Icc_self, (V j).val_singleton]
            refine (spec_map (ih _ hss_val rfl) ?_).mono_budget hbud_mono
            intro rest hrest
            simp [hrest, hval0]
          · -- Full segment s'.a = s.a ∧ s'.b = s.b: value is already recorded, 0 queries
            have ha_eq : s'.a = s.a := le_antisymm hfull.1 hb.1
            have hb_eq : s'.b = s.b := le_antisymm hb.2.2.1 hfull.2
            have hval_eq : (V j).val s'.toSet = (V j).val s.toSet := by
              rw [s'.val_toSet (V j) hb.2.1, s.val_toSet (V j) hs_val.2.1, ha_eq, hb_eq]
            refine (spec_map (ih _ hss_val rfl) ?_).mono_budget hbud_mono
            intro rest hrest
            simp [hrest, hval_eq]
          · -- Partial end segment: 1 askEval query, and either box.a or box.b hits (s.a, s.b)!
            have hlt_ab : s'.a < s'.b := lt_of_not_ge hdeg
            rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, hs'_def⟩
            have hs'_a : s'.a = max s.a box.a := congrArg ChartSeg.a hs'_def
            have hs'_b : s'.b = min s.b box.b := congrArg ChartSeg.b hs'_def
            have hhit : (s.a < box.a ∧ box.a < s.b) ∨ (s.a < box.b ∧ box.b < s.b) := by
              by_cases ha_lt : s.a < s'.a
              · left
                have hbox_a' : box.a = s'.a := by
                  rw [hs'_a]
                  rcases max_cases s.a box.a with ⟨h, _⟩ | ⟨h, _⟩
                  · rw [hs'_a, h] at ha_lt; exact False.elim (lt_irrefl _ ha_lt)
                  · exact h.symm
                refine ⟨hbox_a'.symm ▸ ha_lt, ?_⟩
                rw [hbox_a']
                exact hlt_ab.trans_le hb.2.2.1
              · right
                have ha_le : s'.a ≤ s.a := le_of_not_gt ha_lt
                have hb_lt : s'.b < s.b := by
                  by_contra hnot_b
                  exact hfull ⟨ha_le, le_of_not_gt hnot_b⟩
                have hbox_b' : box.b = s'.b := by
                  rw [hs'_b]
                  rcases min_cases s.b box.b with ⟨h, _⟩ | ⟨h, _⟩
                  · rw [hs'_b, h] at hb_lt; exact False.elim (lt_irrefl _ hb_lt)
                  · exact h.symm
                refine ⟨?_, hbox_b'.symm ▸ hb_lt⟩
                rw [hbox_b']
                exact hb.1.trans_lt hlt_ab
            have hbud_step :
                1 + (hitsOpenSeg box.a ss + hitsOpenSeg box.b ss) ≤
                  hitsOpenSeg box.a (s :: ss) + hitsOpenSeg box.b (s :: ss) := by
              dsimp only [hitsOpenSeg]
              rcases hhit with ha_in | hb_in
              · simp only [ha_in, and_self, ↓reduceIte]; omega
              · simp only [hb_in, and_self, ↓reduceIte]; omega
            have heval := RWTree.Spec.askEval (V := V) j hs'_val.1 hs'_val.2.1 hs'_val.2.2
            refine (heval.bind ?_).mono_budget hbud_step
            intro r hr
            refine spec_map (ih _ hss_val rfl) ?_
            intro rest hrest
            simp only [List.map_cons, hr, ← s'.val_toSet (V j) hb.2.1, hrest]

/-- Specification of `evalChartIntervalWithSegs`: evaluates any chart interval `(W, box)` in buyer
`j`'s measure using at most `2` new endpoint readings when internal joins of `W` are recorded. -/
theorem evalChartIntervalWithSegs_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (box : ChartSeg) (j : Fin n) (wvals : List ℝ)
    (hW : W.Valid)
    (hwvals : wvals = W.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun res =>
        res.1 = (V j).val (W.restrict box).toSet ∧
        res.2 = (W.restrict box).segs.map (fun s' => (V j).val s'.toSet))
      2 (evalChartIntervalWithSegs W box j wvals) := by
  have hwvals' : wvals = W.segs.map (fun s => (V j).val s.toSet) := by
    rw [hwvals]
    refine List.map_congr_left fun s hs => ?_
    exact (s.val_toSet (V j) (hW.1 s hs).2.1).symm
  have hbud : hitsOpenSeg box.a W.segs + hitsOpenSeg box.b W.segs ≤ 2 :=
    Nat.add_le_add (hitsOpenSeg_le_one hW.1 hW.2) (hitsOpenSeg_le_one hW.1 hW.2)
  refine (spec_map (evalRestrictSegs_spec V j box W.segs wvals hW hwvals') ?_).mono_budget hbud
  intro subVals hsub
  refine ⟨?_, hsub⟩
  rw [(W.restrict_valid hW box).val_toSet (V j)]
  exact congrArg List.sum hsub

/-- Specification of `evalChartInterval`: returns `(V j).val (W.restrict box).toSet` in at most
`2` Robertson–Webb queries. -/
theorem evalChartInterval_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (box : ChartSeg) (j : Fin n) (wvals : List ℝ)
    (hW : W.Valid)
    (hwvals : wvals = W.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun val => val = (V j).val (W.restrict box).toSet)
      2 (evalChartInterval W box j wvals) :=
  spec_map (evalChartIntervalWithSegs_spec V W box j wvals hW hwvals) fun _ h => h.1

/-! ### Cutting a Chart Interval `(W, box)` into Two Sub-Intervals `(boxL, boxR)` -/

/-- Given `0 < t ≤ vals.sum` on nonempty valid `segs` inside `[box.a, box.b]`, find a cut point
`x` with `(segs.head!).a ≤ x ≤ box.b` such that `(⟨segs⟩ : Chart).toSet ∩ Set.Ico box.a x` has
value `t` in `V i`, using at most `1` cut query. -/
noncomputable def findCutPointPos {n : ℕ} (i : Fin n) (boxB : ℝ) :
    List ChartSeg → List ℝ → ℝ → RWTree n ℝ
  | [], _, _ => .pure boxB
  | _, [], _ => .pure boxB
  | s :: ss, v_s :: vs, t =>
      if t < v_s then
        (RWTree.askCut i s.a t).map fun r => max s.a (min r s.b)
      else if t ≤ v_s then
        match ss with
        | [] => .pure boxB
        | s_next :: _ => .pure (if s.rc then (s.b + s_next.a) / 2 else s.b)
      else
        findCutPointPos i boxB ss vs (t - v_s)

lemma findCutPointPos_spec {n : ℕ} (V : Fin n → CakeValuation) (i : Fin n)
    (boxA boxB : ℝ) (segs : List ChartSeg) (vals : List ℝ) (t : ℝ)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hsub : ∀ s ∈ segs, boxA ≤ s.a ∧ s.b ≤ boxB)
    (hvals : vals = segs.map (fun s => (V i).val s.toSet))
    (ht0 : 0 < t) (ht1 : t ≤ vals.sum) :
    RWTree.Spec V (fun x =>
      (∀ s₀ ∈ segs.head?, s₀.a ≤ x) ∧
      boxA ≤ x ∧ x ≤ boxB ∧
      (V i).val ((⟨segs⟩ : Chart).toSet ∩ Set.Ico boxA x) = t)
      1 (findCutPointPos i boxB segs vals t) := by
  induction segs generalizing vals t with
  | nil =>
      subst hvals
      simp only [List.map_nil, List.sum_nil] at ht1
      linarith
  | cons s ss ih =>
      subst hvals
      have hs_val : s.Valid := hvalid.1 s List.mem_cons_self
      have hss_val : (⟨ss⟩ : Chart).Valid := hvalid.tail
      have hprec_ss : ∀ s' ∈ ss, ChartSeg.Precedes s s' := (List.pairwise_cons.mp hvalid.2).1
      have hs_ab := hsub s List.mem_cons_self
      have hss_ab : ∀ s' ∈ ss, boxA ≤ s'.a ∧ s'.b ≤ boxB :=
        fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs')
      simp only [List.map_cons, List.sum_cons] at ht1 ⊢
      set v_s := (V i).val s.toSet
      set vs := ss.map (fun s' => (V i).val s'.toSet)
      unfold findCutPointPos
      by_cases hlt : t < v_s
      · -- 0 < t < v_s
        simp only [hlt, ↓reduceIte]
        have hv_s_icc : v_s = (V i).val (Set.Icc s.a s.b) := s.val_toSet (V i) hs_val.2.1
        have ht_le_a1 : t ≤ (V i).val (Set.Icc s.a 1) := by
          refine hlt.le.trans ?_
          rw [hv_s_icc]
          exact (V i).val_mono (Set.Icc_subset_Icc_right hs_val.2.2)
        refine spec_map (RWTree.Spec.askCut i hs_val.1 (hs_val.2.1.trans hs_val.2.2) ht0.le ht_le_a1) ?_
        rintro r ⟨har, _, hval_r⟩
        have hrb : r ≤ s.b := by
          by_contra hnot
          have hgt : s.b < r := lt_of_not_ge hnot
          have hle_val : v_s ≤ t := by
            rw [hv_s_icc, ← hval_r]
            exact (V i).val_mono (Set.Icc_subset_Icc_right hgt.le)
          exact (not_le_of_gt hlt) hle_val
        have hx_eq : max s.a (min r s.b) = r := by
          rw [min_eq_left hrb, max_eq_right har]
        rw [hx_eq]
        refine ⟨by simp [har], hs_ab.1.trans har, hrb.trans hs_ab.2, ?_⟩
        have hss_empty : (⟨ss⟩ : Chart).toSet ∩ Set.Ico boxA r = ∅ := by
          ext y
          simp only [Chart.toSet, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ico,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨s', hs', hys'⟩ _ hyr
          have h1 := (hprec_ss s' hs').b_le_a
          have h2 := (ChartSeg.mem_toSet_bounds hys').1
          linarith
        have hs_inter : s.toSet ∩ Set.Ico boxA r = Set.Ico s.a r := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Ico]
          constructor
          · rintro ⟨hys, _, hyr⟩
            exact ⟨(ChartSeg.mem_toSet_bounds hys).1, hyr⟩
          · rintro ⟨hsy, hyr⟩
            refine ⟨?_, hs_ab.1.trans hsy, hyr⟩
            unfold ChartSeg.toSet
            split_ifs
            · exact ⟨hsy, hyr.le.trans hrb⟩
            · exact ⟨hsy, hyr.trans_le hrb⟩
        rw [Chart.toSet_cons, Set.union_inter_distrib_right, hss_empty, Set.union_empty, hs_inter]
        have hico : (V i).val (Set.Ico s.a r) = (V i).val (Set.Icc s.a r) :=
          (⟨s.a, r, false⟩ : ChartSeg).val_toSet (V i) har
        rw [hico, hval_r]
      · by_cases hlev : t ≤ v_s
        · -- t = v_s
          simp only [hlt, hlev, ↓reduceIte]
          have ht_eq : t = v_s := le_antisymm hlev (le_of_not_gt hlt)
          cases ss with
          | nil =>
              dsimp only
              refine .pure ⟨by simp [hs_val.2.1.trans hs_ab.2],
                hs_ab.1.trans (hs_val.2.1.trans hs_ab.2), le_rfl, ?_⟩
              have hs_sub : s.toSet ⊆ Set.Icc boxA boxB := fun y hy =>
                ⟨hs_ab.1.trans (ChartSeg.mem_toSet_bounds hy).1,
                 (ChartSeg.mem_toSet_bounds hy).2.trans hs_ab.2⟩
              have hdecomp : s.toSet = (s.toSet ∩ Set.Ico boxA boxB) ∪ (s.toSet ∩ {boxB}) := by
                rw [← Set.inter_union_distrib_left,
                  Set.Ico_union_right (hs_ab.1.trans (hs_val.2.1.trans hs_ab.2)),
                  Set.inter_eq_left.mpr hs_sub]
              have hdisj : Disjoint (s.toSet ∩ Set.Ico boxA boxB) (s.toSet ∩ {boxB}) :=
                (by simp : Disjoint (Set.Ico boxA boxB) ({boxB} : Set ℝ)).mono
                  Set.inter_subset_right Set.inter_subset_right
              have hsing0 : (V i).val (s.toSet ∩ {boxB}) = 0 :=
                le_antisymm
                  (((V i).val_mono Set.inter_subset_right).trans_eq ((V i).val_singleton boxB))
                  ((V i).val_nonneg _)
              have hsum : v_s = (V i).val (s.toSet ∩ Set.Ico boxA boxB) := by
                dsimp [v_s]
                conv_lhs => rw [hdecomp]
                rw [(V i).val_union_disjoint hdisj
                  (s.measurableSet_toSet.inter (measurableSet_singleton boxB)), hsing0, add_zero]
              simp [Chart.toSet_cons, ← hsum, ht_eq]
          | cons s_next ss_rest =>
              dsimp only
              set x := if s.rc then (s.b + s_next.a) / 2 else s.b
              have hp_next : ChartSeg.Precedes s s_next := hprec_ss s_next List.mem_cons_self
              have hsn_val : s_next.Valid := hss_val.1 s_next List.mem_cons_self
              have hsn_ab := hss_ab s_next List.mem_cons_self
              have hsb_le_x : s.b ≤ x := by
                dsimp [x]
                split_ifs
                · have := hp_next.b_le_a; linarith
                · exact le_rfl
              have hx_le_sna : x ≤ s_next.a := by
                dsimp [x]
                split_ifs
                · have := hp_next.b_le_a; linarith
                · exact hp_next.b_le_a
              have hs_sub_ico : s.toSet ⊆ Set.Ico boxA x := by
                intro y hy
                have hb := ChartSeg.mem_toSet_bounds hy
                refine ⟨hs_ab.1.trans hb.1, ?_⟩
                dsimp [x]
                cases hrc : s.rc
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ChartSeg.mem_toSet_lt_of_rc_false hrc hy
                · simp only [↓reduceIte]
                  rcases hp_next with hlt_b | ⟨_, hrc_f⟩
                  · linarith
                  · rw [hrc] at hrc_f; cases hrc_f
              have hss_empty : (⟨s_next :: ss_rest⟩ : Chart).toSet ∩ Set.Ico boxA x = ∅ := by
                ext y
                simp only [Chart.toSet, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ico,
                  Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨s', hs', hys'⟩ _ hyx
                have hle_a : s_next.a ≤ s'.a := by
                  rcases List.mem_cons.mp hs' with rfl | hmem
                  · exact le_rfl
                  · exact hsn_val.2.1.trans
                      (((List.pairwise_cons.mp hss_val.2).1 s' hmem).b_le_a)
                have hy_ge := (ChartSeg.mem_toSet_bounds hys').1
                linarith
              refine .pure ⟨by simp [hs_val.2.1.trans hsb_le_x],
                hs_ab.1.trans (hs_val.2.1.trans hsb_le_x),
                hx_le_sna.trans (hsn_val.2.1.trans hsn_ab.2), ?_⟩
              rw [Chart.toSet_cons, Set.union_inter_distrib_right, hss_empty, Set.union_empty,
                Set.inter_eq_left.mpr hs_sub_ico, ht_eq]
        · -- v_s < t: recurse on ss
          simp only [hlt, hlev, ↓reduceIte]
          have hgt : v_s < t := lt_of_not_ge hlev
          have ht'_pos : 0 < t - v_s := sub_pos.mpr hgt
          have ht'_le : t - v_s ≤ vs.sum := by linarith
          refine (ih vs (t - v_s) hss_val hss_ab rfl ht'_pos ht'_le).mono_post ?_
          rintro x ⟨hhead_x, hboxA_x, hx_boxB, hval_ss⟩
          cases ss with
          | nil =>
              simp only [vs, List.map_nil, List.sum_nil] at ht'_le
              linarith
          | cons s_next ss_rest =>
              have hsna_le_x : s_next.a ≤ x := hhead_x s_next rfl
              have hp_next : ChartSeg.Precedes s s_next := hprec_ss s_next List.mem_cons_self
              have hs_sub_ico : s.toSet ⊆ Set.Ico boxA x := by
                intro y hy
                have hb := ChartSeg.mem_toSet_bounds hy
                refine ⟨hs_ab.1.trans hb.1, ?_⟩
                rcases hp_next with hlt_b | ⟨heq_b, hrc_f⟩
                · linarith
                · have := ChartSeg.mem_toSet_lt_of_rc_false hrc_f hy
                  linarith
              have hdisj_s_ss : Disjoint s.toSet ((⟨s_next :: ss_rest⟩ : Chart).toSet ∩ Set.Ico boxA x) :=
                hvalid.disjoint_cons.mono_right Set.inter_subset_left
              refine ⟨by simp [hs_val.2.1.trans (hp_next.b_le_a.trans hsna_le_x)],
                hboxA_x, hx_boxB, ?_⟩
              rw [Chart.toSet_cons, Set.union_inter_distrib_right,
                Set.inter_eq_left.mpr hs_sub_ico,
                (V i).val_union_disjoint hdisj_s_ss
                  ((Chart.measurableSet_toSet _).inter measurableSet_Ico),
                hval_ss]
              dsimp [v_s]
              linarith

/-- Split a chart interval `(W, box)` at target `t` (`0 ≤ t ≤ (V i).val (W.restrict box).toSet`)
into two disjoint sub-boxes `(boxL, boxR)` with `boxL.toSet ∪ boxR.toSet = box.toSet`, using at
most `1` cut query when `(W.restrict box)`'s segment values `subVals` are given. -/
noncomputable def cutChartIntervalWithSubVals {n : ℕ} (W : Chart) (box : ChartSeg)
    (i : Fin n) (subVals : List ℝ) (t : ℝ) : RWTree n (ChartSeg × ChartSeg) :=
  if t ≤ 0 then
    .pure (box.splitAt box.a)
  else
    (findCutPointPos i box.b (W.restrict box).segs subVals t).map box.splitAt

/-- Split a chart interval `(W, box)` at target `t` using recorded `W`-segment values `wvals` in
buyer `i`'s measure, using at most `3` Robertson–Webb queries (`≤ 2` evals + `≤ 1` cut). -/
noncomputable def cutChartIntervalBoxes {n : ℕ} (W : Chart) (box : ChartSeg)
    (i : Fin n) (wvals : List ℝ) (t : ℝ) : RWTree n (ChartSeg × ChartSeg) :=
  (evalChartIntervalWithSegs W box i wvals).bind fun (_, subVals) =>
    cutChartIntervalWithSubVals W box i subVals t

lemma cutChartIntervalWithSubVals_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (box : ChartSeg) (i : Fin n) (subVals : List ℝ) (t : ℝ)
    (hW : W.Valid) (hbox : box.Valid)
    (hsub : subVals = (W.restrict box).segs.map (fun s' => (V i).val s'.toSet))
    (ht0 : 0 ≤ t) (ht1 : t ≤ (V i).val (W.restrict box).toSet) :
    RWTree.Spec V (fun LR =>
      LR.1.Valid ∧ LR.2.Valid ∧
      ChartSeg.Precedes LR.1 LR.2 ∧
      Disjoint LR.1.toSet LR.2.toSet ∧
      LR.1.toSet ∪ LR.2.toSet = box.toSet ∧
      LR.1.toSet ⊆ box.toSet ∧ LR.2.toSet ⊆ box.toSet ∧
      Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
      (W.restrict LR.1).toSet ∪ (W.restrict LR.2).toSet = (W.restrict box).toSet ∧
      (V i).val (W.restrict LR.1).toSet = t ∧
      (V i).val (W.restrict LR.2).toSet = (V i).val (W.restrict box).toSet - t)
      1 (cutChartIntervalWithSubVals W box i subVals t) := by
  have hrest_val : (W.restrict box).Valid := W.restrict_valid hW box
  have hsum_eq : subVals.sum = (V i).val (W.restrict box).toSet := by
    rw [hrest_val.val_toSet (V i), hsub]
  have finish : ∀ (x : ℝ), box.a ≤ x → x ≤ box.b →
      (V i).val ((W.restrict (box.splitAt x).1).toSet) = t →
      (box.splitAt x).1.Valid ∧ (box.splitAt x).2.Valid ∧
      ChartSeg.Precedes (box.splitAt x).1 (box.splitAt x).2 ∧
      Disjoint (box.splitAt x).1.toSet (box.splitAt x).2.toSet ∧
      (box.splitAt x).1.toSet ∪ (box.splitAt x).2.toSet = box.toSet ∧
      (box.splitAt x).1.toSet ⊆ box.toSet ∧ (box.splitAt x).2.toSet ⊆ box.toSet ∧
      Disjoint (W.restrict (box.splitAt x).1).toSet (W.restrict (box.splitAt x).2).toSet ∧
      (W.restrict (box.splitAt x).1).toSet ∪ (W.restrict (box.splitAt x).2).toSet =
        (W.restrict box).toSet ∧
      (V i).val (W.restrict (box.splitAt x).1).toSet = t ∧
      (V i).val (W.restrict (box.splitAt x).2).toSet = (V i).val (W.restrict box).toSet - t := by
    intro x hx1 hx2 hval1
    have hsp_v := ChartSeg.splitAt_valid hbox hx1 hx2
    have hsp_d := box.splitAt_disjoint x
    have hsp_u := ChartSeg.splitAt_union hx1 hx2
    have hr_d := W.restrict_disjoint hsp_d
    have hr_u : (W.restrict (box.splitAt x).1).toSet ∪ (W.restrict (box.splitAt x).2).toSet =
        (W.restrict box).toSet := by
      rw [W.restrict_union, hsp_u, ← W.restrict_toSet]
    have htot : (V i).val (W.restrict box).toSet =
        t + (V i).val (W.restrict (box.splitAt x).2).toSet := by
      rw [← hr_u, (V i).val_union_disjoint hr_d (Chart.measurableSet_toSet _), hval1]
    exact ⟨hsp_v.1, hsp_v.2, box.splitAt_precedes x, hsp_d, hsp_u,
      hsp_u ▸ Set.subset_union_left, hsp_u ▸ Set.subset_union_right,
      hr_d, hr_u, hval1, by linarith⟩
  unfold cutChartIntervalWithSubVals
  split_ifs with hle0
  · have ht_eq : t = 0 := le_antisymm hle0 ht0
    refine .pure (finish box.a le_rfl hbox.2.1 ?_)
    simp [ChartSeg.splitAt, ChartSeg.toSet, ht_eq]
  · have ht_pos : 0 < t := lt_of_not_ge hle0
    have hsub_ab : ∀ s' ∈ (W.restrict box).segs, box.a ≤ s'.a ∧ s'.b ≤ box.b := by
      intro s' hs'
      rcases List.mem_filterMap.mp hs' with ⟨s, _, hopt⟩
      rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
      exact ⟨le_max_right _ _, min_le_right _ _⟩
    refine spec_map (findCutPointPos_spec V i box.a box.b (W.restrict box).segs subVals t
      hrest_val hsub_ab hsub ht_pos (hsum_eq.symm ▸ ht1)) ?_
    rintro x ⟨_, hx1, hx2, hval_inter⟩
    refine finish x hx1 hx2 ?_
    have hset_eq : (W.restrict (box.splitAt x).1).toSet =
        (W.restrict box).toSet ∩ Set.Ico box.a x := by
      have hico_sub : Set.Ico box.a x ⊆ box.toSet := by
        have hsub1 : (box.splitAt x).1.toSet ⊆ box.toSet := by
          rw [← ChartSeg.splitAt_union hx1 hx2]
          exact Set.subset_union_left
        simpa [ChartSeg.splitAt, ChartSeg.toSet] using hsub1
      rw [W.restrict_toSet, W.restrict_toSet, Set.inter_assoc,
        Set.inter_eq_right.mpr hico_sub]
      rfl
    rw [hset_eq]
    exact hval_inter

theorem cutChartIntervalBoxes_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (box : ChartSeg) (i : Fin n) (wvals : List ℝ) (t : ℝ)
    (hW : W.Valid) (hbox : box.Valid)
    (hwvals : wvals = W.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (ht0 : 0 ≤ t) (ht1 : t ≤ (V i).val (W.restrict box).toSet) :
    RWTree.Spec V (fun LR =>
      LR.1.Valid ∧ LR.2.Valid ∧
      ChartSeg.Precedes LR.1 LR.2 ∧
      Disjoint LR.1.toSet LR.2.toSet ∧
      LR.1.toSet ∪ LR.2.toSet = box.toSet ∧
      LR.1.toSet ⊆ box.toSet ∧ LR.2.toSet ⊆ box.toSet ∧
      Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
      (W.restrict LR.1).toSet ∪ (W.restrict LR.2).toSet = (W.restrict box).toSet ∧
      (V i).val (W.restrict LR.1).toSet = t ∧
      (V i).val (W.restrict LR.2).toSet = (V i).val (W.restrict box).toSet - t)
      3 (cutChartIntervalBoxes W box i wvals t) := by
  change RWTree.Spec V _ (2 + 1) _
  exact (evalChartIntervalWithSegs_spec V W box i wvals hW hwvals).bind fun (_, subVals) ⟨_, hsub⟩ =>
    cutChartIntervalWithSubVals_spec V W box i subVals t hW hbox hsub ht0 ht1

/-! ## Section 3: Fractional Division Plans, Lemma A.1, Refund Translation, and Lemma F.2 -/

/-- The Appendix A entrance shortfall parameter `τ_k = (1000 * k)^{-12}` (p. 21, line 1082). -/
noncomputable def tauParam (k : ℕ) : ℝ :=
  ((1000 * (k : ℝ)) ^ (12 : ℕ))⁻¹

lemma tauParam_pos {k : ℕ} (hk : 0 < k) : 0 < tauParam k := by
  unfold tauParam
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

lemma tauParam_nonneg (k : ℕ) : 0 ≤ tauParam k := by
  unfold tauParam
  positivity

lemma card_sq_mul_tauParam_le_quarter {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (2 : ℕ) * tauParam k ≤ 1 / 4 := by
  unfold tauParam
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hpow : (4 : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤ (1000 * (k : ℝ)) ^ (12 : ℕ) := by
    have h1 : (k : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ (12 : ℕ) :=
      pow_le_pow_right₀ hk1 (by norm_num)
    have h2 : (4 : ℝ) ≤ (1000 : ℝ) ^ (12 : ℕ) := by norm_num
    calc
      (4 : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤ (1000 : ℝ) ^ (12 : ℕ) * (k : ℝ) ^ (12 : ℕ) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (1000 * (k : ℝ)) ^ (12 : ℕ) := by rw [mul_pow]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hden_pos : (0 : ℝ) < (1000 * (k : ℝ)) ^ (12 : ℕ) := by positivity
  calc
    (k : ℝ) ^ (2 : ℕ) * ((1000 * (k : ℝ)) ^ (12 : ℕ))⁻¹ * 4
        = (4 * (k : ℝ) ^ (2 : ℕ)) / (1000 * (k : ℝ)) ^ (12 : ℕ) := by ring
    _ ≤ 1 := (div_le_one hden_pos).mpr hpow

/-- A fractional division plan on chart `B` with step density `w` (`w = 1` for a physical bank,
or `w = 1 - ∑_j a_j` for an effective bank after promised refunds), open graph `G`, fixed unnormalized
score table `A`, buyer valuations `v`, and shortfall tolerance `τ` (lines 1098–1108 & 1169–1179). -/
structure WeightedDivisionPlan {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (w : StepFn B) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation) (τ : ℝ) where
  /-- Nonnegative step rate `f l` assigned to each title `l` on `B`. -/
  f : Title → StepFn B
  /-- Constant spare density `S = 1 - ∑_l f_l`. -/
  spare : ℝ
  /-- Division margin parameter `0 < β ≤ S`. -/
  beta : ℝ
  /-- Perfect matching of `G`. -/
  M : Buyer ≃ Title
  /-- Group assignment of matched pairs: `none` for bank-null buyers, `some p` for positive parts. -/
  part : Buyer → Option ℕ
  f_nonneg : ∀ (l : Title) (r : Fin B.segs.length), 0 ≤ f l r
  const_spare : ∀ r : Fin B.segs.length, 1 - ∑ l : Title, f l r = spare
  beta_pos : 0 < beta
  beta_le_spare : beta ≤ spare
  is_matching : G.IsPerfectMatching M
  part_none_iff : ∀ i : Buyer, part i = none ↔ stepIntegral B w (v i) = 0
  within_shortfall :
    ∀ (i : Buyer) (l : Title),
      0 < stepIntegral B w (v i) →
      (i, l) ∈ G.edges →
      part (M.symm l) = part i →
      (A i l + stepIntegral B (fun r => w r * f l r) (v i)) -
        (A i (M i) + stepIntegral B (fun r => w r * f (M i) r) (v i)) ≤
        τ * beta * stepIntegral B w (v i)
  outside_lead :
    ∀ (i : Buyer) (l : Title),
      0 < stepIntegral B w (v i) →
      (i, l) ∈ G.edges →
      part (M.symm l) ≠ part i →
      4 * beta * stepIntegral B w (v i) ≤
        (A i (M i) + stepIntegral B (fun r => w r * f (M i) r) (v i)) -
          (A i l + stepIntegral B (fun r => w r * f l r) (v i))
  null_favorite :
    ∀ (i : Buyer) (l : Title),
      stepIntegral B w (v i) = 0 →
      (i, l) ∈ G.edges →
      A i l ≤ A i (M i) ∧
      A i l + stepIntegral B (fun r => w r * f l r) (v i) ≤
        A i (M i) + stepIntegral B (fun r => w r * f (M i) r) (v i)

/-- Physical fractional division plan on bank `B` (`w = 1`, tolerance `τ_k = (1000 * k)^{-12}`,
Appendix A, lines 1098–1108). -/
abbrev FractionalDivisionPlan {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation) :=
  WeightedDivisionPlan B 1 G A v (tauParam (Fintype.card Buyer))

namespace WeightedDivisionPlan

variable {Buyer Title : Type*}
  [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
  {B : Chart} {w : StepFn B} {G : BipOpenGraph Buyer Title}
  {A : Buyer → Title → ℝ} {v : Buyer → CakeValuation} {τ : ℝ}

/-- A division is proper when at least two nonempty groups result, counting positive parts and the
group of null buyers (lines 1103–1105). -/
def IsProper (P : WeightedDivisionPlan B w G A v τ) : Prop :=
  2 ≤ (Finset.univ.image P.part).card

lemma isProper_of_ne (P : WeightedDivisionPlan B w G A v τ)
    {i₁ i₂ : Buyer} (hne : P.part i₁ ≠ P.part i₂) : P.IsProper := by
  unfold IsProper
  have hsub : ({P.part i₁, P.part i₂} : Finset (Option ℕ)) ⊆ Finset.univ.image P.part := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem P.part (Finset.mem_univ i₁)
    · exact Finset.mem_image_of_mem P.part (Finset.mem_univ i₂)
  calc
    2 = ({P.part i₁, P.part i₂} : Finset (Option ℕ)).card :=
      (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.image P.part).card := Finset.card_le_card hsub

/-- Monotonicity of `WeightedDivisionPlan` in the shortfall tolerance `τ`. -/
def mono_tau {τ' : ℝ} (P : WeightedDivisionPlan B w G A v τ) (hle : τ ≤ τ') :
    WeightedDivisionPlan B w G A v τ' :=
  { P with
    within_shortfall := fun i l hpos hedge hpart =>
      (P.within_shortfall i l hpos hedge hpart).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle P.beta_pos.le) hpos.le }

end WeightedDivisionPlan

namespace FractionalDivisionPlan

variable {Buyer Title : Type*}
  [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
  {B : Chart} {G : BipOpenGraph Buyer Title}
  {A : Buyer → Title → ℝ} {v : Buyer → CakeValuation}

lemma within_shortfall_phys (P : FractionalDivisionPlan B G A v) (hB : B.Valid)
    {i : Buyer} {l : Title} (hpos : 0 < (v i).val B.toSet)
    (hedge : (i, l) ∈ G.edges) (hpart : P.part (P.M.symm l) = P.part i) :
    (A i l + stepIntegral B (P.f l) (v i)) -
      (A i (P.M i) + stepIntegral B (P.f (P.M i)) (v i)) ≤
      tauParam (Fintype.card Buyer) * P.beta * (v i).val B.toSet := by
  have h1 : stepIntegral B 1 (v i) = (v i).val B.toSet := stepIntegral_one hB (v i)
  have h := P.within_shortfall i l (h1.symm ▸ hpos) hedge hpart
  simpa [h1, one_mul] using h

lemma outside_lead_phys (P : FractionalDivisionPlan B G A v) (hB : B.Valid)
    {i : Buyer} {l : Title} (hpos : 0 < (v i).val B.toSet)
    (hedge : (i, l) ∈ G.edges) (hpart : P.part (P.M.symm l) ≠ P.part i) :
    4 * P.beta * (v i).val B.toSet ≤
      (A i (P.M i) + stepIntegral B (P.f (P.M i)) (v i)) -
        (A i l + stepIntegral B (P.f l) (v i)) := by
  have h1 : stepIntegral B 1 (v i) = (v i).val B.toSet := stepIntegral_one hB (v i)
  have h := P.outside_lead i l (h1.symm ▸ hpos) hedge hpart
  simpa [h1, one_mul] using h

end FractionalDivisionPlan

/-! ### Consecutive Gap of Width `≥ r / (k - 1)` from Range `r > 0` (p. 22, lines 1150–1151) -/

/-- Sorted means of range at least `r > 0` among `k` buyers have an empty open gap `(u_low, u_high)`
of width `u_high - u_low ≥ r / (k - 1) > 0` separating the buyers into two nonempty sets
`{i | q i ≤ u_low}` and `{i | u_high ≤ q i}` (Appendix A.2, lines 1150–1151). -/
lemma exists_mean_gap_of_range {Buyer : Type*} [Fintype Buyer] [DecidableEq Buyer]
    (q : Buyer → ℝ) {r : ℝ} (hr : 0 < r)
    {i_min i_max : Buyer} (hrange : r ≤ q i_max - q i_min) :
    ∃ u_low u_high : ℝ,
      r / ((Fintype.card Buyer : ℝ) - 1) ≤ u_high - u_low ∧
      0 < u_high - u_low ∧
      (∀ i : Buyer, q i ≤ u_low ∨ u_high ≤ q i) ∧
      (∃ i : Buyer, q i ≤ u_low) ∧
      (∃ i : Buyer, u_high ≤ q i) := by
  have hne_univ : (Finset.univ : Finset Buyer).Nonempty := ⟨i_min, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne_univ q
  obtain ⟨i₁, _, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hne_univ q
  set a₀ := (Finset.univ : Finset Buyer).inf' hne_univ q
  set b₀ := (Finset.univ : Finset Buyer).sup' hne_univ q
  have ha₀_le : ∀ i : Buyer, a₀ ≤ q i := fun i => Finset.inf'_le q (Finset.mem_univ i)
  have hle_b₀ : ∀ i : Buyer, q i ≤ b₀ := fun i => Finset.le_sup' q (Finset.mem_univ i)
  have hR : r ≤ b₀ - a₀ := by
    have h1 := ha₀_le i_min
    have h2 := hle_b₀ i_max
    linarith
  have hR_pos : 0 < b₀ - a₀ := hr.trans_le hR
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by
    intro hEq
    subst hEq
    linarith [hi₀_eq, hi₁_eq]
  set k := Fintype.card Buyer
  have hk_ge2 : 2 ≤ k := by
    have hsub : ({i₀, i₁} : Finset Buyer) ⊆ Finset.univ := Finset.subset_univ _
    calc
      2 = ({i₀, i₁} : Finset Buyer).card := (Finset.card_pair hi₀_ne_i₁).symm
      _ ≤ (Finset.univ : Finset Buyer).card := Finset.card_le_card hsub
      _ = k := rfl
  have hk1_pos_nat : 0 < k - 1 := by omega
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    rw [← hk1_cast]
    exact Nat.cast_pos.mpr hk1_pos_nat
  set g := (b₀ - a₀) / ((k : ℝ) - 1)
  have hg_pos : 0 < g := div_pos hR_pos hk1_pos
  have hg_ge : r / ((k : ℝ) - 1) ≤ g := div_le_div_of_nonneg_right hR hk1_pos.le
  -- Partition open intervals J_m = (a₀ + m * g, a₀ + (m + 1) * g) for m < k - 1
  let B : ℕ → Finset Buyer := fun m =>
    Finset.univ.filter (fun i => a₀ + (m : ℝ) * g < q i ∧ q i < a₀ + ((m : ℝ) + 1) * g)
  have hex_empty : ∃ m ∈ Finset.range (k - 1), B m = ∅ := by
    by_contra hnone
    push Not at hnone
    have hcard_ge : ∀ m ∈ Finset.range (k - 1), 1 ≤ (B m).card := fun m hm =>
      Finset.card_pos.mpr (hnone m hm)
    have hdisj : (Finset.range (k - 1) : Set ℕ).PairwiseDisjoint B := by
      intro m₁ _ m₂ _ hne_m
      change Disjoint (B m₁) (B m₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        have : a₀ + ((m₁ : ℝ) + 1) * g ≤ a₀ + (m₂ : ℝ) * g := by nlinarith
        linarith
      · exact hne_m rfl
      · have hm_le : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        have : a₀ + ((m₂ : ℝ) + 1) * g ≤ a₀ + (m₁ : ℝ) * g := by nlinarith
        linarith
    have hsub : (Finset.range (k - 1)).biUnion B ⊆ Finset.univ \ {i₀, i₁} := by
      intro i hi
      simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      rcases hi with ⟨m, hm_lt, hlo, hhi⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      constructor
      · intro hEq
        subst hEq
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * g := by positivity
        linarith [hi₀_eq]
      · intro hEq
        subst hEq
        have hm_top : (m : ℝ) + 1 ≤ (k : ℝ) - 1 := by
          rw [← hk1_cast]
          exact_mod_cast (Nat.succ_le_of_lt hm_lt)
        have htop_eq : a₀ + ((k : ℝ) - 1) * g = b₀ := by
          dsimp [g]
          rw [mul_div_cancel₀ _ hk1_pos.ne']
          ring
        have : a₀ + ((m : ℝ) + 1) * g ≤ b₀ := by nlinarith
        linarith [hi₁_eq]
    have hcard_union : ((Finset.range (k - 1)).biUnion B).card ≤ k - 2 := by
      have hpair_sub : ({i₀, i₁} : Finset Buyer) ⊆ Finset.univ := Finset.subset_univ _
      have hsdiff_card : (Finset.univ \ ({i₀, i₁} : Finset Buyer)).card = k - 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub,
          Finset.card_pair hi₀_ne_i₁, Finset.card_univ]
      exact (Finset.card_le_card hsub).trans (le_of_eq hsdiff_card)
    have hsum_card : k - 1 ≤ ((Finset.range (k - 1)).biUnion B).card := by
      rw [Finset.card_biUnion hdisj]
      calc
        k - 1 = ∑ _m ∈ Finset.range (k - 1), 1 := by simp
        _ ≤ ∑ m ∈ Finset.range (k - 1), (B m).card := Finset.sum_le_sum hcard_ge
    omega
  rcases hex_empty with ⟨m, hm_mem, hBm_empty⟩
  have hm_lt : m < k - 1 := Finset.mem_range.mp hm_mem
  refine ⟨a₀ + (m : ℝ) * g, a₀ + ((m : ℝ) + 1) * g, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf at hg_ge ⊢
    linarith
  · linarith
  · intro i
    have hnot : i ∉ B m := by simp [hBm_empty]
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
    exact hnot
  · refine ⟨i₀, ?_⟩
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * g := by positivity
    linarith [hi₀_eq]
  · refine ⟨i₁, ?_⟩
    have hm_top : (m : ℝ) + 1 ≤ (k : ℝ) - 1 := by
      rw [← hk1_cast]
      exact_mod_cast (Nat.succ_le_of_lt hm_lt)
    have htop_eq : a₀ + ((k : ℝ) - 1) * g = b₀ := by
      dsimp [g]
      rw [mul_div_cancel₀ _ hk1_pos.ne']
      ring
    have : a₀ + ((m : ℝ) + 1) * g ≤ b₀ := by nlinarith
    linarith [hi₁_eq]

/-! ### Lemma A.1: Splitting at a Difference of Means (`res:A.1`, p. 22, lines 1154–1167) -/

/-- **Lemma A.1 (Splitting at a difference of means)**, general weighted form (`res:A.1`, p. 22,
lines 1154–1167): on bank `B` with nonnegative density `w` and positive bank value
`U_i = ∫_B w dv_i > 0` in every row, suppose the normalized fixed table `A_i / U_i` has supporting
subsidies `p` of total `∑_l p_l ≤ 1/4`. For any recorded `Q : B → [0, 1]` whose effective means
`q_i = (∫_B Q w dv_i) / U_i` have a gap `g = u_high - u_low > 0` separating the buyers into two
nonempty sets `{q_i ≤ u_low}` and `{u_high ≤ q_i}`, there is a proper fractional division plan across
the gap with `β = g / (1000 * k)`, spare `2 * β`, and zero within-part shortfall (hence valid for
every tolerance `τ ≥ 0`). -/
theorem lemma_A1_weighted {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (Q : StepFn B) {u_low u_high τ : ℝ}
    (hw_nn : ∀ r, 0 ≤ w r)
    (hU_pos : ∀ i : Buyer, 0 < stepIntegral B w (v i))
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / stepIntegral B w (v i)) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hQ : ∀ r, 0 ≤ Q r ∧ Q r ≤ 1)
    (hg_pos : 0 < u_high - u_low)
    (hsep : ∀ i : Buyer,
      stepIntegral B (fun r => w r * Q r) (v i) / stepIntegral B w (v i) ≤ u_low ∨
      u_high ≤ stepIntegral B (fun r => w r * Q r) (v i) / stepIntegral B w (v i))
    (hne_low : ∃ i : Buyer,
      stepIntegral B (fun r => w r * Q r) (v i) / stepIntegral B w (v i) ≤ u_low)
    (hne_high : ∃ i : Buyer,
      u_high ≤ stepIntegral B (fun r => w r * Q r) (v i) / stepIntegral B w (v i))
    (hτ : 0 ≤ τ) :
    ∃ P : WeightedDivisionPlan B w G A v τ,
      P.M = M ∧
      P.beta = (u_high - u_low) / (1000 * (Fintype.card Buyer : ℝ)) ∧
      P.spare = 2 * P.beta ∧
      P.IsProper := by
  let U : Buyer → ℝ := fun i => stepIntegral B w (v i)
  let q : Buyer → ℝ := fun i => stepIntegral B (fun r => w r * Q r) (v i) / U i
  have hq_bounds : ∀ i : Buyer, 0 ≤ q i ∧ q i ≤ 1 := by
    intro i
    have hUi : 0 < U i := hU_pos i
    have hnn : 0 ≤ stepIntegral B (fun r => w r * Q r) (v i) :=
      stepIntegral_nonneg B (fun r => mul_nonneg (hw_nn r) (hQ r).1) (v i)
    have hle : stepIntegral B (fun r => w r * Q r) (v i) ≤ U i :=
      stepIntegral_mono B (fun r => mul_le_of_le_one_right (hw_nn r) (hQ r).2) (v i)
    exact ⟨div_nonneg hnn hUi.le, (div_le_one hUi).mpr hle⟩
  rcases hne_low with ⟨i_lo, hi_lo⟩
  rcases hne_high with ⟨i_hi, hi_hi⟩
  have hu_low_nn : 0 ≤ u_low := (hq_bounds i_lo).1.trans hi_lo
  have hu_high_le1 : u_high ≤ 1 := hi_hi.trans (hq_bounds i_hi).2
  set g := u_high - u_low
  have hg_le1 : g ≤ 1 := by linarith
  set m := (u_low + u_high) / 2
  have hm_bounds : 0 ≤ m ∧ m ≤ 1 := by dsimp [m]; constructor <;> linarith
  have hi_ne : i_lo ≠ i_hi := by
    intro hEq
    subst hEq
    linarith
  set k := Fintype.card Buyer
  have hk_title : Fintype.card Title = k := (Fintype.card_congr M).symm
  have hk_ge2 : 2 ≤ k := by
    calc
      2 = ({i_lo, i_hi} : Finset Buyer).card := (Finset.card_pair hi_ne).symm
      _ ≤ (Finset.univ : Finset Buyer).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set β := g / (1000 * (k : ℝ))
  have hβ_pos : 0 < β := div_pos hg_pos (by positivity)
  have hβ_le : β ≤ 1 / 2000 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    dsimp [β]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2000)]
    nlinarith
  let I_pos : Finset Buyer := Finset.univ.filter (fun i => u_high ≤ q i)
  let I_neg : Finset Buyer := Finset.univ.filter (fun i => ¬ (u_high ≤ q i))
  have hcard_sum : I_pos.card + I_neg.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Buyer))
      (p := fun i => u_high ≤ q i)
    simpa [I_pos, I_neg, k] using this
  have hcard_sum_cast : (I_pos.card : ℝ) + (I_neg.card : ℝ) = (k : ℝ) := by
    exact_mod_cast hcard_sum
  have hi_hi_mem : i_hi ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_hi⟩
  have hi_lo_not_mem : i_lo ∉ I_pos := by
    simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  let base : Title → ℝ := fun j => p j + (1 - 2 * β - ∑ l : Title, p l) / (k : ℝ)
  let f : Title → StepFn B := fun j r =>
    if M.symm j ∈ I_pos then
      base j + (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
    else
      base j - (I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
  let part : Buyer → Option ℕ := fun i => if i ∈ I_pos then some 1 else some 0
  have hf_nn : ∀ (j : Title) (r : Fin B.segs.length), 0 ≤ f j r := by
    intro j r
    have hpj : 0 ≤ p j := hp_supp.1 j
    have hrem : 1 / 2 ≤ 1 - 2 * β - ∑ l : Title, p l := by linarith
    have hbase_ge : 1 / (2 * (k : ℝ)) ≤ base j := by
      dsimp [base]
      have hdiv : (1 / 2 : ℝ) / (k : ℝ) ≤ (1 - 2 * β - ∑ l : Title, p l) / (k : ℝ) :=
        div_le_div_of_nonneg_right hrem hk_pos.le
      have hrewrite : (1 / 2 : ℝ) / (k : ℝ) = 1 / (2 * (k : ℝ)) := by ring
      linarith
    have hQm : |Q r - m| ≤ 1 := abs_le.mpr ⟨by linarith [(hQ r).1, hm_bounds.2],
      by linarith [(hQ r).2, hm_bounds.1]⟩
    have hQm_lo : -1 ≤ Q r - m := (abs_le.mp hQm).1
    have hQm_hi : Q r - m ≤ 1 := (abs_le.mp hQm).2
    have hpos_le : (I_pos.card : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) I_neg.card]
    have hneg_le : (I_neg.card : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) I_pos.card]
    have hden_pos : (0 : ℝ) < 8 * (k : ℝ) ^ (2 : ℕ) := by positivity
    have hbound1 : |(I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))| ≤ 1 / (8 * (k : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos]
      have hmul : (I_neg.card : ℝ) * |Q r - m| ≤ (k : ℝ) * 1 :=
        mul_le_mul hneg_le hQm (abs_nonneg _) hk_pos.le
      calc
        (I_neg.card : ℝ) * |Q r - m| / (8 * (k : ℝ) ^ (2 : ℕ))
            ≤ ((k : ℝ) * 1) / (8 * (k : ℝ) ^ (2 : ℕ)) :=
          div_le_div_of_nonneg_right hmul hden_pos.le
        _ = 1 / (8 * (k : ℝ)) := by
          field_simp [hk_pos.ne']
    have hbound2 : |(I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))| ≤ 1 / (8 * (k : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos]
      have hmul : (I_pos.card : ℝ) * |Q r - m| ≤ (k : ℝ) * 1 :=
        mul_le_mul hpos_le hQm (abs_nonneg _) hk_pos.le
      calc
        (I_pos.card : ℝ) * |Q r - m| / (8 * (k : ℝ) ^ (2 : ℕ))
            ≤ ((k : ℝ) * 1) / (8 * (k : ℝ) ^ (2 : ℕ)) :=
          div_le_div_of_nonneg_right hmul hden_pos.le
        _ = 1 / (8 * (k : ℝ)) := by
          field_simp [hk_pos.ne']
    have h1_ge : 1 / (8 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp [f]
    split_ifs
    · have := (abs_le.mp hbound1).1; linarith
    · have := (abs_le.mp hbound2).2; linarith
  have hspare : ∀ r : Fin B.segs.length, 1 - ∑ j : Title, f j r = 2 * β := by
    intro r
    -- Reindex sum over Title to sum over Buyer via M
    have hsum_M : (∑ j : Title, f j r) = ∑ i : Buyer, f (M i) r :=
      (Equiv.sum_comp M (fun j => f j r)).symm
    rw [hsum_M]
    have hsum_base : (∑ i : Buyer, base (M i)) = 1 - 2 * β := by
      dsimp [base]
      rw [Finset.sum_add_distrib, Equiv.sum_comp M p, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hk_eq : (Fintype.card Buyer : ℝ) = (k : ℝ) := rfl
      rw [hk_eq, mul_div_cancel₀ _ hk_pos.ne']
      ring
    have hsum_pert :
        (∑ i : Buyer,
          (if i ∈ I_pos then
            (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
           else
            -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Buyer => i ∈ I_pos)]
      have hf1 : Finset.univ.filter (fun i : Buyer => i ∈ I_pos) = I_pos := by
        ext i; simp
      have hf2 : Finset.univ.filter (fun i : Buyer => ¬ (i ∈ I_pos)) = I_neg := by
        ext i; simp [I_pos, I_neg]
      rw [hf1, hf2]
      have hs1 : (∑ i ∈ I_pos,
          (if i ∈ I_pos then
            (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
           else
            -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) =
          (I_pos.card : ℝ) * ((I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) := by
        calc
          _ = ∑ _i ∈ I_pos, ((I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) :=
            Finset.sum_congr rfl fun i hi => by simp [hi]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hs2 : (∑ i ∈ I_neg,
          (if i ∈ I_pos then
            (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
           else
            -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) =
          (I_neg.card : ℝ) * (-((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))) := by
        have hnot_mem : ∀ i ∈ I_neg, ¬ (i ∈ I_pos) := by
          intro i hi
          simp only [I_pos, I_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        calc
          _ = ∑ _i ∈ I_neg, (-((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))) :=
            Finset.sum_congr rfl fun i hi => by simp [hnot_mem i hi]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hs1, hs2]
      ring
    have hsplit :
        (∑ i : Buyer, f (M i) r) =
          (∑ i : Buyer, base (M i)) +
          (∑ i : Buyer,
            (if i ∈ I_pos then
              (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
             else
              -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> ring
    linarith
  -- Supporting inequality in unnormalized units
  have hsupp_unnorm : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
      A i l + p l * U i ≤ A i (M i) + p (M i) * U i := by
    intro i l hedge
    have hUi : 0 < U i := hU_pos i
    have hdiv := hp_supp.2 i l hedge
    have hmul := mul_le_mul_of_nonneg_right hdiv hUi.le
    rwa [add_mul, add_mul, div_mul_cancel₀ _ hUi.ne', div_mul_cancel₀ _ hUi.ne'] at hmul
  --Integral of (Q - m) * w against v i equals (q i - m) * U i
  have hint_Qm : ∀ i : Buyer,
      stepIntegral B (fun r => w r * (Q r - m)) (v i) = (q i - m) * U i := by
    intro i
    have hUi : 0 < U i := hU_pos i
    have hsub_fn : (fun r => w r * (Q r - m)) =
        (fun r => w r * Q r) - (fun r => m * w r) := by
      ext r
      simp only [Pi.sub_apply]
      ring
    rw [hsub_fn, stepIntegral_sub, stepIntegral_smul]
    have hqi : stepIntegral B (fun r => w r * Q r) (v i) = q i * U i := by
      dsimp [q]
      exact (div_mul_cancel₀ _ hUi.ne').symm
    rw [hqi]
    ring
  let plan : WeightedDivisionPlan B w G A v τ :=
    { f := f
      spare := 2 * β
      beta := β
      M := M
      part := part
      f_nonneg := hf_nn
      const_spare := hspare
      beta_pos := hβ_pos
      beta_le_spare := by linarith
      is_matching := hM
      part_none_iff := fun i => by
        have hUi : stepIntegral B w (v i) ≠ 0 := (hU_pos i).ne'
        dsimp [part]
        split_ifs <;> simp [hUi]
      within_shortfall := by
        intro i l hpos hedge hpart_eq
        have hmem_iff : (M.symm l ∈ I_pos) ↔ (i ∈ I_pos) := by
          dsimp [part] at hpart_eq
          by_cases h1 : M.symm l ∈ I_pos <;> by_cases h2 : i ∈ I_pos <;>
            simp [h1, h2] at hpart_eq ⊢
        have hdiff_fn :
            (fun r => w r * f l r) - (fun r => w r * f (M i) r) =
              fun r => (p l - p (M i)) * w r := by
          ext r
          dsimp [f, base]
          simp only [Equiv.symm_apply_apply]
          by_cases hi : i ∈ I_pos
          · have hl : M.symm l ∈ I_pos := hmem_iff.mpr hi
            simp only [hi, hl, ↓reduceIte]; ring
          · have hl : M.symm l ∉ I_pos := fun h => hi (hmem_iff.mp h)
            simp only [hi, hl, ↓reduceIte]; ring
        have hint_diff :
            stepIntegral B (fun r => w r * f l r) (v i) -
              stepIntegral B (fun r => w r * f (M i) r) (v i) =
              (p l - p (M i)) * U i := by
          rw [← stepIntegral_sub, hdiff_fn, stepIntegral_smul]
        have hle0 :
            (A i l + stepIntegral B (fun r => w r * f l r) (v i)) -
              (A i (M i) + stepIntegral B (fun r => w r * f (M i) r) (v i)) ≤ 0 := by
          have hs := hsupp_unnorm i l hedge
          linarith
        exact hle0.trans (by positivity)
      outside_lead := by
        intro i l hpos hedge hpart_ne
        have hUi : 0 < U i := hpos
        have hs := hsupp_unnorm i l hedge
        by_cases hi : i ∈ I_pos
        · have hl : M.symm l ∉ I_pos := by
            intro h
            apply hpart_ne
            dsimp [part]; simp [hi, h]
          have hdiff_fn :
              (fun r => w r * f (M i) r) - (fun r => w r * f l r) =
                (fun r => (p (M i) - p l) * w r) +
                (fun r => (1 / (8 * (k : ℝ))) * (w r * (Q r - m))) := by
            ext r
            dsimp [f, base]
            simp only [Equiv.symm_apply_apply, hi, hl, ↓reduceIte]
            have hsum_c : (I_neg.card : ℝ) + (I_pos.card : ℝ) = (k : ℝ) := by
              linarith [hcard_sum_cast]
            calc
              w r * (p (M i) + (1 - 2 * β - ∑ l', p l') / (k : ℝ) +
                  (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) -
                w r * (p l + (1 - 2 * β - ∑ l', p l') / (k : ℝ) -
                  (I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))
                  = (p (M i) - p l) * w r +
                      (((I_neg.card : ℝ) + (I_pos.card : ℝ)) / (8 * (k : ℝ) ^ (2 : ℕ))) *
                        (w r * (Q r - m)) := by ring
              _ = (p (M i) - p l) * w r +
                    (1 / (8 * (k : ℝ))) * (w r * (Q r - m)) := by
                  rw [hsum_c]
                  congr 2
                  field_simp [hk_pos.ne']
          have hint_diff :
              stepIntegral B (fun r => w r * f (M i) r) (v i) -
                stepIntegral B (fun r => w r * f l r) (v i) =
                (p (M i) - p l) * U i + ((q i - m) / (8 * (k : ℝ))) * U i := by
            rw [← stepIntegral_sub, hdiff_fn, stepIntegral_add, stepIntegral_smul,
              stepIntegral_smul, hint_Qm i]
            ring
          have hqi_hi : u_high ≤ q i := (Finset.mem_filter.mp hi).2
          have hqm_ge : g / 2 ≤ q i - m := by dsimp [g, m]; linarith
          have hgain_ge : 4 * β ≤ (q i - m) / (8 * (k : ℝ)) := by
            have h1 : (g / 2) / (8 * (k : ℝ)) ≤ (q i - m) / (8 * (k : ℝ)) :=
              div_le_div_of_nonneg_right hqm_ge (by positivity)
            have h2 : 4 * β ≤ (g / 2) / (8 * (k : ℝ)) := by
              dsimp [β]
              rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact h2.trans h1
          have hgain_U : 4 * β * U i ≤ ((q i - m) / (8 * (k : ℝ))) * U i :=
            mul_le_mul_of_nonneg_right hgain_ge hUi.le
          linarith
        · have hl : M.symm l ∈ I_pos := by
            by_contra hnot
            apply hpart_ne
            dsimp [part]; simp [hi, hnot]
          have hdiff_fn :
              (fun r => w r * f (M i) r) - (fun r => w r * f l r) =
                (fun r => (p (M i) - p l) * w r) -
                (fun r => (1 / (8 * (k : ℝ))) * (w r * (Q r - m))) := by
            ext r
            dsimp [f, base]
            simp only [Equiv.symm_apply_apply, hi, hl, ↓reduceIte]
            have hsum_c : (I_pos.card : ℝ) + (I_neg.card : ℝ) = (k : ℝ) := hcard_sum_cast
            calc
              w r * (p (M i) + (1 - 2 * β - ∑ l', p l') / (k : ℝ) -
                  (I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) -
                w r * (p l + (1 - 2 * β - ∑ l', p l') / (k : ℝ) +
                  (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))
                  = (p (M i) - p l) * w r -
                      (((I_pos.card : ℝ) + (I_neg.card : ℝ)) / (8 * (k : ℝ) ^ (2 : ℕ))) *
                        (w r * (Q r - m)) := by ring
              _ = (p (M i) - p l) * w r -
                    (1 / (8 * (k : ℝ))) * (w r * (Q r - m)) := by
                  rw [hsum_c]
                  congr 2
                  field_simp [hk_pos.ne']
          have hint_diff :
              stepIntegral B (fun r => w r * f (M i) r) (v i) -
                stepIntegral B (fun r => w r * f l r) (v i) =
                (p (M i) - p l) * U i + ((m - q i) / (8 * (k : ℝ))) * U i := by
            rw [← stepIntegral_sub, hdiff_fn, stepIntegral_sub, stepIntegral_smul,
              stepIntegral_smul, hint_Qm i]
            ring
          have hqi_lo : q i ≤ u_low := by
            rcases hsep i with hle | hge
            · exact hle
            · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
          have hmq_ge : g / 2 ≤ m - q i := by dsimp [g, m]; linarith
          have hgain_ge : 4 * β ≤ (m - q i) / (8 * (k : ℝ)) := by
            have h1 : (g / 2) / (8 * (k : ℝ)) ≤ (m - q i) / (8 * (k : ℝ)) :=
              div_le_div_of_nonneg_right hmq_ge (by positivity)
            have h2 : 4 * β ≤ (g / 2) / (8 * (k : ℝ)) := by
              dsimp [β]
              rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact h2.trans h1
          have hgain_U : 4 * β * U i ≤ ((m - q i) / (8 * (k : ℝ))) * U i :=
            mul_le_mul_of_nonneg_right hgain_ge hUi.le
          linarith
      null_favorite := fun i _ hzero _ => False.elim ((hU_pos i).ne' hzero) }
  refine ⟨plan, rfl, rfl, rfl, ?_⟩
  refine plan.isProper_of_ne (i₁ := i_hi) (i₂ := i_lo) ?_
  change part i_hi ≠ part i_lo
  simp [part, hi_hi_mem, hi_lo_not_mem]

/-- **Lemma A.1 (Splitting at a difference of means)** on a physical positive bank `B` (`res:A.1`,
p. 22, lines 1154–1159). -/
theorem lemma_A1_mean_gap_split {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (hB : B.Valid)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (Q : StepFn B) {u_low u_high : ℝ}
    (hB_pos : ∀ i : Buyer, 0 < (v i).val B.toSet)
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / (v i).val B.toSet) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hQ : ∀ r, 0 ≤ Q r ∧ Q r ≤ 1)
    (hg_pos : 0 < u_high - u_low)
    (hsep : ∀ i : Buyer,
      stepIntegral B Q (v i) / (v i).val B.toSet ≤ u_low ∨
      u_high ≤ stepIntegral B Q (v i) / (v i).val B.toSet)
    (hne_low : ∃ i : Buyer, stepIntegral B Q (v i) / (v i).val B.toSet ≤ u_low)
    (hne_high : ∃ i : Buyer, u_high ≤ stepIntegral B Q (v i) / (v i).val B.toSet) :
    ∃ P : FractionalDivisionPlan B G A v,
      P.M = M ∧
      P.beta = (u_high - u_low) / (1000 * (Fintype.card Buyer : ℝ)) ∧
      P.spare = 2 * P.beta ∧
      P.IsProper := by
  have h1 : ∀ i : Buyer, stepIntegral B 1 (v i) = (v i).val B.toSet :=
    fun i => stepIntegral_one hB (v i)
  have h1Q : ∀ i : Buyer, stepIntegral B (fun r => (1 : StepFn B) r * Q r) (v i) =
      stepIntegral B Q (v i) := by
    intro i; simp [one_mul]
  exact lemma_A1_weighted B 1 G A v M p Q
    (fun _ => zero_le_one)
    (fun i => (h1 i).symm ▸ hB_pos i)
    hM
    (by simpa [h1] using hp_supp)
    hp_sum hQ hg_pos
    (fun i => by simpa [h1, h1Q] using hsep i)
    (by simpa [h1, h1Q] using hne_low)
    (by simpa [h1, h1Q] using hne_high)
    (tauParam_nonneg _)

/-- Corollary combining `exists_mean_gap_of_range` and `lemma_A1_weighted`: any recorded
`Q : B → [0, 1]` whose effective means have range at least `r > 0` yields a proper fractional
division plan with `β ≥ r / (1000 * k * (k - 1))` and spare `2 * β`. -/
theorem lemma_A1_of_mean_range {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (Q : StepFn B) {r_range τ : ℝ} {i₁ i₂ : Buyer}
    (hw_nn : ∀ r, 0 ≤ w r)
    (hU_pos : ∀ i : Buyer, 0 < stepIntegral B w (v i))
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / stepIntegral B w (v i)) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hQ : ∀ r, 0 ≤ Q r ∧ Q r ≤ 1)
    (hr_pos : 0 < r_range)
    (hrange : r_range ≤
      stepIntegral B (fun r => w r * Q r) (v i₂) / stepIntegral B w (v i₂) -
      stepIntegral B (fun r => w r * Q r) (v i₁) / stepIntegral B w (v i₁))
    (hτ : 0 ≤ τ) :
    ∃ P : WeightedDivisionPlan B w G A v τ,
      P.M = M ∧
      r_range / (1000 * (Fintype.card Buyer : ℝ) * ((Fintype.card Buyer : ℝ) - 1)) ≤ P.beta ∧
      P.spare = 2 * P.beta ∧
      P.IsProper := by
  obtain ⟨u_low, u_high, hgap_ge, hgap_pos, hsep, hlo, hhi⟩ :=
    exists_mean_gap_of_range
      (fun i => stepIntegral B (fun r => w r * Q r) (v i) / stepIntegral B w (v i))
      hr_pos hrange
  obtain ⟨P, hPM, hPbeta, hPspare, hPprop⟩ :=
    lemma_A1_weighted B w G A v M p Q hw_nn hU_pos hM hp_supp hp_sum hQ hgap_pos hsep hlo hhi hτ
  refine ⟨P, hPM, ?_, hPspare, hPprop⟩
  rw [hPbeta]
  have hden_nn : (0 : ℝ) ≤ 1000 * (Fintype.card Buyer : ℝ) := by positivity
  calc
    r_range / (1000 * (Fintype.card Buyer : ℝ) * ((Fintype.card Buyer : ℝ) - 1))
        = (r_range / ((Fintype.card Buyer : ℝ) - 1)) / (1000 * (Fintype.card Buyer : ℝ)) := by
          rw [div_div, mul_comm ((Fintype.card Buyer : ℝ) - 1)]
    _ ≤ (u_high - u_low) / (1000 * (Fintype.card Buyer : ℝ)) :=
      div_le_div_of_nonneg_right hgap_ge hden_nn

/-! ### Refund Translation and Effective-Measure Statistics (p. 22–23, lines 1169–1179) -/

/-- Effective-measure statistic `(w_* * 1_D) / w` testing `v_i(D) / U_i` on an effective bank with
residual density `w ≥ w_* > 0` (Appendix A.2, line 1172). -/
noncomputable def effectiveShareStat (B : Chart) (w : StepFn B) (w_star : ℝ)
    (D_segs : Finset (Fin B.segs.length)) : StepFn B :=
  fun r => if r ∈ D_segs then w_star / w r else 0

lemma effectiveShareStat_bounds (B : Chart) (w : StepFn B) {w_star : ℝ}
    (D_segs : Finset (Fin B.segs.length))
    (hw_star : 0 < w_star) (hw_ge : ∀ r, w_star ≤ w r) :
    ∀ r, 0 ≤ effectiveShareStat B w w_star D_segs r ∧
      effectiveShareStat B w w_star D_segs r ≤ 1 := by
  intro r
  unfold effectiveShareStat
  split_ifs
  · have hwr : 0 < w r := hw_star.trans_le (hw_ge r)
    exact ⟨div_nonneg hw_star.le hwr.le, (div_le_one hwr).mpr (hw_ge r)⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma effectiveShareStat_integral (B : Chart) (w : StepFn B) {w_star : ℝ}
    (D_segs : Finset (Fin B.segs.length))
    (hw_star : 0 < w_star) (hw_ge : ∀ r, w_star ≤ w r) (v : CakeValuation) :
    stepIntegral B (fun r => w r * effectiveShareStat B w w_star D_segs r) v =
      w_star * ∑ r ∈ D_segs, v.val (B.segs.get r).toSet := by
  unfold stepIntegral effectiveShareStat
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ D_segs)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hwr : w r ≠ 0 := (hw_star.trans_le (hw_ge r)).ne'
    simp only [hr, ↓reduceIte]
    rw [mul_div_cancel₀ _ hwr]
  · intro r _ hr_not
    simp [hr_not]

/-- Physical translated rate `a_j + w * f_j + (w - w_*) * T / k` from an effective plan `(f, T)`
over promised refunds `a` with `w = 1 - ∑_j a_j ≥ w_* > 0` (Appendix A.2, lines 1173–1179). -/
noncomputable def translateRefundRate {Title : Type*} [Fintype Title]
    (B : Chart) (a f : Title → StepFn B) (w : StepFn B) (w_star T : ℝ) :
    Title → StepFn B :=
  fun j r => a j r + w r * f j r + (w r - w_star) * T / (Fintype.card Title : ℝ)

/-- Refund translation theorem (Appendix A.2, lines 1170–1179): an effective division plan on
`(B, w)` with `w = 1 - ∑_j a_j` (`0 < w_* ≤ w ≤ 1`), effective score table
`A_eff i j = A_base i j + ∫_B a_j dv_i`, parameter `b`, spare `T`, and tolerance `τ * w_*`
translates via `a_j + w * f_j + (w - w_*) * T / k` into a physical division plan on `(B, 1)` for
`A_base` with parameter `w_* * b`, constant spare `w_* * T`, and tolerance `τ` (preserving `M`,
`part`, and `IsProper`). -/
noncomputable def translateRefundPlan {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    (B : Chart) (hB : B.Valid)
    (a : Title → StepFn B) (w : StepFn B) (w_star : ℝ)
    (G : BipOpenGraph Buyer Title)
    (A_base : Buyer → Title → ℝ) (v : Buyer → CakeValuation) (τ : ℝ)
    (ha_nn : ∀ j r, 0 ≤ a j r)
    (hw_def : ∀ r, w r = 1 - ∑ j : Title, a j r)
    (hw_star_pos : 0 < w_star)
    (hw_ge : ∀ r, w_star ≤ w r)
    (hτ_nn : 0 ≤ τ)
    (P : WeightedDivisionPlan B w G
      (fun i j => A_base i j + stepIntegral B (a j) (v i)) v (τ * w_star)) :
    WeightedDivisionPlan B 1 G A_base v τ := by
  have hk_pos_buyer : 0 < Fintype.card Buyer := Fintype.card_pos
  have hk_title_eq : Fintype.card Title = Fintype.card Buyer := (Fintype.card_congr P.M).symm
  have hk_pos : (0 : ℝ) < (Fintype.card Title : ℝ) := by
    rw [hk_title_eq]
    exact Nat.cast_pos.mpr hk_pos_buyer
  have hw_le1 : ∀ r, w r ≤ 1 := by
    intro r
    rw [hw_def r]
    have hsum_nn : 0 ≤ ∑ j : Title, a j r := Finset.sum_nonneg fun j _ => ha_nn j r
    linarith
  have hT_pos : 0 < P.spare := P.beta_pos.trans_le P.beta_le_spare
  -- Relationship between U_i = ∫_B w dv_i and v_i(B) = ∫_B 1 dv_i
  have hU_bounds : ∀ i : Buyer,
      w_star * stepIntegral B 1 (v i) ≤ stepIntegral B w (v i) ∧
      stepIntegral B w (v i) ≤ stepIntegral B 1 (v i) := by
    intro i
    constructor
    · rw [← stepIntegral_smul]
      exact stepIntegral_mono B (fun r => by simpa using hw_ge r) (v i)
    · exact stepIntegral_mono B (fun r => hw_le1 r) (v i)
  have hU_zero_iff : ∀ i : Buyer,
      stepIntegral B w (v i) = 0 ↔ stepIntegral B 1 (v i) = 0 := by
    intro i
    have hb := hU_bounds i
    have h1_nn : 0 ≤ stepIntegral B 1 (v i) := stepIntegral_nonneg B (fun _ => zero_le_one) (v i)
    constructor
    · intro h0
      have : w_star * stepIntegral B 1 (v i) ≤ 0 := hb.1.trans_eq h0
      nlinarith
    · intro h0
      have hw_nn : 0 ≤ stepIntegral B w (v i) :=
        stepIntegral_nonneg B (fun r => hw_star_pos.le.trans (hw_ge r)) (v i)
      linarith [hb.2]
  -- Comparison cancellation identity for physical translated rates
  let f_phys := translateRefundRate B a P.f w w_star P.spare
  have hcomp_eq : ∀ (i : Buyer) (j₁ j₂ : Title),
      (A_base i j₁ + stepIntegral B (fun r => (1 : StepFn B) r * f_phys j₁ r) (v i)) -
        (A_base i j₂ + stepIntegral B (fun r => (1 : StepFn B) r * f_phys j₂ r) (v i)) =
      ((A_base i j₁ + stepIntegral B (a j₁) (v i)) +
          stepIntegral B (fun r => w r * P.f j₁ r) (v i)) -
        ((A_base i j₂ + stepIntegral B (a j₂) (v i)) +
          stepIntegral B (fun r => w r * P.f j₂ r) (v i)) := by
    intro i j₁ j₂
    have hfn : ∀ j : Title,
        (fun r => (1 : StepFn B) r * f_phys j r) =
          a j + (fun r => w r * P.f j r) +
            (fun r => (w r - w_star) * P.spare / (Fintype.card Title : ℝ)) := by
      intro j
      ext r
      dsimp [f_phys, translateRefundRate]
      ring
    rw [hfn j₁, hfn j₂, stepIntegral_add, stepIntegral_add, stepIntegral_add, stepIntegral_add]
    ring
  refine
    { f := f_phys
      spare := w_star * P.spare
      beta := w_star * P.beta
      M := P.M
      part := P.part
      f_nonneg := by
        intro j r
        dsimp [f_phys, translateRefundRate]
        have h1 : 0 ≤ a j r := ha_nn j r
        have h2 : 0 ≤ w r * P.f j r :=
          mul_nonneg (hw_star_pos.le.trans (hw_ge r)) (P.f_nonneg j r)
        have h3 : 0 ≤ (w r - w_star) * P.spare / (Fintype.card Title : ℝ) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr (hw_ge r)) hT_pos.le) hk_pos.le
        linarith
      const_spare := by
        intro r
        dsimp [f_phys, translateRefundRate]
        simp only [Finset.sum_add_distrib]
        have hsum_a : ∑ j : Title, a j r = 1 - w r := by linarith [hw_def r]
        have hsum_wf : ∑ j : Title, w r * P.f j r = w r * (1 - P.spare) := by
          rw [← Finset.mul_sum]
          have := P.const_spare r
          have hf_sum : ∑ j : Title, P.f j r = 1 - P.spare := by linarith
          rw [hf_sum]
        have hsum_c :
            (∑ _j : Title, (w r - w_star) * P.spare / (Fintype.card Title : ℝ)) =
              (w r - w_star) * P.spare := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ hk_pos.ne']
        rw [hsum_a, hsum_wf, hsum_c]
        ring
      beta_pos := mul_pos hw_star_pos P.beta_pos
      beta_le_spare := mul_le_mul_of_nonneg_left P.beta_le_spare hw_star_pos.le
      is_matching := P.is_matching
      part_none_iff := fun i => (P.part_none_iff i).trans (hU_zero_iff i)
      within_shortfall := by
        intro i l h1_pos hedge hpart
        have hU_pos : 0 < stepIntegral B w (v i) := by
          by_contra hnot
          have hU0 : stepIntegral B w (v i) = 0 :=
            le_antisymm (le_of_not_gt hnot)
              (stepIntegral_nonneg B (fun r => hw_star_pos.le.trans (hw_ge r)) (v i))
          exact h1_pos.ne' ((hU_zero_iff i).mp hU0)
        rw [hcomp_eq i l (P.M i)]
        refine (P.within_shortfall i l hU_pos hedge hpart).trans ?_
        have hle_U := (hU_bounds i).2
        calc
          τ * w_star * P.beta * stepIntegral B w (v i)
              = τ * (w_star * P.beta) * stepIntegral B w (v i) := by ring
          _ ≤ τ * (w_star * P.beta) * stepIntegral B 1 (v i) :=
            mul_le_mul_of_nonneg_left hle_U
              (mul_nonneg hτ_nn (mul_pos hw_star_pos P.beta_pos).le)
      outside_lead := by
        intro i l h1_pos hedge hpart
        have hU_pos : 0 < stepIntegral B w (v i) := by
          by_contra hnot
          have hU0 : stepIntegral B w (v i) = 0 :=
            le_antisymm (le_of_not_gt hnot)
              (stepIntegral_nonneg B (fun r => hw_star_pos.le.trans (hw_ge r)) (v i))
          exact h1_pos.ne' ((hU_zero_iff i).mp hU0)
        rw [hcomp_eq i (P.M i) l]
        refine le_trans ?_ (P.outside_lead i l hU_pos hedge hpart)
        have hge_U := (hU_bounds i).1
        calc
          4 * (w_star * P.beta) * stepIntegral B 1 (v i)
              = (4 * P.beta) * (w_star * stepIntegral B 1 (v i)) := by ring
          _ ≤ (4 * P.beta) * stepIntegral B w (v i) :=
            mul_le_mul_of_nonneg_left hge_U (by linarith [P.beta_pos])
      null_favorite := by
        intro i l h1_zero hedge
        have hU_zero : stepIntegral B w (v i) = 0 := (hU_zero_iff i).mpr h1_zero
        have hB_zero : (v i).val B.toSet = 0 := by rwa [← stepIntegral_one hB (v i)]
        have hseg_zero : ∀ r : Fin B.segs.length, (v i).val (B.segs.get r).toSet = 0 := by
          intro r
          have hsub : (B.segs.get r).toSet ⊆ B.toSet := by
            intro x hx
            rw [Chart.toSet, Set.mem_iUnion₂]
            exact ⟨B.segs.get r, List.get_mem B.segs r, hx⟩
          exact le_antisymm (((v i).val_mono hsub).trans_eq hB_zero) ((v i).val_nonneg _)
        have hint_zero : ∀ g : StepFn B, stepIntegral B g (v i) = 0 := by
          intro g
          unfold stepIntegral
          exact Finset.sum_eq_zero fun r _ => by rw [hseg_zero r, mul_zero]
        have hnull := (P.null_favorite i l hU_zero hedge).1
        simp only [hint_zero] at hnull
        refine ⟨by linarith, ?_⟩
        simp only [hint_zero, add_zero]
        linarith }

/-! ### Lemma F.2: A Measurement on the Unspent Account (`res:F.2`, p. 55, lines 2728–2742) -/

/-- Effective-account statistic constructed in Lemma F.2: `1/2` off `S` and
`(1/2) * (1 + (w_*/w) * (Q - m))` on `S`, where `m = (q_i + q_j)/2` (lines 2737–2741). -/
noncomputable def unspentMeasurementStat (B : Chart) (w Q : StepFn B) (w_star m : ℝ)
    (S_segs : Finset (Fin B.segs.length)) : StepFn B :=
  fun r =>
    if r ∈ S_segs then
      (1 + (w_star / w r) * (Q r - m)) / 2
    else
      1 / 2

/-- **Lemma F.2 (A measurement on the unspent account)** (`res:F.2`, p. 55, lines 2728–2742):
given residual density `0 < w_* ≤ w ≤ 1` on `B`, `U_i = ∫_B w dv_i`, and a recorded statistic
`Q : S → [0, 1]` on `S ⊆ B` whose physical means `q_i, q_j` differ by at least `g > 0`, the
effective statistic `Q_eff = unspentMeasurementStat B w Q w_* ((q_i + q_j)/2) S_segs` takes values
in `[0, 1]` and has effective-mean difference at least
`(w_* * g / 4) * (v_i(S) / U_i + v_j(S) / U_j)`. -/
theorem lemma_F2_unspent_measurement
    (B : Chart) (w Q : StepFn B) {w_star g q_i q_j : ℝ}
    (S_segs : Finset (Fin B.segs.length))
    (v_i v_j : CakeValuation)
    (hw_star_pos : 0 < w_star)
    (hw_bounds : ∀ r, w_star ≤ w r ∧ w r ≤ 1)
    (hQ_bounds : ∀ r ∈ S_segs, 0 ≤ Q r ∧ Q r ≤ 1)
    (hU_i : 0 < stepIntegral B w v_i)
    (hU_j : 0 < stepIntegral B w v_j)
    (hq_i_bounds : 0 ≤ q_i ∧ q_i ≤ 1)
    (hq_j_bounds : 0 ≤ q_j ∧ q_j ≤ 1)
    (hq_i_mean : (∑ r ∈ S_segs, Q r * v_i.val (B.segs.get r).toSet) =
      q_i * (∑ r ∈ S_segs, v_i.val (B.segs.get r).toSet))
    (hq_j_mean : (∑ r ∈ S_segs, Q r * v_j.val (B.segs.get r).toSet) =
      q_j * (∑ r ∈ S_segs, v_j.val (B.segs.get r).toSet))
    (_hg_pos : 0 < g)
    (hdiff : g ≤ |q_i - q_j|) :
    let m := (q_i + q_j) / 2
    let Q_eff := unspentMeasurementStat B w Q w_star m S_segs
    let valS_i := ∑ r ∈ S_segs, v_i.val (B.segs.get r).toSet
    let valS_j := ∑ r ∈ S_segs, v_j.val (B.segs.get r).toSet
    let U_i := stepIntegral B w v_i
    let U_j := stepIntegral B w v_j
    (∀ r, 0 ≤ Q_eff r ∧ Q_eff r ≤ 1) ∧
    (w_star * g / 4) * (valS_i / U_i + valS_j / U_j) ≤
      |stepIntegral B (fun r => w r * Q_eff r) v_i / U_i -
        stepIntegral B (fun r => w r * Q_eff r) v_j / U_j| := by
  dsimp only
  set m := (q_i + q_j) / 2
  set Q_eff := unspentMeasurementStat B w Q w_star m S_segs
  set valS_i := ∑ r ∈ S_segs, v_i.val (B.segs.get r).toSet
  set valS_j := ∑ r ∈ S_segs, v_j.val (B.segs.get r).toSet
  set U_i := stepIntegral B w v_i
  set U_j := stepIntegral B w v_j
  have hm_bounds : 0 ≤ m ∧ m ≤ 1 := by
    dsimp [m]; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · intro r
    dsimp [Q_eff, unspentMeasurementStat]
    split_ifs with hr
    · have hQr := hQ_bounds r hr
      have hwr_pos : 0 < w r := hw_star_pos.trans_le (hw_bounds r).1
      have hratio_nn : 0 ≤ w_star / w r := div_nonneg hw_star_pos.le hwr_pos.le
      have hratio_le1 : w_star / w r ≤ 1 := (div_le_one hwr_pos).mpr (hw_bounds r).1
      have hQm_abs : |Q r - m| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hQr.1, hm_bounds.2], by linarith [hQr.2, hm_bounds.1]⟩
      have hprod_abs : |(w_star / w r) * (Q r - m)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hratio_nn]
        calc
          (w_star / w r) * |Q r - m| ≤ 1 * 1 :=
            mul_le_mul hratio_le1 hQm_abs (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rcases abs_le.mp hprod_abs with ⟨hlo, hhi⟩
      constructor <;> linarith
    · constructor <;> norm_num
  · -- Compute effective integral in any valuation v satisfying the mean equation
    have eff_int : ∀ (v : CakeValuation) (q_v : ℝ),
        (∑ r ∈ S_segs, Q r * v.val (B.segs.get r).toSet) =
          q_v * (∑ r ∈ S_segs, v.val (B.segs.get r).toSet) →
        stepIntegral B (fun r => w r * Q_eff r) v =
          (1 / 2) * stepIntegral B w v +
          (w_star / 2) * (q_v - m) * (∑ r ∈ S_segs, v.val (B.segs.get r).toSet) := by
      intro v q_v hq_v
      have hpoint : (fun r => w r * Q_eff r) =
          (fun r => (1 / 2) * w r) +
          (fun r => if r ∈ S_segs then (w_star / 2) * (Q r - m) else 0) := by
        ext r
        dsimp [Q_eff, unspentMeasurementStat]
        split_ifs with hr
        · have hwr_ne : w r ≠ 0 := (hw_star_pos.trans_le (hw_bounds r).1).ne'
          calc
            w r * ((1 + (w_star / w r) * (Q r - m)) / 2)
                = (1 / 2) * w r + (w r * (w_star / w r)) * (Q r - m) / 2 := by ring
            _ = (1 / 2) * w r + (w_star / 2) * (Q r - m) := by
                rw [mul_div_cancel₀ _ hwr_ne]; ring
        · ring
      rw [hpoint, stepIntegral_add, stepIntegral_smul]
      congr 1
      unfold stepIntegral
      rw [← Finset.sum_subset (Finset.subset_univ S_segs)]
      · trans ∑ r ∈ S_segs, ((w_star / 2) * (Q r * v.val (B.segs.get r).toSet) -
            (w_star / 2) * m * v.val (B.segs.get r).toSet)
        · refine Finset.sum_congr rfl fun r hr => ?_
          simp only [hr, ↓reduceIte]; ring
        · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq_v]
          ring
      · intro r _ hr_not
        simp [hr_not]
    have hUi_ne : stepIntegral B w v_i ≠ 0 := hU_i.ne'
    have hUj_ne : stepIntegral B w v_j ≠ 0 := hU_j.ne'
    have hmean_i : stepIntegral B (fun r => w r * Q_eff r) v_i / U_i =
        1 / 2 + w_star * valS_i * (q_i - m) / (2 * U_i) := by
      rw [eff_int v_i q_i hq_i_mean]
      dsimp [U_i, valS_i]
      field_simp [hUi_ne]
    have hmean_j : stepIntegral B (fun r => w r * Q_eff r) v_j / U_j =
        1 / 2 + w_star * valS_j * (q_j - m) / (2 * U_j) := by
      rw [eff_int v_j q_j hq_j_mean]
      dsimp [U_j, valS_j]
      field_simp [hUj_ne]
    rw [hmean_i, hmean_j]
    have hsub_eq :
        (1 / 2 + w_star * valS_i * (q_i - m) / (2 * U_i)) -
          (1 / 2 + w_star * valS_j * (q_j - m) / (2 * U_j)) =
        ((w_star / 4) * (valS_i / U_i + valS_j / U_j)) * (q_i - q_j) := by
      dsimp [m]
      field_simp [hU_i.ne', hU_j.ne']
      ring
    rw [hsub_eq, abs_mul]
    have hvalS_i_nn : 0 ≤ valS_i := Finset.sum_nonneg fun r _ => v_i.val_nonneg _
    have hvalS_j_nn : 0 ≤ valS_j := Finset.sum_nonneg fun r _ => v_j.val_nonneg _
    have hfac_nn : 0 ≤ (w_star / 4) * (valS_i / U_i + valS_j / U_j) :=
      mul_nonneg (by positivity)
        (add_nonneg (div_nonneg hvalS_i_nn hU_i.le) (div_nonneg hvalS_j_nn hU_j.le))
    rw [abs_of_nonneg hfac_nn]
    calc
      (w_star * g / 4) * (valS_i / U_i + valS_j / U_j)
          = ((w_star / 4) * (valS_i / U_i + valS_j / U_j)) * g := by ring
      _ ≤ ((w_star / 4) * (valS_i / U_i + valS_j / U_j)) * |q_i - q_j| :=
        mul_le_mul_of_nonneg_left hdiff hfac_nn

/-- Special case of **Lemma F.2** when `S = B` (`S_segs = Finset.univ`): the effective statistic
has range at least `w_* * g / 2` (p. 55, line 2733 & 2742). -/
theorem lemma_F2_full_bank
    (B : Chart) (hB : B.Valid) (w Q : StepFn B) {w_star g : ℝ}
    (v_i v_j : CakeValuation)
    (hw_star_pos : 0 < w_star)
    (hw_bounds : ∀ r, w_star ≤ w r ∧ w r ≤ 1)
    (hQ_bounds : ∀ r, 0 ≤ Q r ∧ Q r ≤ 1)
    (hB_i : 0 < v_i.val B.toSet)
    (hB_j : 0 < v_j.val B.toSet)
    (hg_pos : 0 < g)
    (hdiff : g ≤ |stepIntegral B Q v_i / v_i.val B.toSet -
                  stepIntegral B Q v_j / v_j.val B.toSet|) :
    let q_i := stepIntegral B Q v_i / v_i.val B.toSet
    let q_j := stepIntegral B Q v_j / v_j.val B.toSet
    let Q_eff := unspentMeasurementStat B w Q w_star ((q_i + q_j) / 2) Finset.univ
    (∀ r, 0 ≤ Q_eff r ∧ Q_eff r ≤ 1) ∧
    w_star * g / 2 ≤
      |stepIntegral B (fun r => w r * Q_eff r) v_i / stepIntegral B w v_i -
        stepIntegral B (fun r => w r * Q_eff r) v_j / stepIntegral B w v_j| := by
  dsimp only
  have hsum_B : ∀ v : CakeValuation,
      (∑ r : Fin B.segs.length, v.val (B.segs.get r).toSet) = v.val B.toSet := by
    intro v
    rw [hB.val_toSet v, list_sum_map_eq_fin_sum]
  have hU_pos : ∀ (v : CakeValuation), 0 < v.val B.toSet → 0 < stepIntegral B w v := by
    intro v hv
    have hge : w_star * stepIntegral B 1 v ≤ stepIntegral B w v := by
      rw [← stepIntegral_smul]
      exact stepIntegral_mono B (fun r => by simpa using (hw_bounds r).1) v
    rw [stepIntegral_one hB v] at hge
    exact (mul_pos hw_star_pos hv).trans_le hge
  have hU_le : ∀ v : CakeValuation, stepIntegral B w v ≤ v.val B.toSet := by
    intro v
    rw [← stepIntegral_one hB v]
    exact stepIntegral_mono B (fun r => (hw_bounds r).2) v
  have hq_bds : ∀ (v : CakeValuation), 0 < v.val B.toSet →
      0 ≤ stepIntegral B Q v / v.val B.toSet ∧ stepIntegral B Q v / v.val B.toSet ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (stepIntegral_nonneg B (fun r => (hQ_bounds r).1) v) hv.le,
      (div_le_one hv).mpr ?_⟩
    rw [← stepIntegral_one hB v]
    exact stepIntegral_mono B (fun r => (hQ_bounds r).2) v
  have hU_i := hU_pos v_i hB_i
  have hU_j := hU_pos v_j hB_j
  obtain ⟨hbds, hrange⟩ := lemma_F2_unspent_measurement B w Q Finset.univ v_i v_j
    hw_star_pos hw_bounds (fun r _ => hQ_bounds r) hU_i hU_j
    (hq_bds v_i hB_i) (hq_bds v_j hB_j)
    (by
      change stepIntegral B Q v_i = _
      rw [hsum_B v_i, div_mul_cancel₀ _ hB_i.ne'])
    (by
      change stepIntegral B Q v_j = _
      rw [hsum_B v_j, div_mul_cancel₀ _ hB_j.ne'])
    hg_pos hdiff
  refine ⟨hbds, ?_⟩
  refine le_trans ?_ hrange
  rw [hsum_B v_i, hsum_B v_j]
  have hr_i : 1 ≤ v_i.val B.toSet / stepIntegral B w v_i :=
    (one_le_div hU_i).mpr (hU_le v_i)
  have hr_j : 1 ≤ v_j.val B.toSet / stepIntegral B w v_j :=
    (one_le_div hU_j).mpr (hU_le v_j)
  have hfac_nn : 0 ≤ w_star * g / 4 := by positivity
  calc
    w_star * g / 2 = (w_star * g / 4) * 2 := by ring
    _ ≤ (w_star * g / 4) *
          (v_i.val B.toSet / stepIntegral B w v_i + v_j.val B.toSet / stepIntegral B w v_j) :=
      mul_le_mul_of_nonneg_left (by linarith) hfac_nn

/-! ## Section 4: Longest-Path Support Helper, Bank-Null Separation, Lemma A.2, and Lemma A.3 -/

/-! ### Self-Contained Supporting-Subsidy Bound from Input Shortfalls (Appendix A.1) -/

section SupportingSubsidyHelper

variable {B' T' : Type*} [Fintype B'] [DecidableEq B'] [Fintype T'] [DecidableEq T']

/-- Residual arc weight `a(M⁻¹(l₁), l₂) - a(M⁻¹(l₁), l₁)` in the contraction digraph of `M`. -/
private def resArcWeight (a : B' → T' → ℝ) (M : B' ≃ T') (l₁ l₂ : T') : ℝ :=
  a (M.symm l₁) l₂ - a (M.symm l₁) l₁

/-- Bellman–Ford `m`-step longest walk weight starting at title `l` in the contraction digraph of
`M` on `G'`. -/
private noncomputable def bfWalkDP (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M) : ℕ → T' → ℝ
  | 0, _ => 0
  | m + 1, l =>
      have hmem : l ∈ G'.neighbors (M.symm l) := by
        rw [G'.mem_neighbors]
        simpa using hM (M.symm l)
      (G'.neighbors (M.symm l)).sup' ⟨l, hmem⟩ (fun l' =>
        resArcWeight a M l l' + bfWalkDP G' a M hM m l')

omit [Fintype B'] in
private lemma bfWalkDP_step_le (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M) (m : ℕ) {i : B'} {l' : T'}
    (he : (i, l') ∈ G'.edges) :
    resArcWeight a M (M i) l' + bfWalkDP G' a M hM m l' ≤
      bfWalkDP G' a M hM (m + 1) (M i) := by
  dsimp [bfWalkDP]
  have hmem : l' ∈ G'.neighbors (M.symm (M i)) := by
    rw [G'.mem_neighbors, Equiv.symm_apply_apply]
    exact he
  exact Finset.le_sup' (fun l₂ => resArcWeight a M (M i) l₂ + bfWalkDP G' a M hM m l₂) hmem

omit [Fintype B'] in
private lemma bfWalkDP_mono (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ l : T', bfWalkDP G' a M hM m₁ l ≤ bfWalkDP G' a M hM m₂ l := by
  have hstep : ∀ m : ℕ, ∀ l : T', bfWalkDP G' a M hM m l ≤ bfWalkDP G' a M hM (m + 1) l := by
    intro m
    induction m with
    | zero =>
        intro l
        have he : (M.symm l, l) ∈ G'.edges := by simpa using hM (M.symm l)
        have h := bfWalkDP_step_le G' a M hM 0 he
        rw [Equiv.apply_symm_apply] at h
        have h0 : resArcWeight a M l l = 0 := sub_self _
        rw [h0, zero_add] at h
        exact h
    | succ m ih =>
        intro l
        dsimp [bfWalkDP]
        refine Finset.sup'_le _ _ fun l' hl' => ?_
        have h1 : resArcWeight a M l l' + bfWalkDP G' a M hM m l' ≤
            resArcWeight a M l l' + bfWalkDP G' a M hM (m + 1) l' :=
          add_le_add le_rfl (ih l')
        exact h1.trans (Finset.le_sup'
          (fun l₂ => resArcWeight a M l l₂ + bfWalkDP G' a M hM (m + 1) l₂) hl')
  intro m₁ m₂ hle l
  induction hle with
  | refl => exact le_rfl
  | @step m₂ _ ih => exact ih.trans (hstep m₂ l)

omit [Fintype T'] in
/-- No directed simple cycle in the contraction digraph of a maximum-score matching `M` has
positive weight (Appendix A.1, lines 1115–1116). -/
private lemma simple_cycle_weight_nonpos (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M)
    (hmax : ∀ M' : B' ≃ T', G'.IsPerfectMatching M' →
      BipOpenGraph.matchingScore a M' ≤ BipOpenGraph.matchingScore a M)
    {m : ℕ} (f : Fin (m + 1) → T') (hinj : Function.Injective f)
    (harcs : ∀ s : Fin (m + 1), (M.symm (f s), f (s + 1)) ∈ G'.edges) :
    (∑ s : Fin (m + 1), resArcWeight a M (f s) (f (s + 1))) ≤ 0 := by
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  let shiftEquiv : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun s => s + 1
      invFun := fun s => s - 1
      left_inv := fun s => add_sub_cancel_right s 1
      right_inv := fun s => sub_add_cancel s 1 }
  let π_fun : T' → T' := fun l =>
    if h : ∃ s : Fin (m + 1), f s = l then
      f (shiftEquiv (Classical.choose h))
    else
      l
  let π_inv : T' → T' := fun l =>
    if h : ∃ s : Fin (m + 1), f s = l then
      f (shiftEquiv.symm (Classical.choose h))
    else
      l
  have hπ_f : ∀ s : Fin (m + 1), π_fun (f s) = f (s + 1) := by
    intro s
    have hex : ∃ s' : Fin (m + 1), f s' = f s := ⟨s, rfl⟩
    have hchoose : Classical.choose hex = s := hinj (Classical.choose_spec hex)
    simp only [π_fun, hex, ↓reduceDIte, hchoose]
    rfl
  have hπ_inv_f : ∀ s : Fin (m + 1), π_inv (f s) = f (s - 1) := by
    intro s
    have hex : ∃ s' : Fin (m + 1), f s' = f s := ⟨s, rfl⟩
    have hchoose : Classical.choose hex = s := hinj (Classical.choose_spec hex)
    simp only [π_inv, hex, ↓reduceDIte, hchoose]
    rfl
  let π : T' ≃ T' :=
    { toFun := π_fun
      invFun := π_inv
      left_inv := fun l => by
        by_cases hex : ∃ s : Fin (m + 1), f s = l
        · rcases hex with ⟨s, rfl⟩
          rw [hπ_f, hπ_inv_f, add_sub_cancel_right]
        · have h1 : π_fun l = l := by simp [π_fun, hex]
          rw [h1]
          simp [π_inv, hex]
      right_inv := fun l => by
        by_cases hex : ∃ s : Fin (m + 1), f s = l
        · rcases hex with ⟨s, rfl⟩
          rw [hπ_inv_f, hπ_f, sub_add_cancel]
        · have h1 : π_inv l = l := by simp [π_inv, hex]
          rw [h1]
          simp [π_fun, hex] }
  let M' : B' ≃ T' := M.trans π
  have hM'_valid : G'.IsPerfectMatching M' := by
    intro i
    dsimp [M', π]
    by_cases hex : ∃ s : Fin (m + 1), f s = M i
    · rcases hex with ⟨s, hs⟩
      change (i, π_fun (M i)) ∈ G'.edges
      rw [← hs, hπ_f s]
      have hi_eq : i = M.symm (f s) := by rw [hs, Equiv.symm_apply_apply]
      rw [hi_eq]
      exact harcs s
    · change (i, π_fun (M i)) ∈ G'.edges
      have h1 : π_fun (M i) = M i := by simp [π_fun, hex]
      rw [h1]
      exact hM i
  have hscore_le : BipOpenGraph.matchingScore a M' - BipOpenGraph.matchingScore a M ≤ 0 :=
    sub_nonpos.mpr (hmax M' hM'_valid)
  -- Compute matchingScore a M' - matchingScore a M as the cycle sum!
  let cycleBuyers : Finset B' := Finset.univ.image (fun s : Fin (m + 1) => M.symm (f s))
  have hdiff_eq :
      BipOpenGraph.matchingScore a M' - BipOpenGraph.matchingScore a M =
        ∑ s : Fin (m + 1), resArcWeight a M (f s) (f (s + 1)) := by
    unfold BipOpenGraph.matchingScore
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ cycleBuyers)]
    · have hinj_emb : Function.Injective (fun s : Fin (m + 1) => M.symm (f s)) :=
        M.symm.injective.comp hinj
      dsimp [cycleBuyers]
      rw [Finset.sum_image (fun s₁ _ s₂ _ h => hinj_emb h)]
      refine Finset.sum_congr rfl fun s _ => ?_
      change a (M.symm (f s)) (π_fun (M (M.symm (f s)))) -
        a (M.symm (f s)) (M (M.symm (f s))) = resArcWeight a M (f s) (f (s + 1))
      rw [Equiv.apply_symm_apply, hπ_f s]
      rfl
    · intro i _ hi_not
      have hnot_f : ¬ ∃ s : Fin (m + 1), f s = M i := by
        rintro ⟨s, hs⟩
        apply hi_not
        refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
        rw [hs, Equiv.symm_apply_apply]
      change a i (π_fun (M i)) - a i (M i) = 0
      have h1 : π_fun (M i) = M i := by simp [π_fun, hnot_f]
      rw [h1, sub_self]
  linarith

omit [Fintype T'] in
/-- Any valid walk in the contraction digraph of a maximum-score matching `M` can be reduced
(by deleting nonpositive cycles) to a vertex-simple walk with the same start and at least the
same total weight. -/
private lemma exists_simple_walk_ge (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M)
    (hmax : ∀ M' : B' ≃ T', G'.IsPerfectMatching M' →
      BipOpenGraph.matchingScore a M' ≤ BipOpenGraph.matchingScore a M) :
    ∀ (m : ℕ) (u : ℕ → T'),
      (∀ r < m, (M.symm (u r), u (r + 1)) ∈ G'.edges) →
      ∃ (m' : ℕ) (v : ℕ → T'),
        m' ≤ m ∧
        v 0 = u 0 ∧
        (∀ r < m', (M.symm (v r), v (r + 1)) ∈ G'.edges) ∧
        (∀ r₁ r₂, r₁ < r₂ → r₂ ≤ m' → v r₁ ≠ v r₂) ∧
        (∑ r ∈ Finset.range m, resArcWeight a M (u r) (u (r + 1))) ≤
          (∑ r ∈ Finset.range m', resArcWeight a M (v r) (v (r + 1))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro u harcs
      by_cases hrep : ∃ d : ℕ, 0 < d ∧ ∃ a₀ : ℕ, a₀ + d ≤ m ∧ u a₀ = u (a₀ + d)
      · -- Choose the minimum positive cycle length d = Nat.find hrep
        let d := Nat.find hrep
        have hspec := Nat.find_spec hrep
        change 0 < d ∧ ∃ a₀ : ℕ, a₀ + d ≤ m ∧ u a₀ = u (a₀ + d) at hspec
        rcases hspec with ⟨hd_pos, a₀, ha₀_le, hu_eq⟩
        have hd_min : ∀ d' < d, 0 < d' → ∀ a', a' + d' ≤ m → u a' ≠ u (a' + d') := by
          intro d' hd' hd'_pos a' ha' hEq
          exact Nat.find_min hrep hd' ⟨hd'_pos, a', ha', hEq⟩
        obtain ⟨d_pred, hd_eq⟩ : ∃ d_pred, d = d_pred + 1 := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
        let f : Fin (d_pred + 1) → T' := fun s => u (a₀ + s.val)
        have hfinj : Function.Injective f := by
          intro s₁ s₂ hfeq
          by_contra hne
          rcases lt_trichotomy s₁.val s₂.val with hlt | heq_v | hgt
          · have hd' : s₂.val - s₁.val < d := by omega
            have hd'_pos : 0 < s₂.val - s₁.val := by omega
            have ha' : (a₀ + s₁.val) + (s₂.val - s₁.val) ≤ m := by omega
            have heq_idx : (a₀ + s₁.val) + (s₂.val - s₁.val) = a₀ + s₂.val := by omega
            exact hd_min _ hd' hd'_pos (a₀ + s₁.val) ha' (heq_idx.symm ▸ hfeq)
          · exact hne (Fin.ext heq_v)
          · have hd' : s₁.val - s₂.val < d := by omega
            have hd'_pos : 0 < s₁.val - s₂.val := by omega
            have ha' : (a₀ + s₂.val) + (s₁.val - s₂.val) ≤ m := by omega
            have heq_idx : (a₀ + s₂.val) + (s₁.val - s₂.val) = a₀ + s₁.val := by omega
            exact hd_min _ hd' hd'_pos (a₀ + s₂.val) ha' (heq_idx.symm ▸ hfeq.symm)
        have hf_step : ∀ s : Fin (d_pred + 1), f (s + 1) = u (a₀ + s.val + 1) := by
          intro s
          dsimp [f]
          have h1_val : (1 : Fin (d_pred + 1)).val = 1 % (d_pred + 1) := rfl
          by_cases hlast : s.val + 1 < d_pred + 1
          · have hd1 : 1 < d_pred + 1 := by omega
            have hval : (s + 1).val = s.val + 1 := by
              rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hlast]
            rw [hval, Nat.add_assoc]
          · have hs_eq : s.val + 1 = d_pred + 1 := by omega
            have hval : (s + 1).val = 0 := by
              rcases Nat.eq_zero_or_pos d_pred with rfl | hpos
              · omega
              · have hd1 : 1 < d_pred + 1 := by omega
                rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hd1, hs_eq, Nat.mod_self]
            rw [hval, Nat.add_zero, hu_eq, hd_eq]
            congr 1
            omega
        have hf_arcs : ∀ s : Fin (d_pred + 1), (M.symm (f s), f (s + 1)) ∈ G'.edges := by
          intro s
          rw [hf_step s]
          exact harcs (a₀ + s.val) (by omega)
        have hcyc_le0 : (∑ s : Fin (d_pred + 1), resArcWeight a M (f s) (f (s + 1))) ≤ 0 :=
          simple_cycle_weight_nonpos G' a M hM hmax f hfinj hf_arcs
        have hcyc_range :
            (∑ j ∈ Finset.range d, resArcWeight a M (u (a₀ + j)) (u (a₀ + j + 1))) ≤ 0 := by
          have hbij :
              (∑ j ∈ Finset.range (d_pred + 1), resArcWeight a M (u (a₀ + j)) (u (a₀ + j + 1))) =
                ∑ s : Fin (d_pred + 1), resArcWeight a M (f s) (f (s + 1)) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hf_step s]
          rw [hd_eq, hbij]
          exact hcyc_le0
        -- Splice out [a₀ + 1 .. a₀ + d] to obtain u' of length m - d < m
        let u' : ℕ → T' := fun r => if r ≤ a₀ then u r else u (r + d)
        have hm'_lt : m - d < m := by omega
        have hu'_0 : u' 0 = u 0 := by simp [u']
        have hu'_arcs : ∀ r < m - d, (M.symm (u' r), u' (r + 1)) ∈ G'.edges := by
          intro r hr
          dsimp [u']
          by_cases hr_lt : r < a₀
          · have h1 : r ≤ a₀ := hr_lt.le
            have h2 : r + 1 ≤ a₀ := hr_lt
            simp only [h1, h2, ↓reduceIte]
            exact harcs r (by omega)
          · by_cases hr_eq : r = a₀
            · subst hr_eq
              have h1 : ¬ (r + 1 ≤ r) := by omega
              simp only [le_rfl, h1, ↓reduceIte]
              have hidx : r + 1 + d = (r + d) + 1 := by omega
              rw [hu_eq, hidx]
              exact harcs (r + d) (by omega)
            · have h1' : ¬ (r ≤ a₀) := by omega
              have h2' : ¬ (r + 1 ≤ a₀) := by omega
              simp only [h1', h2', ↓reduceIte]
              have hidx : r + 1 + d = (r + d) + 1 := by omega
              rw [hidx]
              exact harcs (r + d) (by omega)
        -- Split range m into [0..a₀), [a₀..a₀+d), [a₀+d..m)
        have hsum_split :
            (∑ r ∈ Finset.range m, resArcWeight a M (u r) (u (r + 1))) =
              (∑ r ∈ Finset.range (m - d), resArcWeight a M (u' r) (u' (r + 1))) +
              (∑ j ∈ Finset.range d, resArcWeight a M (u (a₀ + j)) (u (a₀ + j + 1))) := by
          have hm_decomp : m = (a₀ + d) + (m - d - a₀) := by omega
          have hm'_decomp : m - d = a₀ + (m - d - a₀) := by omega
          conv_lhs =>
            rw [hm_decomp, Finset.sum_range_add, Finset.sum_range_add]
          conv_rhs =>
            rw [hm'_decomp, Finset.sum_range_add]
          have hpref :
              (∑ r ∈ Finset.range a₀, resArcWeight a M (u r) (u (r + 1))) =
                ∑ r ∈ Finset.range a₀, resArcWeight a M (u' r) (u' (r + 1)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_lt : r < a₀ := Finset.mem_range.mp hr
            dsimp [u']
            by_cases h1 : r + 1 ≤ a₀
            · simp [hr_lt.le, h1]
            · -- Cannot happen since r < a₀ implies r + 1 ≤ a₀!
              omega
          have hsuf :
              (∑ k ∈ Finset.range (m - d - a₀),
                  resArcWeight a M (u (a₀ + d + k)) (u (a₀ + d + k + 1))) =
                ∑ k ∈ Finset.range (m - d - a₀),
                  resArcWeight a M (u' (a₀ + k)) (u' (a₀ + k + 1)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [u']
            by_cases hk0 : k = 0
            · subst hk0
              have hnot : ¬ (a₀ + 0 + 1 ≤ a₀) := by omega
              simp only [Nat.add_zero, le_rfl, hnot, ↓reduceIte]
              have hidx : a₀ + 1 + d = a₀ + d + 1 := by omega
              rw [hu_eq, hidx]
            · have hnot1 : ¬ (a₀ + k ≤ a₀) := by omega
              have hnot2 : ¬ (a₀ + k + 1 ≤ a₀) := by omega
              simp only [hnot1, hnot2, ↓reduceIte]
              have hidx1 : a₀ + k + d = a₀ + d + k := by omega
              have hidx2 : a₀ + k + 1 + d = a₀ + d + k + 1 := by omega
              rw [hidx1, hidx2]
          rw [hpref, hsuf]
          ring
        obtain ⟨m'', v, hm''_le, hv0, hv_arcs, hv_simple, hv_ge⟩ :=
          ih (m - d) hm'_lt u' hu'_arcs
        refine ⟨m'', v, hm''_le.trans (Nat.sub_le m d), hv0.trans hu'_0, hv_arcs, hv_simple, ?_⟩
        linarith
      · -- Already vertex-simple!
        push Not at hrep
        refine ⟨m, u, le_rfl, rfl, harcs, ?_, le_rfl⟩
        intro r₁ r₂ hlt hle hEq
        have hd_pos : 0 < r₂ - r₁ := by omega
        have ha_le : r₁ + (r₂ - r₁) ≤ m := by omega
        have hidx : r₁ + (r₂ - r₁) = r₂ := by omega
        exact hrep (r₂ - r₁) hd_pos r₁ ha_le (hidx.symm ▸ hEq)

omit [Fintype B'] in
/-- Greedy realization of `bfWalkDP G' a M hM m l₀` as an `m`-step walk starting at `l₀`, and
lower bound of `bfWalkDP` by any `m`-step walk starting at `l₀`. -/
private lemma bfWalkDP_exists_walk (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M) :
    ∀ (m : ℕ) (l₀ : T'),
      ∃ u : ℕ → T',
        u 0 = l₀ ∧
        (∀ r < m, (M.symm (u r), u (r + 1)) ∈ G'.edges) ∧
        bfWalkDP G' a M hM m l₀ =
          ∑ r ∈ Finset.range m, resArcWeight a M (u r) (u (r + 1)) := by
  intro m
  induction m with
  | zero =>
      intro l₀
      exact ⟨fun _ => l₀, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), by simp [bfWalkDP]⟩
  | succ m ih =>
      intro l₀
      have hmem : l₀ ∈ G'.neighbors (M.symm l₀) := by
        rw [G'.mem_neighbors]; simpa using hM (M.symm l₀)
      obtain ⟨l₁, hl₁_mem, hl₁_eq⟩ := Finset.exists_mem_eq_sup' ⟨l₀, hmem⟩
        (fun l' => resArcWeight a M l₀ l' + bfWalkDP G' a M hM m l')
      obtain ⟨u', hu'0, hu'_arcs, hu'_sum⟩ := ih l₁
      let u : ℕ → T' := fun r => match r with | 0 => l₀ | r' + 1 => u' r'
      refine ⟨u, rfl, ?_, ?_⟩
      · intro r hr
        cases r with
        | zero =>
            dsimp [u]
            rw [hu'0]
            exact G'.mem_neighbors.mp hl₁_mem
        | succ r' =>
            dsimp [u]
            exact hu'_arcs r' (Nat.lt_of_succ_lt_succ hr)
      · change (G'.neighbors (M.symm l₀)).sup' ⟨l₀, hmem⟩ _ = _
        rw [hl₁_eq, hu'_sum, Finset.sum_range_succ']
        dsimp [u]
        rw [hu'0, add_comm]

omit [Fintype B'] in
private lemma walk_weight_le_bfWalkDP (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M : B' ≃ T') (hM : G'.IsPerfectMatching M) :
    ∀ (m : ℕ) (u : ℕ → T'),
      (∀ r < m, (M.symm (u r), u (r + 1)) ∈ G'.edges) →
      (∑ r ∈ Finset.range m, resArcWeight a M (u r) (u (r + 1))) ≤
        bfWalkDP G' a M hM m (u 0) := by
  intro m
  induction m with
  | zero =>
      intro u _
      simp [bfWalkDP]
  | succ m ih =>
      intro u harcs
      rw [Finset.sum_range_succ']
      have htail := ih (fun r => u (r + 1)) (fun r hr => harcs (r + 1) (Nat.succ_lt_succ hr))
      have he0 : (M.symm (u 0), u 1) ∈ G'.edges := harcs 0 (Nat.zero_lt_succ m)
      have hstep := bfWalkDP_step_le G' a M hM m he0
      rw [Equiv.apply_symm_apply] at hstep
      linarith

/-- Self-contained Section A.1 theorem (lines 1111–1126): if `G'` has an input matching `M₀` with
row shortfalls at most `t ≥ 0`, then any maximum-score matching `M` of `G'` has supporting subsidies
`p` with `0 ≤ p l ≤ k' * t` and `∑_l p l ≤ (k')^2 * t` (where `k' = Fintype.card B'`). -/
theorem exists_supporting_subsidy_of_shortfall
    (G' : BipOpenGraph B' T') (a : B' → T' → ℝ)
    (M₀ : B' ≃ T') (hM₀ : G'.IsPerfectMatching M₀)
    {t : ℝ} (_ht_nn : 0 ≤ t)
    (hshort₀ : ∀ i : B', G'.rowShortfall a M₀ i ≤ t) :
    ∃ (M : B' ≃ T') (p : T' → ℝ),
      G'.IsPerfectMatching M ∧
      G'.IsSupportingSubsidy a M p ∧
      (∀ l : T', p l ≤ (Fintype.card B' : ℝ) * t) ∧
      (∑ l : T', p l) ≤ (Fintype.card B' : ℝ) ^ (2 : ℕ) * t := by
  have hM₀_mem : M₀ ∈ G'.perfectMatchings := G'.mem_perfectMatchings.mpr hM₀
  obtain ⟨M, hM_mem, hM_eq⟩ := G'.exists_max_matching ⟨M₀, hM₀_mem⟩ a
  have hM : G'.IsPerfectMatching M := G'.mem_perfectMatchings.mp hM_mem
  have hmax : ∀ M' : B' ≃ T', G'.IsPerfectMatching M' →
      BipOpenGraph.matchingScore a M' ≤ BipOpenGraph.matchingScore a M := by
    intro M' hM'
    rw [hM_eq]
    exact G'.matchingScore_le_maxMatchingScore ⟨M₀, hM₀_mem⟩ a (G'.mem_perfectMatchings.mpr hM')
  set k' := Fintype.card T'
  have hk'_eq : k' = Fintype.card B' := (Fintype.card_congr M).symm
  let p : T' → ℝ := bfWalkDP G' a M hM k'
  -- Bound the sum of row shortfalls of M by the sum of row shortfalls of M₀ ≤ k' * t
  have hsum_short_M : (∑ i : B', G'.rowShortfall a M i) ≤ (Fintype.card B' : ℝ) * t := by
    have hex_best : ∀ i : B', ∃ l ∈ G'.neighbors i,
        G'.rowShortfall a M i = a i l - a i (M i) := by
      intro i
      have hne : (G'.neighbors i).Nonempty := ⟨M i, G'.mem_neighbors.mpr (hM i)⟩
      obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_sup' hne (fun l => a i l - a i (M i))
      refine ⟨l, hl, ?_⟩
      simp [BipOpenGraph.rowShortfall, hne, heq]
    choose l_best hl_best_mem hl_best_eq using hex_best
    have h1 : (∑ i : B', G'.rowShortfall a M i) =
        (∑ i : B', a i (l_best i)) - BipOpenGraph.matchingScore a M := by
      unfold BipOpenGraph.matchingScore
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hl_best_eq i
    have h2 : BipOpenGraph.matchingScore a M₀ ≤ BipOpenGraph.matchingScore a M := hmax M₀ hM₀
    have h3 : (∑ i : B', a i (l_best i)) - BipOpenGraph.matchingScore a M₀ ≤
        ∑ i : B', G'.rowShortfall a M₀ i := by
      unfold BipOpenGraph.matchingScore
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      exact G'.sub_le_rowShortfall a M₀ (G'.mem_neighbors.mp (hl_best_mem i))
    have h4 : (∑ i : B', G'.rowShortfall a M₀ i) ≤ (Fintype.card B' : ℝ) * t := by
      calc
        (∑ i : B', G'.rowShortfall a M₀ i) ≤ ∑ _i : B', t :=
          Finset.sum_le_sum fun i _ => hshort₀ i
        _ = (Fintype.card B' : ℝ) * t := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  -- Key property of any simple walk: length ≤ k' and weight ≤ ∑_i rowShortfall a M i
  have hsimple_props : ∀ (m' : ℕ) (v : ℕ → T'),
      (∀ r < m', (M.symm (v r), v (r + 1)) ∈ G'.edges) →
      (∀ r₁ r₂, r₁ < r₂ → r₂ ≤ m' → v r₁ ≠ v r₂) →
      m' ≤ k' ∧
      (∑ r ∈ Finset.range m', resArcWeight a M (v r) (v (r + 1))) ≤
        (Fintype.card B' : ℝ) * t := by
    intro m' v hv_arcs hv_simple
    have hm'_le : m' ≤ k' := by
      by_cases hm'0 : m' = 0
      · omega
      · -- v maps Fin (m' + 1) injectively into T', so m' + 1 ≤ k'
        let g_inj : Fin (m' + 1) → T' := fun s => v s.val
        have hginj : Function.Injective g_inj := by
          intro s₁ s₂ hgeq
          by_contra hne
          rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
          · exact hv_simple s₁.val s₂.val hlt (Nat.le_of_lt_succ s₂.isLt) hgeq
          · exact hne (Fin.ext heq)
          · exact hv_simple s₂.val s₁.val hgt (Nat.le_of_lt_succ s₁.isLt) hgeq.symm
        have hcard := Fintype.card_le_of_injective g_inj hginj
        simp only [Fintype.card_fin] at hcard
        omega
    refine ⟨hm'_le, ?_⟩
    -- Distinct steps r < m' visit distinct buyers M.symm (v r)
    let stepBuyer : ℕ → B' := fun r => M.symm (v r)
    have hstep_inj : ∀ r₁ ∈ Finset.range m', ∀ r₂ ∈ Finset.range m',
        stepBuyer r₁ = stepBuyer r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have hveq : v r₁ = v r₂ := M.symm.injective hEq
      have hr₁_lt : r₁ < m' := Finset.mem_range.mp hr₁
      have hr₂_lt : r₂ < m' := Finset.mem_range.mp hr₂
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · exact False.elim (hv_simple r₁ r₂ hlt hr₂_lt.le hveq)
      · exact heq
      · exact False.elim (hv_simple r₂ r₁ hgt hr₁_lt.le hveq.symm)
    have hstep_le :
        (∑ r ∈ Finset.range m', resArcWeight a M (v r) (v (r + 1))) ≤
          ∑ r ∈ Finset.range m', G'.rowShortfall a M (stepBuyer r) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have he := hv_arcs r (Finset.mem_range.mp hr)
      have hsub := G'.sub_le_rowShortfall a M he
      simpa [resArcWeight, stepBuyer] using hsub
    have himg_le :
        (∑ r ∈ Finset.range m', G'.rowShortfall a M (stepBuyer r)) ≤
          ∑ i : B', G'.rowShortfall a M i := by
      rw [← Finset.sum_image hstep_inj]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => G'.rowShortfall_nonneg_of_mem a (hM i)
    exact (hstep_le.trans himg_le).trans hsum_short_M
  -- Therefore bfWalkDP stabilizes at k' and is bounded by k' * t!
  have hstab_and_bound : ∀ l₀ : T',
      bfWalkDP G' a M hM (k' + 1) l₀ ≤ p l₀ ∧ p l₀ ≤ (Fintype.card B' : ℝ) * t := by
    intro l₀
    obtain ⟨u₁, hu₁0, hu₁_arcs, hu₁_eq⟩ := bfWalkDP_exists_walk G' a M hM (k' + 1) l₀
    obtain ⟨m₁, v₁, _, hv₁0, hv₁_arcs, hv₁_simple, hv₁_ge⟩ :=
      exists_simple_walk_ge G' a M hM hmax (k' + 1) u₁ hu₁_arcs
    obtain ⟨hm₁_le, hv₁_bound⟩ := hsimple_props m₁ v₁ hv₁_arcs hv₁_simple
    have hle_dp :
        (∑ r ∈ Finset.range m₁, resArcWeight a M (v₁ r) (v₁ (r + 1))) ≤ p l₀ := by
      have hw_le := walk_weight_le_bfWalkDP G' a M hM m₁ v₁ hv₁_arcs
      rw [hv₁0, hu₁0] at hw_le
      exact hw_le.trans (bfWalkDP_mono G' a M hM hm₁_le l₀)
    have hstab : bfWalkDP G' a M hM (k' + 1) l₀ ≤ p l₀ := by
      rw [hu₁_eq]
      exact hv₁_ge.trans hle_dp
    -- Bound p l₀ = bfWalkDP k' l₀ similarly
    obtain ⟨u₀, hu₀0, hu₀_arcs, hu₀_eq⟩ := bfWalkDP_exists_walk G' a M hM k' l₀
    obtain ⟨m₀, v₀, _, _, hv₀_arcs, hv₀_simple, hv₀_ge⟩ :=
      exists_simple_walk_ge G' a M hM hmax k' u₀ hu₀_arcs
    obtain ⟨_, hv₀_bound⟩ := hsimple_props m₀ v₀ hv₀_arcs hv₀_simple
    have hp_le : p l₀ ≤ (Fintype.card B' : ℝ) * t := by
      dsimp [p]
      rw [hu₀_eq]
      exact hv₀_ge.trans hv₀_bound
    exact ⟨hstab, hp_le⟩
  refine ⟨M, p, hM, ⟨?_, ?_⟩, fun l => (hstab_and_bound l).2, ?_⟩
  · intro l
    have := bfWalkDP_mono G' a M hM (Nat.zero_le k') l
    simpa [bfWalkDP] using this
  · intro i l he
    have hstep := bfWalkDP_step_le G' a M hM k' he
    have hstab := (hstab_and_bound (M i)).1
    dsimp [resArcWeight] at hstep
    rw [Equiv.symm_apply_apply] at hstep
    dsimp [p] at hstab ⊢
    linarith
  · calc
      (∑ l : T', p l) ≤ ∑ _l : T', ((Fintype.card B' : ℝ) * t) :=
        Finset.sum_le_sum fun l _ => (hstab_and_bound l).2
      _ = (Fintype.card T' : ℝ) * ((Fintype.card B' : ℝ) * t) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card B' : ℝ) ^ (2 : ℕ) * t := by
        have hcast : (Fintype.card T' : ℝ) = (Fintype.card B' : ℝ) := by exact_mod_cast hk'_eq
        rw [hcast]
        ring

end SupportingSubsidyHelper

/-! ### Separating Bank-Null Buyers (Appendix A.2, p. 23, lines 1180–1190) -/

private lemma stepIntegral_mul_eq_zero_of_zero {B : Chart} {w : StepFn B}
    (hw_nn : ∀ r, 0 ≤ w r) (f : StepFn B) (v : CakeValuation)
    (hzero : stepIntegral B w v = 0) :
    stepIntegral B (fun r => w r * f r) v = 0 := by
  unfold stepIntegral at hzero ⊢
  have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin B.segs.length)),
      0 ≤ w r * v.val (B.segs.get r).toSet :=
    fun r _ => mul_nonneg (hw_nn r) (v.val_nonneg _)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
  refine Finset.sum_eq_zero fun r hr => ?_
  calc
    w r * f r * v.val (B.segs.get r).toSet
        = f r * (w r * v.val (B.segs.get r).toSet) := by ring
    _ = 0 := by rw [hall0 r hr, mul_zero]

lemma tauParam_le_null_sep_tol {k : ℕ} (hk : 1 ≤ k) :
    tauParam k ≤ 1 / (100 * (k : ℝ) ^ (3 : ℕ)) := by
  unfold tauParam
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpow : 100 * (k : ℝ) ^ (3 : ℕ) ≤ (1000 * (k : ℝ)) ^ (12 : ℕ) := by
    have h1 : (k : ℝ) ^ (3 : ℕ) ≤ (k : ℝ) ^ (12 : ℕ) :=
      pow_le_pow_right₀ hk1 (by norm_num)
    have h2 : (100 : ℝ) ≤ (1000 : ℝ) ^ (12 : ℕ) := by norm_num
    calc
      100 * (k : ℝ) ^ (3 : ℕ) ≤ (1000 : ℝ) ^ (12 : ℕ) * (k : ℝ) ^ (12 : ℕ) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (1000 * (k : ℝ)) ^ (12 : ℕ) := by rw [mul_pow]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- **Separating bank-null buyers** (Appendix A.2, p. 23, lines 1180–1189): when some effective
rows are null (`U_i = ∫_B w dv_i = 0`) and some are positive (`U_i > 0`), fixing null buyers at
their assigned open favorites under `M₀`, optimizing the matching on the remaining positive buyers
and titles, paying supporting subsidies (`≤ 1/4` total) plus `1 / (8 * k)` to each positive title
yields a proper fractional division plan with zero within-part shortfall, lead at least
`1 / (10 * k) = 4 * (1 / (40 * k))` over every open fixed title, and constant spare `≥ 5 / 8`. -/
theorem separateBankNullBuyers {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M₀ : Buyer ≃ Title) {τ : ℝ}
    (hw_nn : ∀ r, 0 ≤ w r)
    (hM₀ : G.IsPerfectMatching M₀)
    (hnull_fav : ∀ (i : Buyer) (l : Title),
      stepIntegral B w (v i) = 0 → (i, l) ∈ G.edges → A i l ≤ A i (M₀ i))
    (hpos_short : ∀ (i : Buyer) (l : Title),
      0 < stepIntegral B w (v i) → (i, l) ∈ G.edges →
      A i l - A i (M₀ i) ≤
        (1 / (100 * (Fintype.card Buyer : ℝ) ^ (3 : ℕ))) * stepIntegral B w (v i))
    (hex_null : ∃ i : Buyer, stepIntegral B w (v i) = 0)
    (hex_pos : ∃ i : Buyer, 0 < stepIntegral B w (v i))
    (hτ : 0 ≤ τ) :
    ∃ P : WeightedDivisionPlan B w G A v τ,
      P.beta = 1 / (40 * (Fintype.card Buyer : ℝ)) ∧
      5 / 8 ≤ P.spare ∧
      (∀ i : Buyer, stepIntegral B w (v i) = 0 → P.M i = M₀ i) ∧
      P.IsProper := by
  let U : Buyer → ℝ := fun i => stepIntegral B w (v i)
  have hU_nn : ∀ i : Buyer, 0 ≤ U i := fun i => stepIntegral_nonneg B hw_nn (v i)
  rcases hex_null with ⟨i_null, hi_null⟩
  rcases hex_pos with ⟨i_pos, hi_pos⟩
  have hi_ne : i_null ≠ i_pos := by
    intro hEq; subst hEq; linarith
  set k := Fintype.card Buyer
  have hk_ge2 : 2 ≤ k := by
    calc
      2 = ({i_null, i_pos} : Finset Buyer).card := (Finset.card_pair hi_ne).symm
      _ ≤ (Finset.univ : Finset Buyer).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Positive subtypes and induced open graph
  let PosB := { i : Buyer // 0 < U i }
  let PosT := { l : Title // 0 < U (M₀.symm l) }
  let M₀_pos : PosB ≃ PosT :=
    { toFun := fun i => ⟨M₀ i.1, by simpa using i.2⟩
      invFun := fun l => ⟨M₀.symm l.1, l.2⟩
      left_inv := fun i => Subtype.ext (Equiv.symm_apply_apply M₀ i.1)
      right_inv := fun l => Subtype.ext (Equiv.apply_symm_apply M₀ l.1) }
  let G_pos : BipOpenGraph PosB PosT :=
    ⟨Finset.univ.filter (fun p : PosB × PosT => (p.1.1, p.2.1) ∈ G.edges)⟩
  have hM₀_pos : G_pos.IsPerfectMatching M₀_pos := by
    intro i
    simp only [G_pos, Finset.mem_filter, Finset.mem_univ, true_and, M₀_pos]
    exact hM₀ i.1
  let a_pos : PosB → PosT → ℝ := fun i l => A i.1 l.1 / U i.1
  set t₀ := 1 / (100 * (k : ℝ) ^ (3 : ℕ))
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have hshort_pos : ∀ i : PosB, G_pos.rowShortfall a_pos M₀_pos i ≤ t₀ := by
    intro i
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun l hl => ?_
      have he : (i.1, l.1) ∈ G.edges := by
        have hm := G_pos.mem_neighbors.mp hl
        simpa [G_pos] using hm
      have hle := hpos_short i.1 l.1 i.2 he
      dsimp [a_pos, M₀_pos]
      rw [← sub_div, div_le_iff₀ i.2]
      exact hle
    · exact ht₀_nn
  obtain ⟨M_pos, p_pos, hM_pos, hp_pos_supp, _, hp_pos_sum⟩ :=
    exists_supporting_subsidy_of_shortfall G_pos a_pos M₀_pos hM₀_pos ht₀_nn hshort_pos
  have hcard_pos_le : Fintype.card PosB ≤ k := Fintype.card_subtype_le _
  have hcard_posT_le : Fintype.card PosT ≤ k :=
    (Fintype.card_congr M_pos).symm ▸ hcard_pos_le
  have hp_sum_le_quarter : (∑ l : PosT, p_pos l) ≤ 1 / 4 := by
    have hk_cast : (Fintype.card PosB : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_pos_le
    have hsq : (Fintype.card PosB : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_cast 2
    have h1 : (Fintype.card PosB : ℝ) ^ (2 : ℕ) * t₀ ≤ (k : ℝ) ^ (2 : ℕ) * t₀ :=
      mul_le_mul_of_nonneg_right hsq ht₀_nn
    have h2 : (k : ℝ) ^ (2 : ℕ) * t₀ = 1 / (100 * (k : ℝ)) := by
      dsimp [t₀]
      field_simp [hk_pos.ne']
    have h3 : 1 / (100 * (k : ℝ)) ≤ 1 / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    exact (hp_pos_sum.trans h1).trans (h2.symm ▸ h3)
  -- Extend M_pos to Buyer ≃ Title by fixing null buyers at M₀
  let M : Buyer ≃ Title :=
    { toFun := fun i => if h : 0 < U i then (M_pos ⟨i, h⟩).1 else M₀ i
      invFun := fun l => if h : 0 < U (M₀.symm l) then (M_pos.symm ⟨l, h⟩).1 else M₀.symm l
      left_inv := fun i => by
        by_cases h : 0 < U i
        · simp only [h, ↓reduceDIte]
          have h2 : 0 < U (M₀.symm (M_pos ⟨i, h⟩).1) := (M_pos ⟨i, h⟩).2
          simp only [h2, ↓reduceDIte]
          exact congrArg Subtype.val (Equiv.symm_apply_apply M_pos ⟨i, h⟩)
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      right_inv := fun l => by
        by_cases h : 0 < U (M₀.symm l)
        · simp only [h, ↓reduceDIte]
          have h2 : 0 < U (M_pos.symm ⟨l, h⟩).1 := (M_pos.symm ⟨l, h⟩).2
          simp only [h2, ↓reduceDIte]
          exact congrArg Subtype.val (Equiv.apply_symm_apply M_pos ⟨l, h⟩)
        · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply] }
  have hM_valid : G.IsPerfectMatching M := by
    intro i
    dsimp [M]
    split_ifs with h
    · have hm := hM_pos ⟨i, h⟩
      simpa [G_pos] using hm
    · exact hM₀ i
  let rateVal : Title → ℝ := fun l =>
    if h : 0 < U (M₀.symm l) then p_pos ⟨l, h⟩ + 1 / (8 * (k : ℝ)) else 0
  let f : Title → StepFn B := fun l _ => rateVal l
  set S := 1 - ∑ l : Title, rateVal l
  have hsum_rateVal :
      (∑ l : Title, rateVal l) =
        (∑ l : PosT, p_pos l) + (Fintype.card PosT : ℝ) * (1 / (8 * (k : ℝ))) := by
    have hsub_sum :
        (∑ l : Title, rateVal l) =
          ∑ l : PosT, (p_pos l + 1 / (8 * (k : ℝ))) := by
      let posFilter : Finset Title := Finset.univ.filter (fun l : Title => 0 < U (M₀.symm l))
      have h1 : (∑ l : Title, rateVal l) = ∑ l ∈ posFilter, rateVal l := by
        symm
        refine Finset.sum_subset (Finset.subset_univ posFilter) fun l _ hl_not => ?_
        have hnot : ¬ (0 < U (M₀.symm l)) := by
          simpa [posFilter] using hl_not
        simp [rateVal, hnot]
      have h2 : (∑ l ∈ posFilter, rateVal l) =
          ∑ l : PosT, (p_pos l + 1 / (8 * (k : ℝ))) := by
        have hsub_t := Finset.sum_subtype posFilter
          (p := fun l : Title => 0 < U (M₀.symm l))
          (F := inferInstanceAs (Fintype PosT))
          (fun _ => by simp [posFilter]) rateVal
        refine hsub_t.trans ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp [rateVal]
        simp [l.2]
      exact h1.trans h2
    rw [hsub_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS_ge : 5 / 8 ≤ S := by
    have hposT_cast : (Fintype.card PosT : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_posT_le
    have hterm2 : (Fintype.card PosT : ℝ) * (1 / (8 * (k : ℝ))) ≤ 1 / 8 := by
      calc
        (Fintype.card PosT : ℝ) * (1 / (8 * (k : ℝ)))
            ≤ (k : ℝ) * (1 / (8 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hposT_cast (by positivity)
        _ = 1 / 8 := by field_simp [hk_pos.ne']
    dsimp [S]
    linarith [hsum_rateVal, hp_sum_le_quarter, hterm2]
  set β := 1 / (40 * (k : ℝ))
  have hβ_pos : 0 < β := by positivity
  have hβ_le_S : β ≤ S := by
    have hβ_le : β ≤ 1 / 40 := by
      dsimp [β]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    linarith [hS_ge]
  let part : Buyer → Option ℕ := fun i => if 0 < U i then some 0 else none
  have hpart_symm : ∀ l : Title, part (M.symm l) = (if 0 < U (M₀.symm l) then some 0 else none) := by
    intro l
    change (if 0 < U (M.symm l) then some 0 else none) = _
    dsimp [M]
    by_cases h1 : 0 < U (M₀.symm l)
    · have h2 : 0 < U (M_pos.symm ⟨l, h1⟩).1 := (M_pos.symm ⟨l, h1⟩).2
      simp [h1, h2]
    · simp [h1]
  have hint_const : ∀ (i : Buyer) (l : Title),
      stepIntegral B (fun r => w r * f l r) (v i) = rateVal l * U i := by
    intro i l
    have hfn : (fun r => w r * f l r) = fun r => rateVal l * w r := by
      ext r; dsimp [f]; ring
    rw [hfn, stepIntegral_smul]
  let plan : WeightedDivisionPlan B w G A v τ :=
    { f := f
      spare := S
      beta := β
      M := M
      part := part
      f_nonneg := fun l _ => by
        dsimp [f, rateVal]
        split_ifs with h
        · have := hp_pos_supp.1 ⟨l, h⟩; positivity
        · exact le_rfl
      const_spare := fun _ => rfl
      beta_pos := hβ_pos
      beta_le_spare := hβ_le_S
      is_matching := hM_valid
      part_none_iff := fun i => by
        dsimp [part, U]
        split_ifs with h
        · simp [h.ne']
        · have h0 : stepIntegral B w (v i) = 0 := le_antisymm (le_of_not_gt h) (hU_nn i)
          simp [h0]
      within_shortfall := by
        intro i l hpos hedge hpart_eq
        have hi : 0 < U i := hpos
        have hl : 0 < U (M₀.symm l) := by
          rw [hpart_symm l] at hpart_eq
          dsimp [part] at hpart_eq
          simp only [hi, ↓reduceIte] at hpart_eq
          by_contra hnot
          simp [hnot] at hpart_eq
        have he_pos : (⟨i, hi⟩, ⟨l, hl⟩) ∈ G_pos.edges := by
          simp [G_pos, hedge]
        have hsupp_i := hp_pos_supp.2 ⟨i, hi⟩ ⟨l, hl⟩ he_pos
        dsimp [a_pos] at hsupp_i
        have hmul := mul_le_mul_of_nonneg_right hsupp_i hi.le
        rw [add_mul, add_mul, div_mul_cancel₀ _ hi.ne', div_mul_cancel₀ _ hi.ne'] at hmul
        have hMi : M i = (M_pos ⟨i, hi⟩).1 := by simp [M, hi]
        have hMi_pos : 0 < U (M₀.symm (M i)) := by rw [hMi]; exact (M_pos ⟨i, hi⟩).2
        have hr_l : rateVal l = p_pos ⟨l, hl⟩ + 1 / (8 * (k : ℝ)) := by simp [rateVal, hl]
        have hr_Mi : rateVal (M i) = p_pos (M_pos ⟨i, hi⟩) + 1 / (8 * (k : ℝ)) := by
          have hsub_eq : (⟨M i, hMi_pos⟩ : PosT) = M_pos ⟨i, hi⟩ := Subtype.ext hMi
          simp [rateVal, hMi_pos, hsub_eq]
        rw [hint_const i l, hint_const i (M i), hr_l, hr_Mi]
        have hMi_A : A i (M i) = A i (M_pos ⟨i, hi⟩).1 := congrArg (A i) hMi
        rw [hMi_A]
        have hle0 :
            (A i l + (p_pos ⟨l, hl⟩ + 1 / (8 * (k : ℝ))) * U i) -
              (A i (M_pos ⟨i, hi⟩).1 + (p_pos (M_pos ⟨i, hi⟩) + 1 / (8 * (k : ℝ))) * U i) ≤ 0 := by
          linarith
        exact hle0.trans (by positivity)
      outside_lead := by
        intro i l hpos hedge hpart_ne
        have hi : 0 < U i := hpos
        have hl_not : ¬ (0 < U (M₀.symm l)) := by
          intro hl
          apply hpart_ne
          rw [hpart_symm l]
          dsimp [part]
          simp [hi, hl]
        -- Former title M₀ i is still open and still in PosT!
        have hM₀i_pos : 0 < U (M₀.symm (M₀ i)) := by simpa using hi
        have he_former : (⟨i, hi⟩, ⟨M₀ i, hM₀i_pos⟩) ∈ G_pos.edges := by
          simp [G_pos, hM₀ i]
        have hsupp_former := hp_pos_supp.2 ⟨i, hi⟩ ⟨M₀ i, hM₀i_pos⟩ he_former
        dsimp [a_pos] at hsupp_former
        have hp_former_nn : 0 ≤ p_pos ⟨M₀ i, hM₀i_pos⟩ := hp_pos_supp.1 _
        have hmul := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right hp_former_nn).trans hsupp_former) hi.le
        rw [div_mul_cancel₀ _ hi.ne', add_mul, div_mul_cancel₀ _ hi.ne'] at hmul
        have hMi : M i = (M_pos ⟨i, hi⟩).1 := by simp [M, hi]
        have hMi_pos : 0 < U (M₀.symm (M i)) := by rw [hMi]; exact (M_pos ⟨i, hi⟩).2
        have hr_l : rateVal l = 0 := by simp [rateVal, hl_not]
        have hr_Mi : rateVal (M i) = p_pos (M_pos ⟨i, hi⟩) + 1 / (8 * (k : ℝ)) := by
          have hsub_eq : (⟨M i, hMi_pos⟩ : PosT) = M_pos ⟨i, hi⟩ := Subtype.ext hMi
          simp [rateVal, hMi_pos, hsub_eq]
        rw [hint_const i l, hint_const i (M i), hr_l, zero_mul, add_zero, hr_Mi]
        have hMi_A : A i (M i) = A i (M_pos ⟨i, hi⟩).1 := congrArg (A i) hMi
        rw [hMi_A]
        -- Entrance shortfall bound against open fixed title l
        have hshort_l := hpos_short i l hi hedge
        -- Lead is at least (1 / (8 * k) - t₀) * U i ≥ 4 * β * U i
        have hlead_coef : 4 * β ≤ 1 / (8 * (k : ℝ)) - t₀ := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hpow : (k : ℝ) ≤ (k : ℝ) ^ (3 : ℕ) := by
            have := pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 3)
            simpa using this
          have ht₀_le : t₀ ≤ 1 / (100 * (k : ℝ)) := by
            dsimp [t₀]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          have hdiff_coef : 4 * β ≤ 1 / (8 * (k : ℝ)) - 1 / (100 * (k : ℝ)) := by
            dsimp [β]
            field_simp [hk_pos.ne']
            norm_num
          linarith
        have hlead_U : 4 * β * U i ≤ (1 / (8 * (k : ℝ)) - t₀) * U i :=
          mul_le_mul_of_nonneg_right hlead_coef hi.le
        dsimp [t₀] at hlead_U
        linarith
      null_favorite := by
        intro i l hzero hedge
        have hU0 : U i = 0 := hzero
        have hnot_pos : ¬ (0 < U i) := by rw [hU0]; exact lt_irrefl 0
        have hMi : M i = M₀ i := by simp [M, hnot_pos]
        have hfav := hnull_fav i l hzero hedge
        have hint_l : stepIntegral B (fun r => w r * f l r) (v i) = 0 :=
          stepIntegral_mul_eq_zero_of_zero hw_nn (f l) (v i) hzero
        have hint_M₀i : stepIntegral B (fun r => w r * f (M₀ i) r) (v i) = 0 :=
          stepIntegral_mul_eq_zero_of_zero hw_nn (f (M₀ i)) (v i) hzero
        rw [hMi, hint_l, hint_M₀i, add_zero, add_zero]
        exact ⟨hfav, hfav⟩ }
  refine ⟨plan, rfl, hS_ge, ?_, ?_⟩
  · intro i hzero
    have hU0 : U i = 0 := hzero
    have hnot : ¬ (0 < U i) := by rw [hU0]; exact lt_irrefl 0
    change (if h : 0 < U i then (M_pos ⟨i, h⟩).1 else M₀ i) = M₀ i
    simp [hnot]
  · refine plan.isProper_of_ne (i₁ := i_pos) (i₂ := i_null) ?_
    change part i_pos ≠ part i_null
    have hU_null0 : U i_null = 0 := hi_null
    have hU_pos_gt : 0 < U i_pos := hi_pos
    have hnot_null : ¬ (0 < U i_null) := by rw [hU_null0]; exact lt_irrefl 0
    simp [part, hU_pos_gt, hnot_null]

/-- All-null completion on `B` (Appendix A.2, p. 23, lines 1189–1190: "If all rows are null, place
all the bank arbitrarily at the favorite matching"): assigning uniform rate `1 / k` to every title
exhausts the bank (`1 - ∑_l f_l = 0`) and preserves exact open favorites at `M₀`. -/
theorem allNullBankCompletion {Buyer Title : Type*}
    [Fintype Buyer] [Fintype Title] [Nonempty Buyer]
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M₀ : Buyer ≃ Title)
    (hw_nn : ∀ r, 0 ≤ w r)
    (hM₀ : G.IsPerfectMatching M₀)
    (hall_null : ∀ i : Buyer, stepIntegral B w (v i) = 0)
    (hnull_fav : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges → A i l ≤ A i (M₀ i)) :
    ∃ f : Title → StepFn B,
      (∀ l r, 0 ≤ f l r) ∧
      (∀ r, 1 - ∑ l : Title, f l r = 0) ∧
      G.IsPerfectMatching M₀ ∧
      ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
        A i l + stepIntegral B (fun r => w r * f l r) (v i) ≤
          A i (M₀ i) + stepIntegral B (fun r => w r * f (M₀ i) r) (v i) := by
  have hk_title_pos : (0 : ℝ) < (Fintype.card Title : ℝ) := by
    have : 0 < Fintype.card Title := (Fintype.card_congr M₀) ▸ Fintype.card_pos (α := Buyer)
    exact Nat.cast_pos.mpr this
  let f : Title → StepFn B := fun _ _ => 1 / (Fintype.card Title : ℝ)
  refine ⟨f, fun _ _ => by dsimp [f]; positivity, fun _ => ?_, hM₀, ?_⟩
  · dsimp [f]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hk_title_pos.ne',
      sub_self]
  · intro i l hedge
    have h0 := stepIntegral_mul_eq_zero_of_zero hw_nn (fun _ => 1 / (Fintype.card Title : ℝ))
      (v i) (hall_null i)
    dsimp [f]
    rw [h0, add_zero, add_zero]
    exact hnull_fav i l hedge

/-! ### Lemma A.2: Refunding Two Crops (`res:A.2`, p. 23, lines 1196–1218) -/

/-- Output data for **Lemma A.2 (Refunding two crops)**: the destination titles receiving the two
hosts (possibly equal), the fractional refund rates on the combined bank `C ⊔ R ⊔ Q`, and the
remaining available fraction `Δ = 1 - min x - min y`. -/
structure TwoCropsRefundResult (Title : Type*) where
  titleR : Title
  titleQ : Title
  rateR : ℝ
  rateQ : ℝ
  refundRate : Title → ℝ
  Delta : ℝ

/-- **Lemma A.2 (Refunding two crops)** (`res:A.2`, p. 23, lines 1196–1218). -/
theorem lemma_A2_refund_two_crops {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (R_val Q_val c_val : Buyer → ℝ)
    {w₀ θ : ℝ} {i₀ i₁ : Buyer}
    (hR_nn : ∀ i, 0 ≤ R_val i)
    (hQ_nn : ∀ i, 0 ≤ Q_val i)
    (hc_nn : ∀ i, 0 ≤ c_val i)
    (hw₀ : 0 < w₀ ∧ w₀ ≤ 1)
    (hθ : 0 < θ ∧ θ ≤ 1)
    (hi₀_eq : Q_val i₀ = w₀ * R_val i₀)
    (hi₀_pos : 0 < Q_val i₀)
    (hi₁_disc : θ * (c_val i₁ + R_val i₁ + Q_val i₁) < |Q_val i₁ - w₀ * R_val i₁|) :
    let D : Buyer → ℝ := fun i => c_val i + R_val i + Q_val i
    ∃ res : TwoCropsRefundResult Title,
      (∀ l : Title, 0 ≤ res.refundRate l) ∧
      1 - ∑ l : Title, res.refundRate l = res.Delta ∧
      θ / 2 ≤ res.Delta ∧ res.Delta ≤ 1 ∧
      -- Withdrawing R from titleR and Q from titleQ and adding fractional refunds on C ⊔ R ⊔ Q
      -- keeps M(i)'s net score unchanged, never increases any rival's score, leaves crop-null
      -- rows unchanged, and therefore increases no shortfall beyond the two host moves:
      (∀ (A_moved : Buyer → Title → ℝ),
        let netChange : Buyer → Title → ℝ := fun i l =>
          res.refundRate l * D i -
            ((if l = res.titleR then R_val i else 0) +
             (if l = res.titleQ then Q_val i else 0))
        (∀ i : Buyer, netChange i (M i) = 0) ∧
        (∀ i l, netChange i l ≤ 0) ∧
        (∀ i l, D i = 0 → netChange i l = 0) ∧
        (∀ i : Buyer,
          G.rowShortfall (fun i' l' => A_moved i' l' + netChange i' l') M i ≤
            G.rowShortfall A_moved M i)) ∧
      -- Effective-share dichotomy for any earlier unspent bank values s ≥ 0 and 0 < d_* ≤ 1/2:
      (∀ (s : Buyer → ℝ) (d_star : ℝ),
        (∀ i, 0 ≤ s i) →
        0 < d_star → d_star ≤ 1 / 2 →
        let U : Buyer → ℝ := fun i => s i + res.Delta * D i
        let hasShareRange : Prop :=
          ∃ a b : Buyer, 0 < U a ∧ 0 < U b ∧
            (d_star * θ / 8 ≤ |(res.Delta * D a) / U a - (res.Delta * D b) / U b| ∨
             d_star * θ / 8 ≤ |(res.Delta * R_val a) / U a - (res.Delta * R_val b) / U b| ∨
             d_star * θ / 8 ≤ |(res.Delta * Q_val a) / U a - (res.Delta * Q_val b) / U b|)
        ((∃ i : Buyer, 0 < U i ∧ d_star ≤ (res.Delta * D i) / U i) → hasShareRange) ∧
        ((∀ i : Buyer, 0 < U i → D i ≤ 2 * d_star * s i / res.Delta) ∨ hasShareRange)) := by
  dsimp only
  let D : Buyer → ℝ := fun i => c_val i + R_val i + Q_val i
  have hD_nn : ∀ i : Buyer, 0 ≤ D i := fun i => by
    dsimp [D]; linarith [hc_nn i, hR_nn i, hQ_nn i]
  have hDi₀_pos : 0 < D i₀ := by
    dsimp [D]; linarith [hc_nn i₀, hR_nn i₀]
  have hDi₁_pos : 0 < D i₁ := by
    by_contra hnot
    have hD0 : D i₁ = 0 := le_antisymm (le_of_not_gt hnot) (hD_nn i₁)
    have hR0 : R_val i₁ = 0 := le_antisymm (by dsimp [D] at hD0; linarith [hc_nn i₁, hQ_nn i₁]) (hR_nn i₁)
    have hQ0 : Q_val i₁ = 0 := le_antisymm (by dsimp [D] at hD0; linarith [hc_nn i₁, hR_nn i₁]) (hQ_nn i₁)
    change θ * D i₁ < _ at hi₁_disc
    rw [hD0, hR0, hQ0] at hi₁_disc
    norm_num at hi₁_disc
  let PosD : Finset Buyer := Finset.univ.filter (fun i => 0 < D i)
  have hi₀_mem : i₀ ∈ PosD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDi₀_pos⟩
  have hi₁_mem : i₁ ∈ PosD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDi₁_pos⟩
  have hPosD_ne : PosD.Nonempty := ⟨i₀, hi₀_mem⟩
  let x : Buyer → ℝ := fun i => R_val i / D i
  let y : Buyer → ℝ := fun i => Q_val i / D i
  have hxy_nn : ∀ i : Buyer, 0 ≤ x i ∧ 0 ≤ y i := fun i =>
    ⟨div_nonneg (hR_nn i) (hD_nn i), div_nonneg (hQ_nn i) (hD_nn i)⟩
  have hxy_sum_le1 : ∀ i ∈ PosD, x i + y i ≤ 1 := by
    intro i hi
    have hDi : 0 < D i := (Finset.mem_filter.mp hi).2
    dsimp [x, y]
    rw [← add_div, div_le_one hDi]
    dsimp [D]; linarith [hc_nn i]
  -- Coordinate range of x or y on PosD is > θ / 2
  have hrange_xy : θ / 2 ≤ |x i₁ - x i₀| ∨ θ / 2 ≤ |y i₁ - y i₀| := by
    have h0 : y i₀ - w₀ * x i₀ = 0 := by
      dsimp [x, y]
      rw [hi₀_eq, mul_div_assoc]
      ring
    have h1 : θ < |y i₁ - w₀ * x i₁| := by
      dsimp [x, y]
      have hrewrite : Q_val i₁ / D i₁ - w₀ * (R_val i₁ / D i₁) =
          (Q_val i₁ - w₀ * R_val i₁) / D i₁ := by ring
      rw [hrewrite, abs_div, abs_of_pos hDi₁_pos, lt_div_iff₀ hDi₁_pos]
      exact hi₁_disc
    have htri : |y i₁ - w₀ * x i₁| ≤ |y i₁ - y i₀| + |x i₁ - x i₀| := by
      have hsub : y i₁ - w₀ * x i₁ = (y i₁ - y i₀) - w₀ * (x i₁ - x i₀) := by linarith
      rw [hsub]
      calc
        |(y i₁ - y i₀) - w₀ * (x i₁ - x i₀)|
            ≤ |y i₁ - y i₀| + |w₀ * (x i₁ - x i₀)| := abs_sub _ _
        _ = |y i₁ - y i₀| + w₀ * |x i₁ - x i₀| := by
            rw [abs_mul, abs_of_pos hw₀.1]
        _ ≤ |y i₁ - y i₀| + 1 * |x i₁ - x i₀| :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hw₀.2 (abs_nonneg _))
        _ = |y i₁ - y i₀| + |x i₁ - x i₀| := by ring
    by_contra hneither
    push Not at hneither
    linarith
  -- Choose minimizers i_x, i_y ∈ PosD of x and y
  obtain ⟨i_x, hi_x_mem, hi_x_eq⟩ := Finset.exists_mem_eq_inf' hPosD_ne x
  obtain ⟨i_y, hi_y_mem, hi_y_eq⟩ := Finset.exists_mem_eq_inf' hPosD_ne y
  set x_min := PosD.inf' hPosD_ne x
  set y_min := PosD.inf' hPosD_ne y
  have hx_min_le : ∀ i ∈ PosD, x_min ≤ x i := fun i hi => Finset.inf'_le x hi
  have hy_min_le : ∀ i ∈ PosD, y_min ≤ y i := fun i hi => Finset.inf'_le y hi
  have hx_min_nn : 0 ≤ x_min := hi_x_eq ▸ (hxy_nn i_x).1
  have hy_min_nn : 0 ≤ y_min := hi_y_eq ▸ (hxy_nn i_y).2
  let titleR := M i_x
  let titleQ := M i_y
  let refundRate : Title → ℝ := fun l =>
    (if l = titleR then x_min else 0) + (if l = titleQ then y_min else 0)
  set Delta := 1 - x_min - y_min
  have hsum_refund : (∑ l : Title, refundRate l) = x_min + y_min := by
    dsimp [refundRate]
    simp [Finset.sum_add_distrib]
  have hDelta_le1 : Delta ≤ 1 := by dsimp [Delta]; linarith
  have hDelta_ge : θ / 2 ≤ Delta := by
    rcases hrange_xy with hx_r | hy_r
    · -- Either x i₁ - x i₀ ≥ θ / 2 or x i₀ - x i₁ ≥ θ / 2
      obtain ⟨i_max, hi_max_mem, hx_gap⟩ : ∃ i_max ∈ PosD, θ / 2 ≤ x i_max - x_min := by
        rcases le_total (x i₀) (x i₁) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hx_r
          exact ⟨i₁, hi₁_mem, by linarith [hx_min_le i₀ hi₀_mem]⟩
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hx_r
          exact ⟨i₀, hi₀_mem, by linarith [hx_min_le i₁ hi₁_mem]⟩
      have hsum_max := hxy_sum_le1 i_max hi_max_mem
      have hy_le := hy_min_le i_max hi_max_mem
      dsimp [Delta]; linarith
    · obtain ⟨i_max, hi_max_mem, hy_gap⟩ : ∃ i_max ∈ PosD, θ / 2 ≤ y i_max - y_min := by
        rcases le_total (y i₀) (y i₁) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hy_r
          exact ⟨i₁, hi₁_mem, by linarith [hy_min_le i₀ hi₀_mem]⟩
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hy_r
          exact ⟨i₀, hi₀_mem, by linarith [hy_min_le i₁ hi₁_mem]⟩
      have hsum_max := hxy_sum_le1 i_max hi_max_mem
      have hx_le := hx_min_le i_max hi_max_mem
      dsimp [Delta]; linarith
  have hDelta_pos : 0 < Delta := (half_pos hθ.1).trans_le hDelta_ge
  let res : TwoCropsRefundResult Title :=
    { titleR := titleR
      titleQ := titleQ
      rateR := x_min
      rateQ := y_min
      refundRate := refundRate
      Delta := Delta }
  refine ⟨res, ?_, ?_, hDelta_ge, hDelta_le1, ?_, ?_⟩
  · intro l
    dsimp [res, refundRate]
    split_ifs <;> linarith
  · dsimp [res]
    linarith [hsum_refund]
  · -- Shortfall preservation
    intro A_moved
    dsimp only [res]
    set netChange : Buyer → Title → ℝ := fun i l =>
      refundRate l * D i -
        ((if l = titleR then R_val i else 0) + (if l = titleQ then Q_val i else 0))
    have hnet_split : ∀ (i : Buyer) (l : Title),
        netChange i l =
          (if l = titleR then x_min * D i - R_val i else 0) +
          (if l = titleQ then y_min * D i - Q_val i else 0) := by
      intro i l
      dsimp [netChange, refundRate]
      split_ifs <;> ring
    have hnet_Mi : ∀ i : Buyer, netChange i (M i) = 0 := by
      intro i
      rw [hnet_split]
      have h1 : (if M i = titleR then x_min * D i - R_val i else 0) = 0 := by
        dsimp [titleR]
        split_ifs with heq
        · have hi_eq : i = i_x := M.injective heq
          subst hi_eq
          have hDx : 0 < D i := (Finset.mem_filter.mp hi_x_mem).2
          rw [hi_x_eq]
          dsimp [x]
          rw [div_mul_cancel₀ _ hDx.ne', sub_self]
        · rfl
      have h2 : (if M i = titleQ then y_min * D i - Q_val i else 0) = 0 := by
        dsimp [titleQ]
        split_ifs with heq
        · have hi_eq : i = i_y := M.injective heq
          subst hi_eq
          have hDy : 0 < D i := (Finset.mem_filter.mp hi_y_mem).2
          rw [hi_y_eq]
          dsimp [y]
          rw [div_mul_cancel₀ _ hDy.ne', sub_self]
        · rfl
      rw [h1, h2, add_zero]
    have hnet_le0 : ∀ (i : Buyer) (l : Title), netChange i l ≤ 0 := by
      intro i l
      rw [hnet_split]
      have h1 : (if l = titleR then x_min * D i - R_val i else 0) ≤ 0 := by
        split_ifs
        · by_cases hDi : 0 < D i
          · have hmem : i ∈ PosD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDi⟩
            have hle := (le_div_iff₀ hDi).mp (hx_min_le i hmem)
            linarith
          · have hD0 : D i = 0 := le_antisymm (le_of_not_gt hDi) (hD_nn i)
            rw [hD0, mul_zero]; linarith [hR_nn i]
        · exact le_rfl
      have h2 : (if l = titleQ then y_min * D i - Q_val i else 0) ≤ 0 := by
        split_ifs
        · by_cases hDi : 0 < D i
          · have hmem : i ∈ PosD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDi⟩
            have hle := (le_div_iff₀ hDi).mp (hy_min_le i hmem)
            linarith
          · have hD0 : D i = 0 := le_antisymm (le_of_not_gt hDi) (hD_nn i)
            rw [hD0, mul_zero]; linarith [hQ_nn i]
        · exact le_rfl
      linarith
    have hnet_zero_null : ∀ (i : Buyer) (l : Title), D i = 0 → netChange i l = 0 := by
      intro i l hD0
      have hR0 : R_val i = 0 :=
        le_antisymm (by dsimp [D] at hD0; linarith [hc_nn i, hQ_nn i]) (hR_nn i)
      have hQ0 : Q_val i = 0 :=
        le_antisymm (by dsimp [D] at hD0; linarith [hc_nn i, hR_nn i]) (hQ_nn i)
      rw [hnet_split, hD0, hR0, hQ0]
      simp
    refine ⟨hnet_Mi, hnet_le0, hnet_zero_null, ?_⟩
    intro i
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun l hl => ?_
      have hle_diff :
          (A_moved i l + netChange i l) - (A_moved i (M i) + netChange i (M i)) ≤
            A_moved i l - A_moved i (M i) := by
        rw [hnet_Mi i]
        linarith [hnet_le0 i l]
      exact hle_diff.trans (Finset.le_sup' (fun l' => A_moved i l' - A_moved i (M i)) hl)
    · exact le_rfl
  · -- Effective-share dichotomy
    intro s d_star hs_nn hd_pos hd_le
    dsimp only [res]
    let U : Buyer → ℝ := fun i => s i + Delta * D i
    let z : Buyer → ℝ := fun i => (Delta * D i) / U i
    have hPosD_PosU : ∀ i ∈ PosD, 0 < U i := by
      intro i hi
      have hDi : 0 < D i := (Finset.mem_filter.mp hi).2
      dsimp [U]
      nlinarith [hs_nn i]
    have hshare_of_big :
        (∃ i : Buyer, 0 < U i ∧ d_star ≤ z i) →
        ∃ a b : Buyer, 0 < U a ∧ 0 < U b ∧
          (d_star * θ / 8 ≤ |z a - z b| ∨
           d_star * θ / 8 ≤ |(Delta * R_val a) / U a - (Delta * R_val b) / U b| ∨
           d_star * θ / 8 ≤ |(Delta * Q_val a) / U a - (Delta * Q_val b) / U b|) := by
      rintro ⟨i_star, hi_star_U, hi_star_z⟩
      by_cases hrange_z : ∃ a b : Buyer, 0 < U a ∧ 0 < U b ∧ d_star * θ / 8 ≤ |z a - z b|
      · rcases hrange_z with ⟨a, b, ha, hb, hz_ab⟩
        exact ⟨a, b, ha, hb, Or.inl hz_ab⟩
      · push Not at hrange_z
        -- Then every positive effective row has z i > d_* / 2!
        have hz_gt_half : ∀ i : Buyer, 0 < U i → d_star / 2 ≤ z i := by
          intro i hiU
          have hclose := hrange_z i_star i hi_star_U hiU
          have hlo := (abs_lt.mp hclose).2
          -- z i_star - z i < d_star * θ / 8 ≤ d_star / 8 ≤ d_star / 2
          have hθ1 : d_star * θ / 8 ≤ d_star / 2 := by nlinarith [hθ.2]
          linarith
        have hUi₀ := hPosD_PosU i₀ hi₀_mem
        have hUi₁ := hPosD_PosU i₁ hi₁_mem
        have hclose01 : |z i₁ - z i₀| ≤ d_star * θ / 8 :=
          (hrange_z i₁ i₀ hUi₁ hUi₀).le
        have hclose10 : |z i₀ - z i₁| ≤ d_star * θ / 8 := by
          rwa [abs_sub_comm]
        -- Helper: product share difference when coordinate u_c ∈ [0, 1] has |u_c i₁ - u_c i₀| ≥ θ / 2
        have prod_bound : ∀ (V_c : Buyer → ℝ),
            (∀ i ∈ PosD, 0 ≤ V_c i / D i ∧ V_c i / D i ≤ 1) →
            θ / 2 ≤ |V_c i₁ / D i₁ - V_c i₀ / D i₀| →
            d_star * θ / 8 ≤ |(Delta * V_c i₁) / U i₁ - (Delta * V_c i₀) / U i₀| := by
          intro V_c hc_bds hc_gap
          have hprod_eq : ∀ i ∈ PosD, (Delta * V_c i) / U i = z i * (V_c i / D i) := by
            intro i hi
            have hDi : 0 < D i := (Finset.mem_filter.mp hi).2
            dsimp [z]
            field_simp [hDi.ne']
          rw [hprod_eq i₁ hi₁_mem, hprod_eq i₀ hi₀_mem]
          set c₁ := V_c i₁ / D i₁
          set c₀ := V_c i₀ / D i₀
          rcases le_total c₀ c₁ with hle | hle
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hc_gap
            have hz1 : d_star / 2 ≤ z i₁ := hz_gt_half i₁ hUi₁
            have hc0_bds := hc_bds i₀ hi₀_mem
            have hmain : d_star * θ / 4 ≤ z i₁ * (c₁ - c₀) := by
              have hθ_nn : 0 ≤ θ / 2 := (half_pos hθ.1).le
              have hz1_nn : 0 ≤ z i₁ := (half_pos hd_pos).le.trans hz1
              calc
                d_star * θ / 4 = (d_star / 2) * (θ / 2) := by ring
                _ ≤ z i₁ * (c₁ - c₀) :=
                  mul_le_mul hz1 hc_gap hθ_nn hz1_nn
            have herr : |(z i₁ - z i₀) * c₀| ≤ d_star * θ / 8 := by
              rw [abs_mul, abs_of_nonneg hc0_bds.1]
              calc
                |z i₁ - z i₀| * c₀ ≤ |z i₁ - z i₀| * 1 :=
                  mul_le_mul_of_nonneg_left hc0_bds.2 (abs_nonneg _)
                _ = |z i₁ - z i₀| := mul_one _
                _ ≤ d_star * θ / 8 := hclose01
            have hident : z i₁ * c₁ - z i₀ * c₀ = z i₁ * (c₁ - c₀) + (z i₁ - z i₀) * c₀ := by ring
            have hge : d_star * θ / 8 ≤ z i₁ * c₁ - z i₀ * c₀ := by
              have hlo := (abs_le.mp herr).1
              linarith
            exact hge.trans (le_abs_self _)
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hc_gap
            have hz0 : d_star / 2 ≤ z i₀ := hz_gt_half i₀ hUi₀
            have hc1_bds := hc_bds i₁ hi₁_mem
            have hmain : d_star * θ / 4 ≤ z i₀ * (c₀ - c₁) := by
              have hθ_nn : 0 ≤ θ / 2 := (half_pos hθ.1).le
              have hz0_nn : 0 ≤ z i₀ := (half_pos hd_pos).le.trans hz0
              calc
                d_star * θ / 4 = (d_star / 2) * (θ / 2) := by ring
                _ ≤ z i₀ * (c₀ - c₁) :=
                  mul_le_mul hz0 hc_gap hθ_nn hz0_nn
            have herr : |(z i₀ - z i₁) * c₁| ≤ d_star * θ / 8 := by
              rw [abs_mul, abs_of_nonneg hc1_bds.1]
              calc
                |z i₀ - z i₁| * c₁ ≤ |z i₀ - z i₁| * 1 :=
                  mul_le_mul_of_nonneg_left hc1_bds.2 (abs_nonneg _)
                _ = |z i₀ - z i₁| := mul_one _
                _ ≤ d_star * θ / 8 := hclose10
            have hident : z i₀ * c₀ - z i₁ * c₁ = z i₀ * (c₀ - c₁) + (z i₀ - z i₁) * c₁ := by ring
            have hge : d_star * θ / 8 ≤ z i₀ * c₀ - z i₁ * c₁ := by
              have hlo := (abs_le.mp herr).1
              linarith
            rw [abs_sub_comm]
            exact hge.trans (le_abs_self _)
        rcases hrange_xy with hx_r | hy_r
        · refine ⟨i₁, i₀, hUi₁, hUi₀, Or.inr (Or.inl (prod_bound R_val ?_ hx_r))⟩
          intro i hi
          exact ⟨(hxy_nn i).1, by linarith [(hxy_nn i).2, hxy_sum_le1 i hi]⟩
        · refine ⟨i₁, i₀, hUi₁, hUi₀, Or.inr (Or.inr (prod_bound Q_val ?_ hy_r))⟩
          intro i hi
          exact ⟨(hxy_nn i).2, by linarith [(hxy_nn i).1, hxy_sum_le1 i hi]⟩
    refine ⟨hshare_of_big, ?_⟩
    by_cases hex : ∃ i : Buyer, 0 < U i ∧ d_star ≤ z i
    · exact Or.inr (hshare_of_big hex)
    · left
      push Not at hex
      intro i hiU
      have hlt : (Delta * D i) / U i < d_star := hex i hiU
      have hmul : Delta * D i ≤ d_star * (s i + Delta * D i) :=
        ((div_lt_iff₀ hiU).mp hlt).le
      -- (1 - d_star) * Delta * D i ≤ d_star * s i, and 1 / 2 ≤ 1 - d_star
      have h1 : (1 / 2) * (Delta * D i) ≤ (1 - d_star) * (Delta * D i) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hDelta_pos.le (hD_nn i))
      have h2 : (1 - d_star) * (Delta * D i) ≤ d_star * s i := by linarith
      have h3 : Delta * D i ≤ 2 * d_star * s i := by linarith
      exact (le_div_iff₀ hDelta_pos).mpr (by linarith)

/-! ### Lemma A.3: Paying for Closed Comparisons (`res:A.3`, p. 24, lines 1223–1242) -/

/-- Outcome of **Lemma A.3 (Paying for closed comparisons)**:
* `verified grants tail openGrantVal tailVal`: every open grant reading and tail reading passed,
  closing every designated comparison with a positive tail and next tolerance `τ'`.
* `discrepant piece pieceVal i₁ i₂`: a physical subchart `piece` of `B` was read by every buyer
  and its normalized share `v_i(piece) / v_i(B)` differs by at least `e` between `i₁` and `i₂`. -/
inductive PaymentTestOutcome (Buyer Title : Type) where
  | verified
      (grants : Title → Chart)
      (tail : Chart)
      (openGrantVal : Buyer → Title → ℝ)
      (tailVal : Buyer → ℝ)
  | discrepant
      (piece : Chart)
      (pieceVal : Buyer → ℝ)
      (i₁ i₂ : Buyer)

section PaymentSubroutines

private lemma cutChartIntervalBoxes_left_rc_false {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (box : ChartSeg) (i : Fin n) (wvals : List ℝ) (t : ℝ)
    (hW : W.Valid) (hbox : box.Valid)
    (hwvals : wvals = W.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (ht0 : 0 ≤ t) (ht1 : t ≤ (V i).val (W.restrict box).toSet) :
    RWTree.Spec V (fun LR =>
      LR.1.rc = false ∧
      LR.1.Valid ∧ LR.2.Valid ∧
      LR.1.toSet ⊆ box.toSet ∧
      (V i).val (W.restrict LR.1).toSet = t)
      3 (cutChartIntervalBoxes W box i wvals t) := by
  change RWTree.Spec V _ (2 + 1) _
  refine (evalChartIntervalWithSegs_spec V W box i wvals hW hwvals).bind ?_
  rintro ⟨_, subVals⟩ ⟨_, hsub⟩
  dsimp only at hsub ⊢
  unfold cutChartIntervalWithSubVals
  split_ifs with hle0
  · have ht_eq : t = 0 := le_antisymm hle0 ht0
    have hsp_v := ChartSeg.splitAt_valid hbox le_rfl hbox.2.1
    refine .pure ⟨rfl, hsp_v.1, hsp_v.2, ?_, ?_⟩
    · simp [ChartSeg.splitAt, ChartSeg.toSet]
    · simp [ChartSeg.splitAt, ChartSeg.toSet, ht_eq]
  · have hrest_val : (W.restrict box).Valid := W.restrict_valid hW box
    have hsum_eq : subVals.sum = (V i).val (W.restrict box).toSet := by
      rw [hrest_val.val_toSet (V i), hsub]
    have ht_pos : 0 < t := lt_of_not_ge hle0
    have hsub_ab : ∀ s' ∈ (W.restrict box).segs, box.a ≤ s'.a ∧ s'.b ≤ box.b := by
      intro s' hs'
      rcases List.mem_filterMap.mp hs' with ⟨s, _, hopt⟩
      rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
      exact ⟨le_max_right _ _, min_le_right _ _⟩
    refine spec_map (findCutPointPos_spec V i box.a box.b (W.restrict box).segs subVals t
      hrest_val hsub_ab hsub ht_pos (hsum_eq.symm ▸ ht1)) ?_
    rintro x ⟨_, hx1, hx2, hval_inter⟩
    have hsp_v := ChartSeg.splitAt_valid hbox hx1 hx2
    have hsub1 : (box.splitAt x).1.toSet ⊆ box.toSet := by
      rw [← ChartSeg.splitAt_union hx1 hx2]
      exact Set.subset_union_left
    have hico_sub : Set.Ico box.a x ⊆ box.toSet := by
      simpa [ChartSeg.splitAt, ChartSeg.toSet] using hsub1
    have hset_eq : (W.restrict (box.splitAt x).1).toSet =
        (W.restrict box).toSet ∩ Set.Ico box.a x := by
      rw [W.restrict_toSet, W.restrict_toSet, Set.inter_assoc, Set.inter_eq_right.mpr hico_sub]
      rfl
    exact ⟨rfl, hsp_v.1, hsp_v.2, hsub1, hset_eq ▸ hval_inter⟩

/-- Lookup a value in an association list with a fallback default. -/
private def assocLookup {α β : Type*} [DecidableEq α] (default : β) (k : α) :
    List (α × β) → β
  | [] => default
  | (a, b) :: rest => if k = a then b else assocLookup default k rest

private lemma assocLookup_mem {α β : Type*} [DecidableEq α]
    (default : β) (k : α) :
    ∀ {L : List (α × β)}, k ∈ L.map Prod.fst → (k, assocLookup default k L) ∈ L
  | [], hmem => by simp at hmem
  | (a, b) :: rest, hmem => by
      dsimp [assocLookup]
      by_cases hka : k = a
      · subst hka
        simp only [↓reduceIte]
        exact List.mem_cons_self
      · simp only [hka, ↓reduceIte]
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with hEq | hmem_rest
        · exact False.elim (hka hEq)
        · exact List.mem_cons_of_mem _ (assocLookup_mem default k hmem_rest)

private lemma assocLookup_eq_of_nodup {α β : Type*} [DecidableEq α]
    (default : β) {k : α} {v : β} :
    ∀ {L : List (α × β)}, (L.map Prod.fst).Nodup → (k, v) ∈ L → assocLookup default k L = v
  | [], _, hmem => by simp at hmem
  | (a, b) :: rest, hnd, hmem => by
      dsimp [assocLookup]
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hEq | hmem_rest
      · cases hEq
        simp
      · have hne : k ≠ a := by
          intro hka
          subst hka
          exact hnd.1 (List.mem_map.mpr ⟨(k, v), hmem_rest, rfl⟩)
        simp only [hne, ↓reduceIte]
        exact assocLookup_eq_of_nodup default hnd.2 hmem_rest

private lemma pairwise_snd_of_nodup_fst {α β : Type*} {R : β → β → Prop}
    {L : List (α × β)} (hnd : (L.map Prod.fst).Nodup)
    (hp : (L.map Prod.snd).Pairwise R)
    {k₁ k₂ : α} {v₁ v₂ : β} (hne : k₁ ≠ k₂)
    (hm₁ : (k₁, v₁) ∈ L) (hm₂ : (k₂, v₂) ∈ L) (hsym : ∀ x y, R x y → R y x) : R v₁ v₂ := by
  induction L with
  | nil => simp at hm₁
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.pairwise_cons] at hnd hp
      rcases List.mem_cons.mp hm₁ with rfl | hm₁_tl
      · rcases List.mem_cons.mp hm₂ with hEq | hm₂_tl
        · exact False.elim (hne (congrArg Prod.fst hEq).symm)
        · exact hp.1 v₂ (List.mem_map.mpr ⟨(k₂, v₂), hm₂_tl, rfl⟩)
      · rcases List.mem_cons.mp hm₂ with rfl | hm₂_tl
        · exact hsym _ _ (hp.1 v₁ (List.mem_map.mpr ⟨(k₁, v₁), hm₁_tl, rfl⟩))
        · exact ih hnd.2 hp.2 hm₁_tl hm₂_tl

private lemma assocLookup_eq_of_forall {α β : Type*} [DecidableEq α]
    (default : β) (f : α → β) (k : α) :
    ∀ {L : List (α × β)},
      (∀ p ∈ L, p.2 = f p.1) →
      k ∈ L.map Prod.fst →
      assocLookup default k L = f k
  | [], _, hmem => by simp at hmem
  | (a, b) :: rest, hall, hmem => by
      dsimp [assocLookup]
      by_cases hka : k = a
      · subst hka
        simp only [↓reduceIte]
        exact hall (k, b) List.mem_cons_self
      · simp only [hka, ↓reduceIte]
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with hEq | hmem_rest
        · exact False.elim (hka hEq)
        · exact assocLookup_eq_of_forall default f k
            (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hmem_rest

/-- Evaluate a chart interval `(W, box)` for every buyer in `buyers`, using at most
`2 * buyers.length` queries. -/
private noncomputable def evalBoxForBuyers {n : ℕ} {Buyer : Type}
    (W : Chart) (box : ChartSeg) (buyerIdx : Buyer → Fin n) (wvals : Buyer → List ℝ) :
    List Buyer → RWTree n (List (Buyer × ℝ))
  | [] => .pure []
  | i :: rest =>
      (evalChartInterval W box (buyerIdx i) (wvals i)).bind fun v_i =>
        (evalBoxForBuyers W box buyerIdx wvals rest).map fun tail => (i, v_i) :: tail

private lemma evalBoxForBuyers_spec {n : ℕ} {Buyer : Type} (V : Fin n → CakeValuation)
    (W : Chart) (box : ChartSeg) (buyerIdx : Buyer → Fin n) (wvals : Buyer → List ℝ)
    (buyers : List Buyer)
    (hW : W.Valid)
    (hwvals : ∀ i : Buyer, wvals i = W.segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun L =>
        L.map Prod.fst = buyers ∧
        ∀ p ∈ L, p.2 = (V (buyerIdx p.1)).val (W.restrict box).toSet)
      (2 * buyers.length)
      (evalBoxForBuyers W box buyerIdx wvals buyers) := by
  induction buyers with
  | nil =>
      dsimp [evalBoxForBuyers]
      exact .pure ⟨rfl, by simp⟩
  | cons i rest ih =>
      dsimp only [evalBoxForBuyers, List.length_cons]
      have hbud : 2 + 2 * rest.length ≤ 2 * (rest.length + 1) := by omega
      refine ((evalChartInterval_spec V W box (buyerIdx i) (wvals i) hW (hwvals i)).bind ?_).mono_budget hbud
      intro v_i hv_i
      refine spec_map ih ?_
      rintro tail ⟨hmap, hall⟩
      refine ⟨by simp [hmap], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hv_i
      · exact hall p hmem

/-- Record `B_rem = ⟨(B.restrict boxL).segs ++ (B.restrict boxR).segs⟩` segment values for every
buyer in `buyers`, using at most `4 * buyers.length` queries. -/
private noncomputable def recordRemChartVals {n : ℕ} {Buyer : Type}
    (B : Chart) (boxL boxR : ChartSeg) (buyerIdx : Buyer → Fin n) (bvals : Buyer → List ℝ) :
    List Buyer → RWTree n (List (Buyer × List ℝ))
  | [] => .pure []
  | i :: rest =>
      (evalChartIntervalWithSegs B boxL (buyerIdx i) (bvals i)).bind fun (_, svL) =>
        (evalChartIntervalWithSegs B boxR (buyerIdx i) (bvals i)).bind fun (_, svR) =>
          (recordRemChartVals B boxL boxR buyerIdx bvals rest).map fun tail =>
            (i, svL ++ svR) :: tail

private lemma recordRemChartVals_spec {n : ℕ} {Buyer : Type} (V : Fin n → CakeValuation)
    (B : Chart) (boxL boxR : ChartSeg) (buyerIdx : Buyer → Fin n) (bvals : Buyer → List ℝ)
    (buyers : List Buyer)
    (hB : B.Valid)
    (hB_rem : (⟨(B.restrict boxL).segs ++ (B.restrict boxR).segs⟩ : Chart).Valid)
    (hbvals : ∀ i : Buyer, bvals i = B.segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun L =>
        let B_rem : Chart := ⟨(B.restrict boxL).segs ++ (B.restrict boxR).segs⟩
        L.map Prod.fst = buyers ∧
        ∀ p ∈ L, p.2 = B_rem.segs.map (fun s => (V (buyerIdx p.1)).val (Set.Icc s.a s.b)))
      (4 * buyers.length)
      (recordRemChartVals B boxL boxR buyerIdx bvals buyers) := by
  induction buyers with
  | nil =>
      dsimp [recordRemChartVals]
      exact .pure ⟨rfl, by simp⟩
  | cons i rest ih =>
      dsimp only [recordRemChartVals, List.length_cons]
      have hbud : 2 + (2 + 4 * rest.length) ≤ 4 * (rest.length + 1) := by omega
      refine ((evalChartIntervalWithSegs_spec V B boxL (buyerIdx i) (bvals i) hB (hbvals i)).bind ?_).mono_budget hbud
      rintro ⟨_, svL⟩ ⟨_, hsvL⟩
      dsimp only at hsvL ⊢
      refine (evalChartIntervalWithSegs_spec V B boxR (buyerIdx i) (bvals i) hB (hbvals i)).bind ?_
      rintro ⟨_, svR⟩ ⟨_, hsvR⟩
      dsimp only at hsvR ⊢
      refine spec_map ih ?_
      rintro tail ⟨hmap, hall⟩
      refine ⟨by simp [hmap], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · dsimp only
        rw [List.map_append]
        have hconvL :
            (B.restrict boxL).segs.map (fun s => (V (buyerIdx i)).val s.toSet) =
              (B.restrict boxL).segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b)) := by
          refine List.map_congr_left fun s hs => ?_
          exact s.val_toSet (V (buyerIdx i))
            (hB_rem.1 s (List.mem_append_left _ hs)).2.1
        have hconvR :
            (B.restrict boxR).segs.map (fun s => (V (buyerIdx i)).val s.toSet) =
              (B.restrict boxR).segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b)) := by
          refine List.map_congr_left fun s hs => ?_
          exact s.val_toSet (V (buyerIdx i))
            (hB_rem.1 s (List.mem_append_right _ hs)).2.1
        rw [hsvL, hsvR, hconvL, hconvR]
      · exact hall p hmem

/-- Cut successive grants in `titles` order along `(B_rem, boxCur)` in `i_ref`'s measure, using
at most `3 * titles.length` queries. -/
private noncomputable def cutGrantsInOrder {n : ℕ} {Title : Type}
    (B_rem : Chart) (refIdx : Fin n) (remRefVals : List ℝ) (targets : Title → ℝ) :
    ChartSeg → List Title → RWTree n (List (Title × ChartSeg))
  | _, [] => .pure []
  | boxCur, [l_last] => .pure [(l_last, boxCur)]
  | boxCur, l :: l₂ :: rest =>
      (cutChartIntervalBoxes B_rem boxCur refIdx remRefVals (targets l)).bind fun (boxL, boxR) =>
        (cutGrantsInOrder B_rem refIdx remRefVals targets boxR (l₂ :: rest)).map fun tail =>
          (l, boxL) :: tail

private lemma cutGrantsInOrder_spec {n : ℕ} {Title : Type} (V : Fin n → CakeValuation)
    (B_rem : Chart) (refIdx : Fin n) (remRefVals : List ℝ) (targets : Title → ℝ)
    (boxCur : ChartSeg) (titles : List Title)
    (hB_rem : B_rem.Valid)
    (hboxCur : boxCur.Valid)
    (hremRef : remRefVals = B_rem.segs.map (fun s => (V refIdx).val (Set.Icc s.a s.b)))
    (hne : titles ≠ [])
    (htarg_nn : ∀ l ∈ titles, 0 ≤ targets l)
    (htarg_sum : (titles.map targets).sum = (V refIdx).val (B_rem.restrict boxCur).toSet) :
    RWTree.Spec V
      (fun glist =>
        glist.map Prod.fst = titles ∧
        (∀ p ∈ glist, p.2.Valid ∧ p.2.toSet ⊆ boxCur.toSet) ∧
        (glist.map Prod.snd).Pairwise (fun b₁ b₂ => Disjoint b₁.toSet b₂.toSet) ∧
        (⋃ p ∈ glist, (B_rem.restrict p.2).toSet) = (B_rem.restrict boxCur).toSet ∧
        (∀ p ∈ glist, (V refIdx).val (B_rem.restrict p.2).toSet = targets p.1))
      (3 * titles.length)
      (cutGrantsInOrder B_rem refIdx remRefVals targets boxCur titles) := by
  induction titles generalizing boxCur with
  | nil => exact False.elim (hne rfl)
  | cons l rest ih =>
      cases rest with
      | nil =>
          dsimp only [cutGrantsInOrder, List.length_singleton]
          simp only [List.map_singleton, List.sum_singleton] at htarg_sum
          refine (.pure ?_ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
          refine ⟨rfl, ?_, by simp, by simp, ?_⟩
          · intro p hp
            simp only [List.mem_singleton] at hp
            rw [hp]; exact ⟨hboxCur, Set.Subset.rfl⟩
          · intro p hp
            simp only [List.mem_singleton] at hp
            rw [hp]; exact htarg_sum.symm
      | cons l₂ rest' =>
          dsimp only [cutGrantsInOrder, List.length_cons]
          simp only [List.map_cons, List.sum_cons] at htarg_sum
          have hl_nn : 0 ≤ targets l := htarg_nn l List.mem_cons_self
          have hrest_nn : ∀ l' ∈ l₂ :: rest', 0 ≤ targets l' :=
            fun l' hl' => htarg_nn l' (List.mem_cons_of_mem _ hl')
          have hrest_sum_nn : 0 ≤ ((l₂ :: rest').map targets).sum :=
            List.sum_nonneg (by
              intro x hx
              rcases List.mem_map.mp hx with ⟨l', hl', rfl⟩
              exact hrest_nn l' hl')
          simp only [List.map_cons, List.sum_cons] at hrest_sum_nn
          have hl_le : targets l ≤ (V refIdx).val (B_rem.restrict boxCur).toSet := by linarith
          have hbud : 3 + 3 * (rest'.length + 1) ≤ 3 * (rest'.length + 1 + 1) := by omega
          refine ((cutChartIntervalBoxes_spec V B_rem boxCur refIdx remRefVals (targets l)
            hB_rem hboxCur hremRef hl_nn hl_le).bind ?_).mono_budget hbud
          rintro ⟨boxL, boxR⟩
            ⟨hboxL, hboxR, _, hdisj_LR, _, hsubL, hsubR, _, hr_union, hvalL, hvalR⟩
          dsimp only at hboxL hboxR hdisj_LR hsubL hsubR hr_union hvalL hvalR ⊢
          have hsum_R : ((l₂ :: rest').map targets).sum =
              (V refIdx).val (B_rem.restrict boxR).toSet := by
            simp only [List.map_cons, List.sum_cons]
            linarith
          refine spec_map (ih boxR hboxR (List.cons_ne_nil _ _) hrest_nn hsum_R) ?_
          rintro tail ⟨hmap_t, hsub_t, hpair_t, hunion_t, hval_t⟩
          refine ⟨by simp [hmap_t], ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact ⟨hboxL, hsubL⟩
            · exact ⟨(hsub_t p hmem).1, (hsub_t p hmem).2.trans hsubR⟩
          · simp only [List.map_cons, List.pairwise_cons]
            refine ⟨?_, hpair_t⟩
            intro b' hb'
            rcases List.mem_map.mp hb' with ⟨p, hp, rfl⟩
            exact hdisj_LR.mono_right (hsub_t p hp).2
          · have hcons_u :
                (⋃ p ∈ (l, boxL) :: tail, (B_rem.restrict p.2).toSet) =
                  (B_rem.restrict boxL).toSet ∪ ⋃ p ∈ tail, (B_rem.restrict p.2).toSet := by
              ext y; simp
            rw [hcons_u, hunion_t, hr_union]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact hvalL
            · exact hval_t p hmem

/-- Evaluate all open grants `(i, l) ∈ edgeList` in buyer `i`'s measure, using at most
`2 * edgeList.length` queries. -/
private noncomputable def evalOpenGrantEdges {n : ℕ} {Buyer Title : Type}
    (B_rem : Chart) (buyerIdx : Buyer → Fin n) (remVals : Buyer → List ℝ)
    (boxOf : Title → ChartSeg) :
    List (Buyer × Title) → RWTree n (List ((Buyer × Title) × ℝ))
  | [] => .pure []
  | e :: rest =>
      (evalChartInterval B_rem (boxOf e.2) (buyerIdx e.1) (remVals e.1)).bind fun v_e =>
        (evalOpenGrantEdges B_rem buyerIdx remVals boxOf rest).map fun tail => (e, v_e) :: tail

private lemma evalOpenGrantEdges_spec {n : ℕ} {Buyer Title : Type}
    (V : Fin n → CakeValuation)
    (B_rem : Chart) (buyerIdx : Buyer → Fin n) (remVals : Buyer → List ℝ)
    (boxOf : Title → ChartSeg) (edgeList : List (Buyer × Title))
    (hB_rem : B_rem.Valid)
    (hremVals : ∀ i : Buyer, remVals i = B_rem.segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun L =>
        L.map Prod.fst = edgeList ∧
        ∀ p ∈ L, p.2 = (V (buyerIdx p.1.1)).val (B_rem.restrict (boxOf p.1.2)).toSet)
      (2 * edgeList.length)
      (evalOpenGrantEdges B_rem buyerIdx remVals boxOf edgeList) := by
  induction edgeList with
  | nil =>
      dsimp [evalOpenGrantEdges]
      exact .pure ⟨rfl, by simp⟩
  | cons e rest ih =>
      dsimp only [evalOpenGrantEdges, List.length_cons]
      have hbud : 2 + 2 * rest.length ≤ 2 * (rest.length + 1) := by omega
      refine ((evalChartInterval_spec V B_rem (boxOf e.2) (buyerIdx e.1) (remVals e.1)
        hB_rem (hremVals e.1)).bind ?_).mono_budget hbud
      intro v_e hv_e
      refine spec_map ih ?_
      rintro tail ⟨hmap, hall⟩
      refine ⟨by simp [hmap], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hv_e
      · exact hall p hmem

end PaymentSubroutines

/-- Reference tail fraction `b = min(min(h/40, 1/40), (runRefVal / refBank) / 2)` used in
**Lemma A.3** (lines 1233–1235). -/
noncomputable def paymentRefTailFrac (h runRefVal refBank : ℝ) : ℝ :=
  min (min (h / 40) (1 / 40)) ((runRefVal / refBank) / 2)

/-- Reading tolerance `e = min(τ', 1) * b / 10` used in **Lemma A.3** (line 1235). -/
noncomputable def paymentReadTol (τ' b : ℝ) : ℝ :=
  min τ' 1 * b / 10

/-- `RWTree` subroutine implementing **Lemma A.3 (Paying for closed comparisons)** (`res:A.3`,
p. 24, lines 1223–1242), using `2 * G.numEdges + 11 * k + 5` Robertson–Webb queries (at most one
chart-interval reading per open incidence plus `O(k)` other queries), with optional single-run tail
placement inside `B.restrict box_run` (pass `box_run = ChartSeg.fullCake` when unconstrained). -/
noncomputable def payClosedComparisons {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (buyerIdx : Buyer → Fin n)
    (B : Chart) (bvals : Buyer → List ℝ)
    (G : BipOpenGraph Buyer Title)
    (p : Title → ℝ)
    (i_ref : Buyer)
    (titleOrder : List Title)
    (box_run : ChartSeg)
    (h τ' : ℝ) : RWTree n (PaymentTestOutcome Buyer Title) :=
  let allBuyers : List Buyer := Finset.univ.toList
  let edgeList : List (Buyer × Title) := G.edges.toList
  let bankVal : Buyer → ℝ := fun i => (bvals i).sum
  let refBank : ℝ := bankVal i_ref
  let k_real : ℝ := (Fintype.card Buyer : ℝ)
  (evalChartInterval B box_run (buyerIdx i_ref) (bvals i_ref)).bind fun runRefVal =>
    let b := paymentRefTailFrac h runRefVal refBank
    let e := paymentReadTol τ' b
    let refFrac : Title → ℝ := fun l => p l + (1 - b - ∑ l' : Title, p l') / k_real
    let targets : Title → ℝ := fun l => refFrac l * refBank
    (cutChartIntervalBoxes B box_run (buyerIdx i_ref) (bvals i_ref) (b * refBank)).bind
      fun (box_tail, _) =>
        let box_before : ChartSeg := ⟨0, box_tail.a, false⟩
        let box_after : ChartSeg := ⟨box_tail.b, 1, true⟩
        let B_rem : Chart := ⟨(B.restrict box_before).segs ++ (B.restrict box_after).segs⟩
        let tailChart : Chart := B.restrict box_tail
        (recordRemChartVals B box_before box_after buyerIdx bvals allBuyers).bind fun remValList =>
          let remVals : Buyer → List ℝ := fun i => assocLookup [] i remValList
          (cutGrantsInOrder B_rem (buyerIdx i_ref) (remVals i_ref) targets
            ChartSeg.fullCake titleOrder).bind fun grantBoxes =>
            let boxOf : Title → ChartSeg := fun l => assocLookup ChartSeg.empty l grantBoxes
            (evalBoxForBuyers B box_tail buyerIdx bvals allBuyers).bind fun tailValList =>
              let tailVal : Buyer → ℝ := fun i => assocLookup 0 i tailValList
              (evalOpenGrantEdges B_rem buyerIdx remVals boxOf edgeList).bind fun openValList =>
                let openGrantVal : Buyer → Title → ℝ :=
                  fun i l => assocLookup 0 (i, l) openValList
                match allBuyers.find? (fun i => decide (e < |tailVal i / bankVal i - b|)) with
                | some i_bad =>
                    .pure (.discrepant tailChart tailVal i_ref i_bad)
                | none =>
                    match edgeList.find?
                        (fun il => decide (e < |openGrantVal il.1 il.2 / bankVal il.1 - refFrac il.2|)) with
                    | some (i_bad, l_bad) =>
                        (evalBoxForBuyers B_rem (boxOf l_bad) buyerIdx remVals allBuyers).map
                          fun discValList =>
                            let pieceVal : Buyer → ℝ := fun i => assocLookup 0 i discValList
                            .discrepant (B_rem.restrict (boxOf l_bad)) pieceVal i_ref i_bad
                    | none =>
                        .pure (.verified (fun l => B_rem.restrict (boxOf l))
                          tailChart openGrantVal tailVal)

private lemma nodup_univ_sum_eq {α : Type*} [Fintype α] [DecidableEq α]
    {L : List α} (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) (g : α → ℝ) :
    (L.map g).sum = ∑ x : α, g x := by
  have htoFinset : L.toFinset = Finset.univ := by
    ext x; simp [hall x]
  rw [← List.sum_toFinset g hnd, htoFinset]

/-- **Lemma A.3 (Paying for closed comparisons)** (`res:A.3`, p. 24, lines 1223–1242):
on a recorded positive bank `B`, given title order `titleOrder`, optional single-run constraint
`box_run`, matching `M` supported on the normalized table by `p` (`∑_l p_l ≤ 1/4`) giving designated
open edges slack at least `h > 0`, and next tolerance `τ' > 0`, `payClosedComparisons` uses at most
`2 * G.numEdges + 11 * k + 5` Robertson–Webb queries and returns either:
* `verified grants tail openGrantVal tailVal`, where the grants and tail partition `B` into valid
  `IsCakeBundle` pieces with `tail ⊆ B.restrict box_run`, `tail` positive in every row, updated
  open shortfall `≤ τ' * v_i(tail)` in every row, and designated rival lead `> 30 * v_i(tail)`; OR
* `discrepant piece pieceVal i₁ i₂`, where `piece` is a valid subchart of `B` read in every row
  whose normalized share `v_i(piece) / v_i(B)` has range at least
  `e = min(τ', 1) * b / 10 > 0` across buyers. -/
theorem lemma_A3_pay_closed_comparisons {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation)
    (buyerIdx : Buyer → Fin n)
    (B : Chart) (hB : B.Valid)
    (bvals : Buyer → List ℝ)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (designated : Finset (Buyer × Title))
    (i_ref : Buyer)
    (titleOrder : List Title)
    (box_run : ChartSeg)
    {h τ' : ℝ}
    (hbvals : ∀ i : Buyer, bvals i = B.segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b)))
    (hB_pos : ∀ i : Buyer, 0 < (V (buyerIdx i)).val B.toSet)
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy
      (fun i l => A i l / (V (buyerIdx i)).val B.toSet) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hdesig_sub : designated ⊆ G.edges)
    (hdesig_slack : ∀ i l, (i, l) ∈ designated →
      h ≤ BipOpenGraph.supportSlack
        (fun i' l' => A i' l' / (V (buyerIdx i')).val B.toSet) M p i l)
    (horder_nd : titleOrder.Nodup)
    (horder_all : ∀ l : Title, l ∈ titleOrder)
    (hbox_run : box_run.Valid)
    (hrun_pos : 0 < (V (buyerIdx i_ref)).val (B.restrict box_run).toSet)
    (hh_pos : 0 < h)
    (hτ'_pos : 0 < τ') :
    let runRefVal := (V (buyerIdx i_ref)).val (B.restrict box_run).toSet
    let refBank := (V (buyerIdx i_ref)).val B.toSet
    let b := paymentRefTailFrac h runRefVal refBank
    let e := paymentReadTol τ' b
    0 < b ∧ 0 < e ∧
    RWTree.Spec V
      (fun out =>
        match out with
        | .verified grants tail openGrantVal tailVal =>
            (∀ l : Title, (grants l).Valid ∧ IsCakeBundle (grants l).toSet) ∧
            tail.Valid ∧ IsCakeBundle tail.toSet ∧
            tail.toSet ⊆ (B.restrict box_run).toSet ∧
            Pairwise (fun l₁ l₂ : Title => Disjoint (grants l₁).toSet (grants l₂).toSet) ∧
            (∀ l : Title, Disjoint (grants l).toSet tail.toSet) ∧
            (⋃ l : Title, (grants l).toSet) ∪ tail.toSet = B.toSet ∧
            (∀ i : Buyer, tailVal i = (V (buyerIdx i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges → openGrantVal i l = (V (buyerIdx i)).val (grants l).toSet) ∧
            (∀ i : Buyer, 0 < (V (buyerIdx i)).val tail.toSet) ∧
            -- Open shortfall ≤ τ' * v_i(tail):
            (∀ i l, (i, l) ∈ G.edges →
              (A i l + (V (buyerIdx i)).val (grants l).toSet) -
                (A i (M i) + (V (buyerIdx i)).val (grants (M i)).toSet) ≤
                τ' * (V (buyerIdx i)).val tail.toSet) ∧
            -- Designated rival trails matched title by > 30 * v_i(tail):
            (∀ i l, (i, l) ∈ designated →
              30 * (V (buyerIdx i)).val tail.toSet <
                (A i (M i) + (V (buyerIdx i)).val (grants (M i)).toSet) -
                  (A i l + (V (buyerIdx i)).val (grants l).toSet))
        | .discrepant piece pieceVal i₁ i₂ =>
            piece.Valid ∧ IsCakeBundle piece.toSet ∧
            piece.toSet ⊆ B.toSet ∧
            (∀ i : Buyer, pieceVal i = (V (buyerIdx i)).val piece.toSet) ∧
            e ≤ |pieceVal i₂ / (V (buyerIdx i₂)).val B.toSet -
                 pieceVal i₁ / (V (buyerIdx i₁)).val B.toSet|)
      (2 * G.numEdges + 11 * Fintype.card Buyer + 5)
      (payClosedComparisons buyerIdx B bvals G p i_ref titleOrder box_run h τ') := by
  dsimp only
  have hbank_eq : ∀ i : Buyer, (bvals i).sum = (V (buyerIdx i)).val B.toSet := by
    intro i
    rw [hbvals i, ← hB.val_toSet_Icc (V (buyerIdx i))]
  set runRefVal₀ := (V (buyerIdx i_ref)).val (B.restrict box_run).toSet
  set refBank₀ := (V (buyerIdx i_ref)).val B.toSet
  have hrefBank_pos : 0 < refBank₀ := hB_pos i_ref
  have hrun_le_bank : runRefVal₀ ≤ refBank₀ :=
    (V (buyerIdx i_ref)).val_mono (by rw [B.restrict_toSet]; exact Set.inter_subset_left)
  set b₀ := paymentRefTailFrac h runRefVal₀ refBank₀
  set e₀ := paymentReadTol τ' b₀
  have hb₀_pos : 0 < b₀ := by
    dsimp [b₀, paymentRefTailFrac]
    refine lt_min (lt_min (by positivity) (by norm_num)) ?_
    exact half_pos (div_pos hrun_pos hrefBank_pos)
  have hb₀_le_h40 : b₀ ≤ h / 40 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hb₀_le_1_40 : b₀ ≤ 1 / 40 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hb₀_fit : b₀ * refBank₀ ≤ runRefVal₀ := by
    have h1 : b₀ ≤ (runRefVal₀ / refBank₀) / 2 := min_le_right _ _
    have h2 : b₀ * refBank₀ ≤ ((runRefVal₀ / refBank₀) / 2) * refBank₀ :=
      mul_le_mul_of_nonneg_right h1 hrefBank_pos.le
    have h3 : ((runRefVal₀ / refBank₀) / 2) * refBank₀ = runRefVal₀ / 2 := by
      field_simp [hrefBank_pos.ne']
    linarith [hrun_pos]
  have he₀_pos : 0 < e₀ := by
    dsimp [e₀, paymentReadTol]
    have hmin_pos : 0 < min τ' 1 := lt_min hτ'_pos zero_lt_one
    positivity
  have he₀_le_b10 : e₀ ≤ b₀ / 10 := by
    dsimp [e₀, paymentReadTol]
    have hmin_le1 : min τ' 1 ≤ 1 := min_le_right _ _
    nlinarith [hb₀_pos]
  have he₀_le_τb10 : e₀ ≤ τ' * b₀ / 10 := by
    dsimp [e₀, paymentReadTol]
    have hmin_le : min τ' 1 ≤ τ' := min_le_left _ _
    nlinarith [hb₀_pos]
  refine ⟨hb₀_pos, he₀_pos, ?_⟩
  -- Unfold payClosedComparisons and step through each RWTree bind
  unfold payClosedComparisons
  set allBuyers : List Buyer := Finset.univ.toList
  set edgeList : List (Buyer × Title) := G.edges.toList
  set k := Fintype.card Buyer
  have hallBuyers_len : allBuyers.length = k := Finset.length_toList _
  have hedgeList_len : edgeList.length = G.numEdges := Finset.length_toList _
  have htitleOrder_len : titleOrder.length = k := by
    have hcard_eq : titleOrder.toFinset.card = Fintype.card Title := by
      have : titleOrder.toFinset = Finset.univ := by ext l; simp [horder_all l]
      rw [this, Finset.card_univ]
    rw [List.toFinset_card_of_nodup horder_nd] at hcard_eq
    exact hcard_eq.trans (Fintype.card_congr M).symm
  have hk_pos_nat : 0 < k := Fintype.card_pos_iff.mpr ⟨i_ref⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have htitleOrder_ne : titleOrder ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at htitleOrder_len
    omega
  -- Total budget check: 2 + 3 + 4*k + 3*k + 2*k + 2*|G| + 2*k = 2*|G| + 11*k + 5
  have hbud_top :
      2 + (3 + (4 * allBuyers.length + (3 * titleOrder.length +
        (2 * allBuyers.length + (2 * edgeList.length + 2 * allBuyers.length))))) ≤
        2 * G.numEdges + 11 * k + 5 := by
    rw [hallBuyers_len, hedgeList_len, htitleOrder_len]
    omega
  refine ((evalChartInterval_spec V B box_run (buyerIdx i_ref) (bvals i_ref)
    hB (hbvals i_ref)).bind ?_).mono_budget hbud_top
  intro runRefVal hrun_eq
  have href_eq : (bvals i_ref).sum = refBank₀ := hbank_eq i_ref
  have hb_eq : paymentRefTailFrac h runRefVal (bvals i_ref).sum = b₀ := by
    rw [hrun_eq, href_eq]
  have he_eq : paymentReadTol τ' (paymentRefTailFrac h runRefVal (bvals i_ref).sum) = e₀ := by
    rw [hb_eq]
  -- Step 1: Cut tail of reference value b₀ * refBank₀ from (B, box_run)
  have ht_tail_nn : 0 ≤ paymentRefTailFrac h runRefVal (bvals i_ref).sum * (bvals i_ref).sum := by
    rw [hb_eq, href_eq]; exact mul_nonneg hb₀_pos.le hrefBank_pos.le
  have ht_tail_le :
      paymentRefTailFrac h runRefVal (bvals i_ref).sum * (bvals i_ref).sum ≤
        (V (buyerIdx i_ref)).val (B.restrict box_run).toSet := by
    rw [hb_eq, href_eq]; exact hb₀_fit
  refine (cutChartIntervalBoxes_left_rc_false V B box_run (buyerIdx i_ref) (bvals i_ref)
    (paymentRefTailFrac h runRefVal (bvals i_ref).sum * (bvals i_ref).sum)
    hB hbox_run (hbvals i_ref) ht_tail_nn ht_tail_le).bind ?_
  rintro ⟨box_tail, _⟩ ⟨htail_rc, hbox_tail, _, htail_sub_run, htail_ref_val⟩
  dsimp only at htail_rc hbox_tail htail_sub_run htail_ref_val ⊢
  rw [hb_eq, href_eq] at htail_ref_val
  set box_before : ChartSeg := ⟨0, box_tail.a, false⟩
  set box_after : ChartSeg := ⟨box_tail.b, 1, true⟩
  set B_rem : Chart := ⟨(B.restrict box_before).segs ++ (B.restrict box_after).segs⟩
  set tailChart : Chart := B.restrict box_tail
  -- Validate B_rem and check that B_rem and tailChart partition B
  have hbox_before_val : box_before.Valid :=
    ⟨le_rfl, hbox_tail.1, hbox_tail.2.1.trans hbox_tail.2.2⟩
  have hbox_after_val : box_after.Valid :=
    ⟨hbox_tail.1.trans hbox_tail.2.1, hbox_tail.2.2, le_rfl⟩
  have hprec_ba : ChartSeg.Precedes box_before box_after := by
    dsimp [ChartSeg.Precedes, box_before, box_after]
    rcases eq_or_lt_of_le hbox_tail.2.1 with heq | hlt
    · exact Or.inr ⟨heq, rfl⟩
    · exact Or.inl hlt
  have hB_rem_valid : B_rem.Valid := by
    refine Chart.Valid.append (B.restrict_valid hB box_before) (B.restrict_valid hB box_after) ?_
    intro s₁ hs₁ s₂ hs₂
    rcases List.mem_filterMap.mp hs₁ with ⟨u₁, _, hopt₁⟩
    rcases List.mem_filterMap.mp hs₂ with ⟨u₂, _, hopt₂⟩
    rcases (ChartSeg.interOpt_some_iff.mp hopt₁) with ⟨hcond₁, rfl⟩
    rcases (ChartSeg.interOpt_some_iff.mp hopt₂) with ⟨_, rfl⟩
    have hle_b₁ : min u₁.b box_before.b ≤ box_before.b := min_le_right _ _
    have hge_a₂ : box_after.a ≤ max u₂.a box_after.a := le_max_right _ _
    have hrc_b₁ : min u₁.b box_before.b = box_before.b →
        u₁.interRC box_before = true → false = true := by
      intro heq hrc_t
      unfold ChartSeg.interRC at hrc_t
      rw [heq] at hrc_t
      simp [box_before] at hrc_t
    exact (hprec_ba.mono_left hle_b₁ hrc_b₁).mono_right hge_a₂
  have htail_eq_ico : box_tail.toSet = Set.Ico box_tail.a box_tail.b := by
    simp [ChartSeg.toSet, htail_rc]
  have hthree_union :
      (box_before.toSet ∪ box_after.toSet) ∪ box_tail.toSet = Cake := by
    have h1 : box_before.toSet ∪ box_tail.toSet = Set.Ico 0 box_tail.b := by
      rw [htail_eq_ico]
      simp only [box_before, ChartSeg.toSet, Bool.false_eq_true, ↓reduceIte]
      exact Set.Ico_union_Ico_eq_Ico hbox_tail.1 hbox_tail.2.1
    have h2 : Set.Ico 0 box_tail.b ∪ box_after.toSet = Cake := by
      simp only [box_after, ChartSeg.toSet, ↓reduceIte, Cake]
      exact Set.Ico_union_Icc_eq_Icc (hbox_tail.1.trans hbox_tail.2.1) hbox_tail.2.2
    rw [Set.union_right_comm, h1, h2]
  have hdisj_ba_tail : Disjoint (box_before.toSet ∪ box_after.toSet) box_tail.toSet := by
    rw [Set.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy₁ hy₂
      simp only [box_before, ChartSeg.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hy₁
      rw [htail_eq_ico, Set.mem_Ico] at hy₂
      linarith
    · rw [Set.disjoint_left]
      intro y hy₁ hy₂
      simp only [box_after, ChartSeg.toSet, ↓reduceIte, Set.mem_Icc] at hy₁
      rw [htail_eq_ico, Set.mem_Ico] at hy₂
      linarith
  have hB_rem_toSet : B_rem.toSet = B.toSet ∩ (box_before.toSet ∪ box_after.toSet) := by
    dsimp [B_rem]
    rw [Chart.toSet_append, B.restrict_union]
  have hdisj_rem_tail : Disjoint B_rem.toSet tailChart.toSet := by
    rw [hB_rem_toSet, B.restrict_toSet]
    exact hdisj_ba_tail.mono Set.inter_subset_right Set.inter_subset_right
  have hunion_rem_tail : B_rem.toSet ∪ tailChart.toSet = B.toSet := by
    rw [hB_rem_toSet, B.restrict_toSet, ← Set.inter_union_distrib_left,
      hthree_union, Set.inter_eq_left.mpr hB.subset_cake]
  have hB_rem_ref_val : (V (buyerIdx i_ref)).val B_rem.toSet = (1 - b₀) * refBank₀ := by
    have hsum : refBank₀ =
        (V (buyerIdx i_ref)).val B_rem.toSet + (V (buyerIdx i_ref)).val tailChart.toSet := by
      dsimp [refBank₀]
      rw [← hunion_rem_tail,
        (V (buyerIdx i_ref)).val_union_disjoint hdisj_rem_tail (Chart.measurableSet_toSet _)]
    linarith [htail_ref_val]
  -- Step 2: Record B_rem segment values for all buyers
  refine (recordRemChartVals_spec V B box_before box_after buyerIdx bvals allBuyers
    hB hB_rem_valid hbvals).bind ?_
  rintro remValList ⟨hrem_map, hrem_all⟩
  let remVals : Buyer → List ℝ := fun i => assocLookup [] i remValList
  have hremVals_eq : ∀ i : Buyer,
      remVals i = B_rem.segs.map (fun s => (V (buyerIdx i)).val (Set.Icc s.a s.b)) := by
    intro i
    have himem : i ∈ remValList.map Prod.fst := by
      rw [hrem_map]; exact Finset.mem_toList.mpr (Finset.mem_univ i)
    exact assocLookup_eq_of_forall []
      (fun i' => B_rem.segs.map (fun s => (V (buyerIdx i')).val (Set.Icc s.a s.b)))
      i hrem_all himem
  -- Step 3: Cut k grants in titleOrder along B_rem
  set refFrac₀ : Title → ℝ := fun l => p l + (1 - b₀ - ∑ l' : Title, p l') / (k : ℝ)
  set targets₀ : Title → ℝ := fun l => refFrac₀ l * refBank₀
  have hrefFrac_eq :
      (fun l => p l + (1 - paymentRefTailFrac h runRefVal (bvals i_ref).sum -
        ∑ l' : Title, p l') / (k : ℝ)) = refFrac₀ := by
    ext l; rw [hb_eq]
  have htargets_eq :
      (fun l => (p l + (1 - paymentRefTailFrac h runRefVal (bvals i_ref).sum -
        ∑ l' : Title, p l') / (k : ℝ)) * (bvals i_ref).sum) = targets₀ := by
    ext l; rw [hb_eq, href_eq]
  have htarg_nn : ∀ l ∈ titleOrder, 0 ≤ targets₀ l := by
    intro l _
    have hpl : 0 ≤ p l := hp_supp.1 l
    have hrem_pos : 0 ≤ 1 - b₀ - ∑ l' : Title, p l' := by linarith
    dsimp [targets₀, refFrac₀]
    exact mul_nonneg (add_nonneg hpl (div_nonneg hrem_pos hk_pos.le)) hrefBank_pos.le
  have htarg_sum :
      (titleOrder.map targets₀).sum =
        (V (buyerIdx i_ref)).val (B_rem.restrict ChartSeg.fullCake).toSet := by
    rw [B_rem.restrict_fullCake hB_rem_valid, hB_rem_ref_val,
      nodup_univ_sum_eq horder_nd horder_all targets₀]
    dsimp [targets₀, refFrac₀]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hkT : (Fintype.card Title : ℝ) = (k : ℝ) := by
      exact_mod_cast (Fintype.card_congr M).symm
    rw [hkT, mul_div_cancel₀ _ hk_pos.ne']
    ring
  rw [htargets_eq]
  refine (cutGrantsInOrder_spec V B_rem (buyerIdx i_ref) (remVals i_ref) targets₀
    ChartSeg.fullCake titleOrder hB_rem_valid ChartSeg.fullCake_valid (hremVals_eq i_ref)
    htitleOrder_ne htarg_nn htarg_sum).bind ?_
  rintro grantBoxes ⟨hg_map, hg_valid_sub, hg_disj_list, hg_union, hg_ref_val⟩
  let boxOf : Title → ChartSeg := fun l => assocLookup ChartSeg.empty l grantBoxes
  have hg_nd : (grantBoxes.map Prod.fst).Nodup := by rw [hg_map]; exact horder_nd
  have hboxOf_mem : ∀ l : Title, (l, boxOf l) ∈ grantBoxes := fun l =>
    assocLookup_mem ChartSeg.empty l (by rw [hg_map]; exact horder_all l)
  have hboxOf_valid : ∀ l : Title, (boxOf l).Valid := fun l =>
    (hg_valid_sub (l, boxOf l) (hboxOf_mem l)).1
  have hboxOf_ref_val : ∀ l : Title,
      (V (buyerIdx i_ref)).val (B_rem.restrict (boxOf l)).toSet = targets₀ l := fun l =>
    hg_ref_val (l, boxOf l) (hboxOf_mem l)
  have hboxOf_disj : Pairwise (fun l₁ l₂ : Title =>
      Disjoint (B_rem.restrict (boxOf l₁)).toSet (B_rem.restrict (boxOf l₂)).toSet) := by
    intro l₁ l₂ hne
    exact B_rem.restrict_disjoint
      (pairwise_snd_of_nodup_fst hg_nd hg_disj_list hne
        (hboxOf_mem l₁) (hboxOf_mem l₂) (fun _ _ hd => hd.symm))
  have hboxOf_union : (⋃ l : Title, (B_rem.restrict (boxOf l)).toSet) = B_rem.toSet := by
    have h1 : (⋃ l : Title, (B_rem.restrict (boxOf l)).toSet) =
        ⋃ p ∈ grantBoxes, (B_rem.restrict p.2).toSet := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨l, hy⟩
        exact ⟨(l, boxOf l), hboxOf_mem l, hy⟩
      · rintro ⟨⟨l, bx⟩, hp_mem, hy⟩
        have hbx : boxOf l = bx := assocLookup_eq_of_nodup ChartSeg.empty hg_nd hp_mem
        exact ⟨l, hbx.symm ▸ hy⟩
    rw [h1, hg_union, B_rem.restrict_fullCake hB_rem_valid]
  -- Step 4: All buyers read tailChart = B.restrict box_tail
  refine (evalBoxForBuyers_spec V B box_tail buyerIdx bvals allBuyers hB hbvals).bind ?_
  rintro tailValList ⟨htv_map, htv_all⟩
  let tailVal : Buyer → ℝ := fun i => assocLookup 0 i tailValList
  have htailVal_eq : ∀ i : Buyer, tailVal i = (V (buyerIdx i)).val tailChart.toSet := by
    intro i
    have himem : i ∈ tailValList.map Prod.fst := by
      rw [htv_map]; exact Finset.mem_toList.mpr (Finset.mem_univ i)
    exact assocLookup_eq_of_forall 0
      (fun i' => (V (buyerIdx i')).val tailChart.toSet) i htv_all himem
  -- Step 5: Open grant readings
  refine (evalOpenGrantEdges_spec V B_rem buyerIdx remVals boxOf edgeList
    hB_rem_valid hremVals_eq).bind ?_
  rintro openValList ⟨hov_map, hov_all⟩
  let openGrantVal : Buyer → Title → ℝ := fun i l => assocLookup 0 (i, l) openValList
  have hopenGrantVal_eq : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
      openGrantVal i l = (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet := by
    intro i l he
    have hemem : (i, l) ∈ openValList.map Prod.fst := by
      rw [hov_map]; exact Finset.mem_toList.mpr he
    exact assocLookup_eq_of_forall 0
      (fun il : Buyer × Title => (V (buyerIdx il.1)).val (B_rem.restrict (boxOf il.2)).toSet)
      (i, l) hov_all hemem
  -- Step 6: Test tail readings and open grant readings
  cases hfind_tail :
      allBuyers.find? (fun i =>
        decide (paymentReadTol τ' (paymentRefTailFrac h runRefVal (bvals i_ref).sum) <
          |tailVal i / (bvals i).sum - paymentRefTailFrac h runRefVal (bvals i_ref).sum|)) with
  | some i_bad =>
      refine .pure ?_
      have hpred := List.find?_some hfind_tail
      rw [decide_eq_true_iff, he_eq, hb_eq, hbank_eq i_bad] at hpred
      have href_share : tailVal i_ref / (V (buyerIdx i_ref)).val B.toSet = b₀ := by
        rw [htailVal_eq i_ref, htail_ref_val]
        dsimp [refBank₀]
        exact mul_div_cancel_right₀ b₀ hrefBank_pos.ne'
      have htail_v : tailChart.Valid := B.restrict_valid hB box_tail
      have htail_sub_B : tailChart.toSet ⊆ B.toSet := by
        rw [B.restrict_toSet]; exact Set.inter_subset_left
      refine ⟨htail_v, htail_v.isCakeBundle, htail_sub_B, htailVal_eq, ?_⟩
      rw [href_share]
      exact hpred.le
  | none =>
      have htail_pass : ∀ i : Buyer,
          |(V (buyerIdx i)).val tailChart.toSet / (V (buyerIdx i)).val B.toSet - b₀| ≤ e₀ := by
        intro i
        have himem : i ∈ allBuyers := Finset.mem_toList.mpr (Finset.mem_univ i)
        have hfalse := (List.find?_eq_none.mp hfind_tail) i himem
        rw [decide_eq_true_iff, not_lt, he_eq, hb_eq, hbank_eq i, htailVal_eq i] at hfalse
        exact hfalse
      cases hfind_edge :
          edgeList.find? (fun il =>
            decide (paymentReadTol τ' (paymentRefTailFrac h runRefVal (bvals i_ref).sum) <
              |openGrantVal il.1 il.2 / (bvals il.1).sum -
                (p il.2 + (1 - paymentRefTailFrac h runRefVal (bvals i_ref).sum -
                  ∑ l' : Title, p l') / (k : ℝ))|)) with
      | some il_bad =>
          rcases il_bad with ⟨i_bad, l_bad⟩
          dsimp only
          have hpred := List.find?_some hfind_edge
          have he_bad_mem : (i_bad, l_bad) ∈ G.edges :=
            Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind_edge)
          rw [decide_eq_true_iff, he_eq, hb_eq, hbank_eq i_bad,
            hopenGrantVal_eq i_bad l_bad he_bad_mem] at hpred
          refine spec_map (evalBoxForBuyers_spec V B_rem (boxOf l_bad) buyerIdx remVals
            allBuyers hB_rem_valid hremVals_eq) ?_
          rintro discValList ⟨hdv_map, hdv_all⟩
          let pieceVal : Buyer → ℝ := fun i => assocLookup 0 i discValList
          have hpieceVal_eq : ∀ i : Buyer,
              pieceVal i = (V (buyerIdx i)).val (B_rem.restrict (boxOf l_bad)).toSet := by
            intro i
            have himem : i ∈ discValList.map Prod.fst := by
              rw [hdv_map]; exact Finset.mem_toList.mpr (Finset.mem_univ i)
            exact assocLookup_eq_of_forall 0
              (fun i' => (V (buyerIdx i')).val (B_rem.restrict (boxOf l_bad)).toSet)
              i hdv_all himem
          have hpiece_v : (B_rem.restrict (boxOf l_bad)).Valid :=
            B_rem.restrict_valid hB_rem_valid (boxOf l_bad)
          have hpiece_sub_B : (B_rem.restrict (boxOf l_bad)).toSet ⊆ B.toSet := by
            intro y hy
            rw [B_rem.restrict_toSet] at hy
            rw [hB_rem_toSet] at hy
            exact hy.1.1
          have href_share : pieceVal i_ref / (V (buyerIdx i_ref)).val B.toSet = refFrac₀ l_bad := by
            rw [hpieceVal_eq i_ref, hboxOf_ref_val l_bad]
            dsimp [targets₀, refBank₀]
            exact mul_div_cancel_right₀ (refFrac₀ l_bad) hrefBank_pos.ne'
          refine ⟨hpiece_v, hpiece_v.isCakeBundle, hpiece_sub_B, hpieceVal_eq, ?_⟩
          change e₀ ≤ |pieceVal i_bad / (V (buyerIdx i_bad)).val B.toSet -
                       pieceVal i_ref / (V (buyerIdx i_ref)).val B.toSet|
          rw [href_share, hpieceVal_eq i_bad]
          exact hpred.le
      | none =>
          -- All tail readings and all open grant readings passed!
          refine .pure ?_
          have hedge_pass : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
              |(V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet /
                (V (buyerIdx i)).val B.toSet - refFrac₀ l| ≤ e₀ := by
            intro i l he
            have hemem : (i, l) ∈ edgeList := Finset.mem_toList.mpr he
            have hfalse := (List.find?_eq_none.mp hfind_edge) (i, l) hemem
            dsimp only at hfalse
            rw [decide_eq_true_iff, not_lt, he_eq, hb_eq, hbank_eq i,
              hopenGrantVal_eq i l he] at hfalse
            exact hfalse
          have htail_bounds : ∀ i : Buyer,
              (b₀ - e₀) * (V (buyerIdx i)).val B.toSet ≤ (V (buyerIdx i)).val tailChart.toSet ∧
              (V (buyerIdx i)).val tailChart.toSet ≤ (b₀ + e₀) * (V (buyerIdx i)).val B.toSet := by
            intro i
            have hBi := hB_pos i
            rcases abs_le.mp (htail_pass i) with ⟨hlo, hhi⟩
            constructor
            · exact (le_div_iff₀ hBi).mp (by linarith)
            · exact (div_le_iff₀ hBi).mp (by linarith)
          have hgrant_bounds : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
              (refFrac₀ l - e₀) * (V (buyerIdx i)).val B.toSet ≤
                (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet ∧
              (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet ≤
                (refFrac₀ l + e₀) * (V (buyerIdx i)).val B.toSet := by
            intro i l he
            have hBi := hB_pos i
            rcases abs_le.mp (hedge_pass i l he) with ⟨hlo, hhi⟩
            constructor
            · exact (le_div_iff₀ hBi).mp (by linarith)
            · exact (div_le_iff₀ hBi).mp (by linarith)
          have hgrants_valid : ∀ l : Title,
              (B_rem.restrict (boxOf l)).Valid ∧
              IsCakeBundle (B_rem.restrict (boxOf l)).toSet := fun l =>
            let hv := B_rem.restrict_valid hB_rem_valid (boxOf l)
            ⟨hv, hv.isCakeBundle⟩
          have htail_v : tailChart.Valid := B.restrict_valid hB box_tail
          refine ⟨hgrants_valid, htail_v, htail_v.isCakeBundle,
            B.restrict_subset_of_subset htail_sub_run,
            hboxOf_disj,
            fun l => hdisj_rem_tail.mono_left (by rw [B_rem.restrict_toSet]; exact Set.inter_subset_left),
            by rw [hboxOf_union, hunion_rem_tail],
            htailVal_eq, hopenGrantVal_eq, ?_, ?_, ?_⟩
          · -- Positive tail in every row: b₀ - e₀ ≥ 9/10 * b₀ > 0
            intro i
            have hbe_pos : 0 < b₀ - e₀ := by linarith [he₀_le_b10, hb₀_pos]
            exact (mul_pos hbe_pos (hB_pos i)).trans_le (htail_bounds i).1
          · -- Open shortfall ≤ τ' * v_i(tail)
            intro i l he
            have hBi := hB_pos i
            have he_Mi : (i, M i) ∈ G.edges := hM i
            have hsupp_il := hp_supp.2 i l he
            have hsupp_unnorm :
                A i l + p l * (V (buyerIdx i)).val B.toSet ≤
                  A i (M i) + p (M i) * (V (buyerIdx i)).val B.toSet := by
              have hmul := mul_le_mul_of_nonneg_right hsupp_il hBi.le
              rwa [add_mul, add_mul, div_mul_cancel₀ _ hBi.ne', div_mul_cancel₀ _ hBi.ne'] at hmul
            have hgl_hi := (hgrant_bounds i l he).2
            have hgMi_lo := (hgrant_bounds i (M i) he_Mi).1
            have href_diff : refFrac₀ (M i) - refFrac₀ l = p (M i) - p l := by
              dsimp [refFrac₀]; ring
            have hshort_2e :
                (A i l + (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet) -
                  (A i (M i) + (V (buyerIdx i)).val (B_rem.restrict (boxOf (M i))).toSet) ≤
                  (2 * e₀) * (V (buyerIdx i)).val B.toSet := by
              have hcoef_eq :
                  (refFrac₀ l + e₀) * (V (buyerIdx i)).val B.toSet -
                    (refFrac₀ (M i) - e₀) * (V (buyerIdx i)).val B.toSet =
                    (p l - p (M i)) * (V (buyerIdx i)).val B.toSet +
                      (2 * e₀) * (V (buyerIdx i)).val B.toSet := by
                have hc : refFrac₀ l - refFrac₀ (M i) = p l - p (M i) := by linarith [href_diff]
                calc
                  (refFrac₀ l + e₀) * (V (buyerIdx i)).val B.toSet -
                      (refFrac₀ (M i) - e₀) * (V (buyerIdx i)).val B.toSet
                      = (refFrac₀ l - refFrac₀ (M i) + 2 * e₀) * (V (buyerIdx i)).val B.toSet := by
                        ring
                  _ = (p l - p (M i) + 2 * e₀) * (V (buyerIdx i)).val B.toSet := by rw [hc]
                  _ = (p l - p (M i)) * (V (buyerIdx i)).val B.toSet +
                        (2 * e₀) * (V (buyerIdx i)).val B.toSet := by ring
              have hsupp' :
                  A i l - A i (M i) ≤
                    (p (M i) - p l) * (V (buyerIdx i)).val B.toSet := by
                linarith [hsupp_unnorm]
              linarith [hgl_hi, hgMi_lo, hcoef_eq, hsupp']
            have h2e_le_τ : 2 * e₀ ≤ τ' * (b₀ - e₀) := by
              have hbe : (9 / 10) * b₀ ≤ b₀ - e₀ := by linarith [he₀_le_b10]
              have hτbe : τ' * ((9 / 10) * b₀) ≤ τ' * (b₀ - e₀) :=
                mul_le_mul_of_nonneg_left hbe hτ'_pos.le
              linarith [he₀_le_τb10]
            calc
              (A i l + (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet) -
                  (A i (M i) + (V (buyerIdx i)).val (B_rem.restrict (boxOf (M i))).toSet)
                  ≤ (2 * e₀) * (V (buyerIdx i)).val B.toSet := hshort_2e
              _ ≤ (τ' * (b₀ - e₀)) * (V (buyerIdx i)).val B.toSet :=
                mul_le_mul_of_nonneg_right h2e_le_τ hBi.le
              _ = τ' * ((b₀ - e₀) * (V (buyerIdx i)).val B.toSet) := by ring
              _ ≤ τ' * (V (buyerIdx i)).val tailChart.toSet :=
                mul_le_mul_of_nonneg_left (htail_bounds i).1 hτ'_pos.le
          · -- Designated rival trails matched title by > 30 * v_i(tail)
            intro i l hdesig
            have he : (i, l) ∈ G.edges := hdesig_sub hdesig
            have hBi := hB_pos i
            have he_Mi : (i, M i) ∈ G.edges := hM i
            have hslack := hdesig_slack i l hdesig
            unfold BipOpenGraph.supportSlack at hslack
            have hslack_unnorm :
                h * (V (buyerIdx i)).val B.toSet ≤
                  (A i (M i) + p (M i) * (V (buyerIdx i)).val B.toSet) -
                    (A i l + p l * (V (buyerIdx i)).val B.toSet) := by
              have hmul := mul_le_mul_of_nonneg_right hslack hBi.le
              rwa [sub_mul, add_mul, add_mul, div_mul_cancel₀ _ hBi.ne',
                div_mul_cancel₀ _ hBi.ne'] at hmul
            have hgl_hi := (hgrant_bounds i l he).2
            have hgMi_lo := (hgrant_bounds i (M i) he_Mi).1
            have href_diff : refFrac₀ (M i) - refFrac₀ l = p (M i) - p l := by
              dsimp [refFrac₀]; ring
            have hlead_h2e :
                (h - 2 * e₀) * (V (buyerIdx i)).val B.toSet ≤
                  (A i (M i) + (V (buyerIdx i)).val (B_rem.restrict (boxOf (M i))).toSet) -
                    (A i l + (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet) := by
              have hcoef_eq :
                  (refFrac₀ (M i) - e₀) * (V (buyerIdx i)).val B.toSet -
                    (refFrac₀ l + e₀) * (V (buyerIdx i)).val B.toSet =
                    (p (M i) - p l) * (V (buyerIdx i)).val B.toSet -
                      (2 * e₀) * (V (buyerIdx i)).val B.toSet := by
                calc
                  (refFrac₀ (M i) - e₀) * (V (buyerIdx i)).val B.toSet -
                      (refFrac₀ l + e₀) * (V (buyerIdx i)).val B.toSet
                      = (refFrac₀ (M i) - refFrac₀ l - 2 * e₀) * (V (buyerIdx i)).val B.toSet := by
                        ring
                  _ = (p (M i) - p l - 2 * e₀) * (V (buyerIdx i)).val B.toSet := by rw [href_diff]
                  _ = (p (M i) - p l) * (V (buyerIdx i)).val B.toSet -
                        (2 * e₀) * (V (buyerIdx i)).val B.toSet := by ring
              have hslack' :
                  h * (V (buyerIdx i)).val B.toSet -
                    (p (M i) - p l) * (V (buyerIdx i)).val B.toSet ≤
                    A i (M i) - A i l := by
                linarith [hslack_unnorm]
              have hsub_h :
                  (h - 2 * e₀) * (V (buyerIdx i)).val B.toSet =
                    h * (V (buyerIdx i)).val B.toSet -
                      (2 * e₀) * (V (buyerIdx i)).val B.toSet := by ring
              linarith [hgl_hi, hgMi_lo, hcoef_eq, hslack', hsub_h]
            have h30_lt : 30 * (b₀ + e₀) < h - 2 * e₀ := by
              linarith [hb₀_le_h40, he₀_le_b10, hb₀_pos]
            calc
              30 * (V (buyerIdx i)).val tailChart.toSet
                  ≤ 30 * ((b₀ + e₀) * (V (buyerIdx i)).val B.toSet) :=
                mul_le_mul_of_nonneg_left (htail_bounds i).2 (by norm_num)
              _ = (30 * (b₀ + e₀)) * (V (buyerIdx i)).val B.toSet := by ring
              _ < (h - 2 * e₀) * (V (buyerIdx i)).val B.toSet :=
                mul_lt_mul_of_pos_right h30_lt hBi
              _ ≤ (A i (M i) + (V (buyerIdx i)).val (B_rem.restrict (boxOf (M i))).toSet) -
                    (A i l + (V (buyerIdx i)).val (B_rem.restrict (boxOf l)).toSet) :=
                hlead_h2e

/-! ## Section 5: Appendix A.3 — Lemma A.4 (Two Interval Tests) and Calibration Window Checks -/

/-! ### Part (1) of Lemma A.4: Equal-Reference Disjoint Intervals from Lists `L, R` -/

section IntervalListTestHelpers

/-- Evaluate a list of chart-interval boxes on `W` in both `μ = V i_μ` and `v = V i_v`, using at
most `4 * boxes.length` queries. -/
noncomputable def evalBoxListDual {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) :
    List ChartSeg → RWTree n (List (ChartSeg × ℝ × ℝ))
  | [] => .pure []
  | b :: bs =>
      (evalChartInterval W b i_μ wvals_μ).bind fun m_b =>
        (evalChartInterval W b i_v wvals_v).bind fun v_b =>
          (evalBoxListDual W i_μ i_v wvals_μ wvals_v bs).map fun rest =>
            (b, m_b, v_b) :: rest

lemma evalBoxListDual_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ) (boxes : List ChartSeg)
    (hW : W.Valid)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hboxes : ∀ b ∈ boxes, b.Valid) :
    RWTree.Spec V
      (fun L =>
        L.length = boxes.length ∧
        (∀ x ∈ L, x.1.Valid ∧ (∃ b₀ ∈ boxes, x.1.toSet ⊆ b₀.toSet) ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet) ∧
        (L.map (fun x => x.2.1)).sum =
          (boxes.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum ∧
        (L.map (fun x => x.2.2)).sum =
          (boxes.map (fun b => (V i_v).val (W.restrict b).toSet)).sum)
      (4 * boxes.length)
      (evalBoxListDual W i_μ i_v wvals_μ wvals_v boxes) := by
  induction boxes with
  | nil =>
      dsimp [evalBoxListDual]
      exact .pure ⟨rfl, by simp, rfl, rfl⟩
  | cons b bs ih =>
      dsimp only [evalBoxListDual, List.length_cons]
      have hb_val : b.Valid := hboxes b List.mem_cons_self
      have hbs_val : ∀ b' ∈ bs, b'.Valid := fun b' hb' => hboxes b' (List.mem_cons_of_mem _ hb')
      have hbud : 2 + (2 + 4 * bs.length) ≤ 4 * (bs.length + 1) := by omega
      refine ((evalChartInterval_spec V W b i_μ wvals_μ hW hw_μ).bind ?_).mono_budget hbud
      intro m_b hm_b
      refine (evalChartInterval_spec V W b i_v wvals_v hW hw_v).bind ?_
      intro v_b hv_b
      refine spec_map (ih hbs_val) ?_
      rintro rest ⟨hlen, hall, hsum_μ, hsum_v⟩
      refine ⟨by simp [hlen], ?_, by simp [hm_b, hsum_μ], by simp [hv_b, hsum_v]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨hb_val, ⟨b, List.mem_cons_self, Set.Subset.rfl⟩, hm_b, hv_b⟩
      · rcases hall x hmem with ⟨hxv, ⟨b₀, hb₀, hsub⟩, hxμ, hxv_eq⟩
        exact ⟨hxv, ⟨b₀, List.mem_cons_of_mem _ hb₀, hsub⟩, hxμ, hxv_eq⟩

/-- Trim a list of strictly `μ`-positive evaluated boxes on `W` to total `μ`-mass `target`, using
at most `5` queries (`≤ 3` to cut the straddling box in `μ`, `≤ 2` to read its prefix in `v`). -/
noncomputable def trimPosBoxList {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) :
    List (ChartSeg × ℝ × ℝ) → ℝ → RWTree n (List (ChartSeg × ℝ × ℝ))
  | [], _ => .pure []
  | (b, m_b, v_b) :: rest, target =>
      if target ≤ 0 then
        .pure []
      else if target < m_b then
        (cutChartIntervalBoxes W b i_μ wvals_μ target).bind fun (bL, _) =>
          (evalChartInterval W bL i_v wvals_v).map fun v_bL =>
            [(bL, target, v_bL)]
      else if target ≤ m_b then
        .pure [(b, m_b, v_b)]
      else
        (trimPosBoxList W i_μ i_v wvals_μ wvals_v rest (target - m_b)).map fun tail =>
          (b, m_b, v_b) :: tail

lemma trimPosBoxList_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (origBoxes : List ChartSeg)
    (L_pos : List (ChartSeg × ℝ × ℝ)) (target : ℝ)
    (hW : W.Valid)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hall : ∀ x ∈ L_pos, x.1.Valid ∧ (∃ b₀ ∈ origBoxes, x.1.toSet ⊆ b₀.toSet) ∧
      0 < x.2.1 ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet)
    (ht0 : 0 ≤ target)
    (ht1 : target ≤ (L_pos.map (fun x => x.2.1)).sum) :
    RWTree.Spec V
      (fun L_trim =>
        L_trim.length ≤ L_pos.length ∧
        (∀ x ∈ L_trim, x.1.Valid ∧ (∃ b₀ ∈ origBoxes, x.1.toSet ⊆ b₀.toSet) ∧
          0 < x.2.1 ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet) ∧
        (L_trim.map (fun x => x.2.1)).sum = target ∧
        (L_trim.map (fun x => x.2.2)).sum ≤ (L_pos.map (fun x => x.2.2)).sum)
      5
      (trimPosBoxList W i_μ i_v wvals_μ wvals_v L_pos target) := by
  -- Helper: v-sum of any valid evaluated tail is ≥ 0
  have vsum_nonneg : ∀ (xs : List (ChartSeg × ℝ × ℝ)),
      (∀ x ∈ xs, x.2.2 = (V i_v).val (W.restrict x.1).toSet) →
      0 ≤ (xs.map (fun x => x.2.2)).sum := by
    intro xs hxs
    refine List.sum_nonneg ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [hxs x hx]
    exact (V i_v).val_nonneg _
  induction L_pos generalizing target with
  | nil =>
      simp only [List.map_nil, List.sum_nil] at ht1
      have ht_eq : target = 0 := le_antisymm ht1 ht0
      dsimp [trimPosBoxList]
      exact .pure ⟨le_rfl, by simp, ht_eq.symm, le_rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨b, m_b, v_b⟩
      have hhd := hall (b, m_b, v_b) List.mem_cons_self
      rcases hhd with ⟨hb_val, hb_sub, hm_pos, hm_eq, hv_eq⟩
      dsimp only at hb_val hb_sub hm_pos hm_eq hv_eq
      have hrest : ∀ x ∈ rest, x.1.Valid ∧ (∃ b₀ ∈ origBoxes, x.1.toSet ⊆ b₀.toSet) ∧
          0 < x.2.1 ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrest_vnn : 0 ≤ (rest.map (fun x => x.2.2)).sum :=
        vsum_nonneg rest fun x hx => (hrest x hx).2.2.2.2
      simp only [List.map_cons, List.sum_cons] at ht1 ⊢
      dsimp [trimPosBoxList]
      split_ifs with hle0 hlt hlem
      · have ht_eq : target = 0 := le_antisymm hle0 ht0
        have hvb_nn : 0 ≤ v_b := hv_eq ▸ (V i_v).val_nonneg _
        exact .pure ⟨Nat.zero_le _, by simp, ht_eq.symm, by simp; linarith⟩
      · have ht_pos : 0 < target := lt_of_not_ge hle0
        have ht_le_b : target ≤ (V i_μ).val (W.restrict b).toSet := hm_eq ▸ hlt.le
        change RWTree.Spec V _ (3 + 2) _
        refine (cutChartIntervalBoxes_spec V W b i_μ wvals_μ target
          hW hb_val hw_μ ht0 ht_le_b).bind ?_
        rintro ⟨bL, _⟩ ⟨hbL_val, _, _, _, _, hbL_sub, _, _, _, hbL_μ, _⟩
        dsimp only at hbL_val hbL_sub hbL_μ ⊢
        refine spec_map (evalChartInterval_spec V W bL i_v wvals_v hW hw_v) ?_
        intro v_bL hv_bL
        have hv_bL_le : v_bL ≤ v_b := by
          rw [hv_bL, hv_eq]
          exact (V i_v).val_mono (W.restrict_subset_of_subset hbL_sub)
        refine ⟨by simp, ?_, by simp, by simp; linarith⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        rw [hx]
        rcases hb_sub with ⟨b₀, hb₀, hsub₀⟩
        exact ⟨hbL_val, ⟨b₀, hb₀, hbL_sub.trans hsub₀⟩, ht_pos, hbL_μ.symm, hv_bL⟩
      · have ht_eq : target = m_b := le_antisymm hlem (le_of_not_gt hlt)
        refine .pure ⟨by simp, ?_, by simp [ht_eq], by simp; linarith⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        rw [hx]
        exact ⟨hb_val, hb_sub, hm_pos, hm_eq, hv_eq⟩
      · have hgt : m_b < target := lt_of_not_ge hlem
        have ht'_nn : 0 ≤ target - m_b := sub_nonneg.mpr hgt.le
        have ht'_le : target - m_b ≤ (rest.map (fun x => x.2.1)).sum := by linarith
        refine spec_map (ih (target - m_b) hrest ht'_nn ht'_le) ?_
        rintro tail ⟨hlen_t, hall_t, hsum_μ_t, hsum_v_t⟩
        refine ⟨Nat.succ_le_succ hlen_t, ?_, by simp [hsum_μ_t], by simp; linarith⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hb_val, hb_sub, hm_pos, hm_eq, hv_eq⟩
        · exact hall_t x hmem

/-- Align two strictly `μ`-positive lists `L_cur, R_cur` of equal total `μ`-mass along a common
cumulative `μ`-axis using fuel `fuel ≥ L_cur.length + R_cur.length`, producing at most `fuel`
pairs `((bL, vL), (bR, vR))` of equal `μ`-value in at most `5 * fuel` queries. -/
noncomputable def alignPosBoxLists {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) :
    ℕ → List (ChartSeg × ℝ × ℝ) → List (ChartSeg × ℝ × ℝ) →
      RWTree n (List ((ChartSeg × ℝ) × (ChartSeg × ℝ)))
  | 0, _, _ => .pure []
  | _ + 1, [], _ => .pure []
  | _ + 1, _, [] => .pure []
  | fuel + 1, (bL, mL, vL) :: restL, (bR, mR, vR) :: restR =>
      if mL < mR then
        (cutChartIntervalBoxes W bR i_μ wvals_μ mL).bind fun (bR1, bR2) =>
          (evalChartInterval W bR1 i_v wvals_v).bind fun vR1 =>
            (alignPosBoxLists W i_μ i_v wvals_μ wvals_v fuel
              restL ((bR2, mR - mL, vR - vR1) :: restR)).map fun tail =>
              ((bL, vL), (bR1, vR1)) :: tail
      else if mR < mL then
        (cutChartIntervalBoxes W bL i_μ wvals_μ mR).bind fun (bL1, bL2) =>
          (evalChartInterval W bL1 i_v wvals_v).bind fun vL1 =>
            (alignPosBoxLists W i_μ i_v wvals_μ wvals_v fuel
              ((bL2, mL - mR, vL - vL1) :: restL) restR).map fun tail =>
              ((bL1, vL1), (bR, vR)) :: tail
      else
        (alignPosBoxLists W i_μ i_v wvals_μ wvals_v fuel restL restR).map fun tail =>
          ((bL, vL), (bR, vR)) :: tail

lemma alignPosBoxLists_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (origL origR : List ChartSeg)
    (fuel : ℕ) (L_cur R_cur : List (ChartSeg × ℝ × ℝ))
    (hW : W.Valid)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hfuel : L_cur.length + R_cur.length ≤ fuel)
    (hL : ∀ x ∈ L_cur, x.1.Valid ∧ (∃ b₀ ∈ origL, x.1.toSet ⊆ b₀.toSet) ∧
      0 < x.2.1 ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet)
    (hR : ∀ x ∈ R_cur, x.1.Valid ∧ (∃ b₀ ∈ origR, x.1.toSet ⊆ b₀.toSet) ∧
      0 < x.2.1 ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet)
    (hmass : (L_cur.map (fun x => x.2.1)).sum = (R_cur.map (fun x => x.2.1)).sum) :
    RWTree.Spec V
      (fun pairs =>
        pairs.length ≤ fuel ∧
        (∀ p ∈ pairs,
          p.1.1.Valid ∧ p.2.1.Valid ∧
          (∃ b₀ ∈ origL, p.1.1.toSet ⊆ b₀.toSet) ∧
          (∃ b₀ ∈ origR, p.2.1.toSet ⊆ b₀.toSet) ∧
          (V i_μ).val (W.restrict p.1.1).toSet = (V i_μ).val (W.restrict p.2.1).toSet ∧
          p.1.2 = (V i_v).val (W.restrict p.1.1).toSet ∧
          p.2.2 = (V i_v).val (W.restrict p.2.1).toSet) ∧
        (pairs.map (fun p => p.2.2 - p.1.2)).sum =
          (R_cur.map (fun x => x.2.2)).sum - (L_cur.map (fun x => x.2.2)).sum)
      (5 * fuel)
      (alignPosBoxLists W i_μ i_v wvals_μ wvals_v fuel L_cur R_cur) := by
  have pos_sum_pos : ∀ {xs : List (ChartSeg × ℝ × ℝ)},
      (∀ x ∈ xs, 0 < x.2.1) → xs ≠ [] → 0 < (xs.map (fun x => x.2.1)).sum := by
    intro xs hpos hne
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons x rest =>
        simp only [List.map_cons, List.sum_cons]
        have hx : 0 < x.2.1 := hpos x List.mem_cons_self
        have hrest_nn : 0 ≤ (rest.map (fun y => y.2.1)).sum :=
          List.sum_nonneg (by
            intro z hz
            rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
            exact (hpos y (List.mem_cons_of_mem _ hy)).le)
        linarith
  induction fuel generalizing L_cur R_cur with
  | zero =>
      have hL_nil : L_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hR_nil : R_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hL_nil hR_nil
      dsimp [alignPosBoxLists]
      exact .pure ⟨le_rfl, by simp, by simp⟩
  | succ fuel ih =>
      cases L_cur with
      | nil =>
          cases R_cur with
          | nil =>
              dsimp [alignPosBoxLists]
              exact (.pure ⟨Nat.zero_le _, by simp, by simp⟩ : RWTree.Spec V _ 0 _).mono_budget
                (Nat.zero_le _)
          | cons r hdR =>
              have hposR := pos_sum_pos (fun x hx => (hR x hx).2.2.1) (List.cons_ne_nil _ _)
              simp only [List.map_nil, List.sum_nil] at hmass
              linarith
      | cons hdL restL =>
          cases R_cur with
          | nil =>
              have hposL := pos_sum_pos (fun x hx => (hL x hx).2.2.1) (List.cons_ne_nil _ _)
              simp only [List.map_nil, List.sum_nil] at hmass
              linarith
          | cons hdR restR =>
              rcases hdL with ⟨bL, mL, vL⟩
              rcases hdR with ⟨bR, mR, vR⟩
              have hhdL := hL (bL, mL, vL) List.mem_cons_self
              have hhdR := hR (bR, mR, vR) List.mem_cons_self
              rcases hhdL with ⟨hbL_val, hbL_sub, hmL_pos, hmL_eq, hvL_eq⟩
              rcases hhdR with ⟨hbR_val, hbR_sub, hmR_pos, hmR_eq, hvR_eq⟩
              dsimp only at hbL_val hbL_sub hmL_pos hmL_eq hvL_eq hbR_val hbR_sub hmR_pos hmR_eq hvR_eq
              have hrestL : ∀ x ∈ restL, x.1.Valid ∧ (∃ b₀ ∈ origL, x.1.toSet ⊆ b₀.toSet) ∧
                  0 < x.2.1 ∧
                  x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
                  x.2.2 = (V i_v).val (W.restrict x.1).toSet :=
                fun x hx => hL x (List.mem_cons_of_mem _ hx)
              have hrestR : ∀ x ∈ restR, x.1.Valid ∧ (∃ b₀ ∈ origR, x.1.toSet ⊆ b₀.toSet) ∧
                  0 < x.2.1 ∧
                  x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
                  x.2.2 = (V i_v).val (W.restrict x.1).toSet :=
                fun x hx => hR x (List.mem_cons_of_mem _ hx)
              simp only [List.length_cons] at hfuel
              simp only [List.map_cons, List.sum_cons] at hmass ⊢
              dsimp only [alignPosBoxLists]
              have hbud_step : 3 + (2 + 5 * fuel) ≤ 5 * (fuel + 1) := by omega
              split_ifs with hltLR hltRL
              · -- mL < mR: split bR at mL
                have hmL_le_bR : mL ≤ (V i_μ).val (W.restrict bR).toSet := hmR_eq ▸ hltLR.le
                refine ((cutChartIntervalBoxes_spec V W bR i_μ wvals_μ mL
                  hW hbR_val hw_μ hmL_pos.le hmL_le_bR).bind ?_).mono_budget hbud_step
                rintro ⟨bR1, bR2⟩
                  ⟨hbR1_v, hbR2_v, _, _, _, hbR1_sub, hbR2_sub, hr_disj, hr_u, hbR1_μ, hbR2_μ⟩
                dsimp only at hbR1_v hbR2_v hbR1_sub hbR2_sub hr_disj hr_u hbR1_μ hbR2_μ ⊢
                refine (evalChartInterval_spec V W bR1 i_v wvals_v hW hw_v).bind ?_
                intro vR1 hvR1
                have hvR2 : vR - vR1 = (V i_v).val (W.restrict bR2).toSet := by
                  have htot_v : vR = vR1 + (V i_v).val (W.restrict bR2).toSet := by
                    rw [hvR_eq, hvR1, ← hr_u,
                      (V i_v).val_union_disjoint hr_disj (Chart.measurableSet_toSet _)]
                  linarith
                have hR'_all : ∀ x ∈ (bR2, mR - mL, vR - vR1) :: restR,
                    x.1.Valid ∧ (∃ b₀ ∈ origR, x.1.toSet ⊆ b₀.toSet) ∧
                    0 < x.2.1 ∧
                    x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
                    x.2.2 = (V i_v).val (W.restrict x.1).toSet := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · rcases hbR_sub with ⟨b₀, hb₀, hsub₀⟩
                    exact ⟨hbR2_v, ⟨b₀, hb₀, hbR2_sub.trans hsub₀⟩,
                      sub_pos.mpr hltLR, by rw [hbR2_μ, ← hmR_eq], hvR2⟩
                  · exact hrestR x hmem
                have hfuel' : restL.length + ((bR2, mR - mL, vR - vR1) :: restR).length ≤ fuel := by
                  simp only [List.length_cons]; omega
                have hmass' :
                    (restL.map (fun x => x.2.1)).sum =
                      (((bR2, mR - mL, vR - vR1) :: restR).map (fun x => x.2.1)).sum := by
                  simp only [List.map_cons, List.sum_cons]; linarith
                refine spec_map (ih restL ((bR2, mR - mL, vR - vR1) :: restR)
                  hfuel' hrestL hR'_all hmass') ?_
                rintro tail ⟨hlen_t, hall_t, hsum_t⟩
                simp only [List.map_cons, List.sum_cons] at hsum_t
                refine ⟨Nat.succ_le_succ hlen_t, ?_, by simp; linarith⟩
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · rcases hbR_sub with ⟨b₀R, hb₀R, hsub₀R⟩
                  exact ⟨hbL_val, hbR1_v, hbL_sub, ⟨b₀R, hb₀R, hbR1_sub.trans hsub₀R⟩,
                    by rw [← hmL_eq, hbR1_μ], hvL_eq, hvR1⟩
                · exact hall_t p hmem
              · -- mR < mL: split bL at mR
                have hmR_le_bL : mR ≤ (V i_μ).val (W.restrict bL).toSet := hmL_eq ▸ hltRL.le
                refine ((cutChartIntervalBoxes_spec V W bL i_μ wvals_μ mR
                  hW hbL_val hw_μ hmR_pos.le hmR_le_bL).bind ?_).mono_budget hbud_step
                rintro ⟨bL1, bL2⟩
                  ⟨hbL1_v, hbL2_v, _, _, _, hbL1_sub, hbL2_sub, hr_disj, hr_u, hbL1_μ, hbL2_μ⟩
                dsimp only at hbL1_v hbL2_v hbL1_sub hbL2_sub hr_disj hr_u hbL1_μ hbL2_μ ⊢
                refine (evalChartInterval_spec V W bL1 i_v wvals_v hW hw_v).bind ?_
                intro vL1 hvL1
                have hvL2 : vL - vL1 = (V i_v).val (W.restrict bL2).toSet := by
                  have htot_v : vL = vL1 + (V i_v).val (W.restrict bL2).toSet := by
                    rw [hvL_eq, hvL1, ← hr_u,
                      (V i_v).val_union_disjoint hr_disj (Chart.measurableSet_toSet _)]
                  linarith
                have hL'_all : ∀ x ∈ (bL2, mL - mR, vL - vL1) :: restL,
                    x.1.Valid ∧ (∃ b₀ ∈ origL, x.1.toSet ⊆ b₀.toSet) ∧
                    0 < x.2.1 ∧
                    x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
                    x.2.2 = (V i_v).val (W.restrict x.1).toSet := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · rcases hbL_sub with ⟨b₀, hb₀, hsub₀⟩
                    exact ⟨hbL2_v, ⟨b₀, hb₀, hbL2_sub.trans hsub₀⟩,
                      sub_pos.mpr hltRL, by rw [hbL2_μ, ← hmL_eq], hvL2⟩
                  · exact hrestL x hmem
                have hfuel' : ((bL2, mL - mR, vL - vL1) :: restL).length + restR.length ≤ fuel := by
                  simp only [List.length_cons]; omega
                have hmass' :
                    (((bL2, mL - mR, vL - vL1) :: restL).map (fun x => x.2.1)).sum =
                      (restR.map (fun x => x.2.1)).sum := by
                  simp only [List.map_cons, List.sum_cons]; linarith
                refine spec_map (ih ((bL2, mL - mR, vL - vL1) :: restL) restR
                  hfuel' hL'_all hrestR hmass') ?_
                rintro tail ⟨hlen_t, hall_t, hsum_t⟩
                simp only [List.map_cons, List.sum_cons] at hsum_t
                refine ⟨Nat.succ_le_succ hlen_t, ?_, by simp; linarith⟩
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · rcases hbL_sub with ⟨b₀L, hb₀L, hsub₀L⟩
                  exact ⟨hbL1_v, hbR_val, ⟨b₀L, hb₀L, hbL1_sub.trans hsub₀L⟩, hbR_sub,
                    by rw [hbL1_μ, ← hmR_eq], hvL1, hvR_eq⟩
                · exact hall_t p hmem
              · -- mL = mR: 0 queries
                have hm_eq_LR : mL = mR := le_antisymm (le_of_not_gt hltRL) (le_of_not_gt hltLR)
                have hfuel' : restL.length + restR.length ≤ fuel := by omega
                have hmass' :
                    (restL.map (fun x => x.2.1)).sum = (restR.map (fun x => x.2.1)).sum := by
                  linarith
                have hbud0 : 5 * fuel ≤ 5 * (fuel + 1) := by omega
                refine (spec_map (ih restL restR hfuel' hrestL hrestR hmass') ?_).mono_budget hbud0
                rintro tail ⟨hlen_t, hall_t, hsum_t⟩
                refine ⟨Nat.succ_le_succ hlen_t, ?_, by simp [hsum_t]; ring⟩
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact ⟨hbL_val, hbR_val, hbL_sub, hbR_sub,
                    by rw [← hmL_eq, ← hmR_eq, hm_eq_LR], hvL_eq, hvR_eq⟩
                · exact hall_t p hmem

/-- Pick the pair in a nonempty list `pairs` maximizing `p.2.2 - p.1.2`. -/
noncomputable def pickMaxExcessPair :
    List ((ChartSeg × ℝ) × (ChartSeg × ℝ)) → ((ChartSeg × ℝ) × (ChartSeg × ℝ))
  | [] => ((ChartSeg.empty, 0), (ChartSeg.empty, 0))
  | [p] => p
  | p :: q :: rest =>
      let best := pickMaxExcessPair (q :: rest)
      if best.2.2 - best.1.2 ≤ p.2.2 - p.1.2 then p else best

lemma pickMaxExcessPair_spec :
    ∀ {pairs : List ((ChartSeg × ℝ) × (ChartSeg × ℝ))},
      pairs ≠ [] →
      let best := pickMaxExcessPair pairs
      best ∈ pairs ∧
      (∀ p ∈ pairs, p.2.2 - p.1.2 ≤ best.2.2 - best.1.2) ∧
      (pairs.map (fun p => p.2.2 - p.1.2)).sum ≤
        (pairs.length : ℝ) * (best.2.2 - best.1.2)
  | [], hne => False.elim (hne rfl)
  | [p], _ => by
      dsimp [pickMaxExcessPair]
      refine ⟨List.mem_singleton_self _, ?_, by simp⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
  | p :: q :: rest, _ => by
      obtain ⟨hmem_b, hmax_b, _⟩ := pickMaxExcessPair_spec (pairs := q :: rest) (List.cons_ne_nil _ _)
      dsimp only [pickMaxExcessPair]
      set best := pickMaxExcessPair (q :: rest)
      have hall_le :
          let chosen := if best.2.2 - best.1.2 ≤ p.2.2 - p.1.2 then p else best
          chosen ∈ p :: q :: rest ∧
          ∀ x ∈ p :: q :: rest, x.2.2 - x.1.2 ≤ chosen.2.2 - chosen.1.2 := by
        dsimp only
        split_ifs with hcmp
        · refine ⟨List.mem_cons_self, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact le_rfl
          · exact (hmax_b x htail).trans hcmp
        · refine ⟨List.mem_cons_of_mem _ hmem_b, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact le_of_not_ge hcmp
          · exact hmax_b x htail
      refine ⟨hall_le.1, hall_le.2, ?_⟩
      set M := (if best.2.2 - best.1.2 ≤ p.2.2 - p.1.2 then p else best).2.2 -
               (if best.2.2 - best.1.2 ≤ p.2.2 - p.1.2 then p else best).1.2
      have hsum_bound : ∀ {xs : List ((ChartSeg × ℝ) × (ChartSeg × ℝ))},
          (∀ x ∈ xs, x.2.2 - x.1.2 ≤ M) →
          (xs.map (fun x => x.2.2 - x.1.2)).sum ≤ (xs.length : ℝ) * M := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have ha := hxs a List.mem_cons_self
            have has := iha fun x hx => hxs x (List.mem_cons_of_mem _ hx)
            linarith
      exact hsum_bound hall_le.2

/-- Cancel the overlap of two equal-`μ` boxes `(lo, hi)` on `W` with `lo.a ≤ hi.a`, using at most
`4` queries (`0` queries unless one box contains the other, in which case the two `0`-`μ` residuals
are read in `v` and the larger is paired with `ChartSeg.empty`), losing at most a factor of `2`
in `|v₁ - v₂|` (Lemma A.4(1) proof, lines 1268–1271). -/
noncomputable def cancelOrderedBoxOverlap {n : ℕ} (W : Chart) (i_v : Fin n) (wvals_v : List ℝ)
    (lo hi : ChartSeg) : RWTree n (ChartSeg × ChartSeg) :=
  if lo.b ≤ hi.a then
    .pure (⟨lo.a, lo.b, false⟩, hi)
  else if lo.b ≤ hi.b then
    .pure (⟨lo.a, hi.a, false⟩, ⟨lo.b, hi.b, hi.rc⟩)
  else
    let resL : ChartSeg := ⟨lo.a, hi.a, false⟩
    let resR : ChartSeg := ⟨hi.b, lo.b, lo.rc⟩
    (evalChartInterval W resL i_v wvals_v).bind fun vL =>
      (evalChartInterval W resR i_v wvals_v).map fun vR =>
        if vR ≤ vL then (resL, ChartSeg.empty) else (resR, ChartSeg.empty)

/-- Cancel overlap of two arbitrary equal-`μ` boxes `(b₁, b₂)` on `W`, using at most `4` queries. -/
noncomputable def cancelBoxOverlap {n : ℕ} (W : Chart) (i_v : Fin n) (wvals_v : List ℝ)
    (b₁ b₂ : ChartSeg) : RWTree n (ChartSeg × ChartSeg) :=
  if b₁.a ≤ b₂.a then
    cancelOrderedBoxOverlap W i_v wvals_v b₁ b₂
  else
    cancelOrderedBoxOverlap W i_v wvals_v b₂ b₁

private lemma val_restrict_ico_eq {W : Chart} (u : CakeValuation) {s : ChartSeg} (hs : s.Valid) :
    u.val (W.restrict ⟨s.a, s.b, false⟩).toSet = u.val (W.restrict s).toSet := by
  cases hrc : s.rc
  · have heq : (⟨s.a, s.b, false⟩ : ChartSeg) = s := by
      cases s; simp at hrc; subst hrc; rfl
    rw [heq]
  · have hunion : (⟨s.a, s.b, false⟩ : ChartSeg).toSet ∪ {s.b} = s.toSet := by
      simp [ChartSeg.toSet, hrc, Set.Ico_union_right hs.2.1]
    have hr_u : (W.restrict ⟨s.a, s.b, false⟩).toSet ∪ (W.toSet ∩ {s.b}) = (W.restrict s).toSet := by
      rw [W.restrict_toSet, W.restrict_toSet, ← Set.inter_union_distrib_left, hunion]
    have hr_d : Disjoint (W.restrict ⟨s.a, s.b, false⟩).toSet (W.toSet ∩ {s.b}) := by
      rw [W.restrict_toSet]
      have hd : Disjoint (⟨s.a, s.b, false⟩ : ChartSeg).toSet ({s.b} : Set ℝ) := by
        simp [ChartSeg.toSet]
      exact hd.mono Set.inter_subset_right Set.inter_subset_right
    have hsing0 : u.val (W.toSet ∩ {s.b}) = 0 :=
      le_antisymm ((u.val_mono Set.inter_subset_right).trans_eq (u.val_singleton s.b))
        (u.val_nonneg _)
    rw [← hr_u, u.val_union_disjoint hr_d (W.measurableSet_toSet.inter (measurableSet_singleton s.b)),
      hsing0, add_zero]

lemma cancelOrderedBoxOverlap_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_v : List ℝ)
    (lo hi : ChartSeg)
    (hW : W.Valid)
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hlo : lo.Valid) (hhi : hi.Valid)
    (hle_a : lo.a ≤ hi.a)
    (heq_μ : (V i_μ).val (W.restrict lo).toSet = (V i_μ).val (W.restrict hi).toSet) :
    RWTree.Spec V
      (fun LR =>
        LR.1.Valid ∧ LR.2.Valid ∧
        LR.1.toSet ⊆ lo.toSet ∧ LR.2.toSet ⊆ hi.toSet ∧
        Disjoint LR.1.toSet LR.2.toSet ∧
        Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
        (V i_μ).val (W.restrict LR.1).toSet = (V i_μ).val (W.restrict LR.2).toSet ∧
        |(V i_v).val (W.restrict lo).toSet - (V i_v).val (W.restrict hi).toSet| / 2 ≤
          |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet|)
      4
      (cancelOrderedBoxOverlap W i_v wvals_v lo hi) := by
  unfold cancelOrderedBoxOverlap
  have hdiff_nn : 0 ≤ |(V i_v).val (W.restrict lo).toSet - (V i_v).val (W.restrict hi).toSet| :=
    abs_nonneg _
  split_ifs with hdisj_b hstag_b
  · -- Case 1: lo.b ≤ hi.a
    refine (.pure ?_ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
    have h1_val : (⟨lo.a, lo.b, false⟩ : ChartSeg).Valid := ⟨hlo.1, hlo.2.1, hlo.2.2⟩
    have h1_sub : (⟨lo.a, lo.b, false⟩ : ChartSeg).toSet ⊆ lo.toSet := by
      intro y hy
      simp only [ChartSeg.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hy
      unfold ChartSeg.toSet
      split_ifs
      · exact ⟨hy.1, hy.2.le⟩
      · exact hy
    have hprec : ChartSeg.Precedes ⟨lo.a, lo.b, false⟩ hi := by
      rcases eq_or_lt_of_le hdisj_b with heq | hlt
      · exact Or.inr ⟨heq, rfl⟩
      · exact Or.inl hlt
    have hd := hprec.disjoint
    refine ⟨h1_val, hhi, h1_sub, Set.Subset.rfl, hd, W.restrict_disjoint hd, ?_, ?_⟩
    · rw [val_restrict_ico_eq (V i_μ) hlo, heq_μ]
    · rw [val_restrict_ico_eq (V i_v) hlo]
      linarith
  · -- Case 2: lo.a ≤ hi.a < lo.b ≤ hi.b (staggered overlap)
    refine (.pure ?_ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
    have hlt_ab : hi.a < lo.b := lt_of_not_ge hdisj_b
    set box1 : ChartSeg := ⟨lo.a, hi.a, false⟩
    set box2 : ChartSeg := ⟨lo.b, hi.b, hi.rc⟩
    set ov : ChartSeg := ⟨hi.a, lo.b, false⟩
    have hbox1_val : box1.Valid := ⟨hlo.1, hle_a, hhi.2.1.trans hhi.2.2⟩
    have hbox2_val : box2.Valid := ⟨hlo.1.trans hlo.2.1, hstag_b, hhi.2.2⟩
    have hbox1_sub : box1.toSet ⊆ lo.toSet := by
      intro y hy
      simp only [box1, ChartSeg.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hy
      unfold ChartSeg.toSet
      split_ifs
      · exact ⟨hy.1, (hy.2.trans hlt_ab).le⟩
      · exact ⟨hy.1, hy.2.trans hlt_ab⟩
    have hbox2_sub : box2.toSet ⊆ hi.toSet := by
      have hsp := ChartSeg.splitAt_union (s := hi) hlt_ab.le hstag_b
      exact hsp ▸ Set.subset_union_right
    have hdisj12 : Disjoint box1.toSet box2.toSet :=
      ChartSeg.Precedes.disjoint (Or.inl hlt_ab)
    -- Overlap cancellation identity in every CakeValuation u
    have cancel_ov : ∀ u : CakeValuation,
        u.val (W.restrict lo).toSet =
          u.val (W.restrict box1).toSet + u.val (W.restrict ov).toSet ∧
        u.val (W.restrict hi).toSet =
          u.val (W.restrict ov).toSet + u.val (W.restrict box2).toSet := by
      intro u
      have hu_lo : box1.toSet ∪ ov.toSet = (⟨lo.a, lo.b, false⟩ : ChartSeg).toSet := by
        simp [box1, ov, ChartSeg.toSet, Set.Ico_union_Ico_eq_Ico hle_a hlt_ab.le]
      have hd_lo : Disjoint box1.toSet ov.toSet :=
        ChartSeg.Precedes.disjoint (Or.inr ⟨rfl, rfl⟩)
      have hu_hi : ov.toSet ∪ box2.toSet = hi.toSet :=
        ChartSeg.splitAt_union (s := hi) hlt_ab.le hstag_b
      have hd_hi : Disjoint ov.toSet box2.toSet :=
        hi.splitAt_disjoint lo.b
      constructor
      · rw [← val_restrict_ico_eq u hlo, W.restrict_toSet, ← hu_lo, ← W.restrict_union,
          u.val_union_disjoint (W.restrict_disjoint hd_lo) (Chart.measurableSet_toSet _)]
      · rw [W.restrict_toSet, ← hu_hi, ← W.restrict_union,
          u.val_union_disjoint (W.restrict_disjoint hd_hi) (Chart.measurableSet_toSet _)]
    refine ⟨hbox1_val, hbox2_val, hbox1_sub, hbox2_sub, hdisj12, W.restrict_disjoint hdisj12, ?_, ?_⟩
    · have hμ := cancel_ov (V i_μ)
      linarith [hμ.1, hμ.2, heq_μ]
    · have hv := cancel_ov (V i_v)
      have hdiff_eq :
          (V i_v).val (W.restrict box1).toSet - (V i_v).val (W.restrict box2).toSet =
            (V i_v).val (W.restrict lo).toSet - (V i_v).val (W.restrict hi).toSet := by
        linarith [hv.1, hv.2]
      rw [hdiff_eq]
      linarith
  · -- Case 3: hi.b < lo.b (containment: hi inside lo)
    have hlt_bb : hi.b < lo.b := lt_of_not_ge hstag_b
    set resL : ChartSeg := ⟨lo.a, hi.a, false⟩
    set mid : ChartSeg := ⟨hi.a, hi.b, false⟩
    set resR : ChartSeg := ⟨hi.b, lo.b, lo.rc⟩
    have hresL_val : resL.Valid := ⟨hlo.1, hle_a, hhi.2.1.trans hhi.2.2⟩
    have hresR_val : resR.Valid := ⟨(hlo.1.trans hle_a).trans hhi.2.1, hlt_bb.le, hlo.2.2⟩
    -- lo splits at hi.b into ⟨lo.a, hi.b, false⟩ and resR, and ⟨lo.a, hi.b, false⟩ splits at hi.a into resL and mid!
    have hu1 : resL.toSet ∪ mid.toSet = (⟨lo.a, hi.b, false⟩ : ChartSeg).toSet := by
      simp [resL, mid, ChartSeg.toSet, Set.Ico_union_Ico_eq_Ico hle_a hhi.2.1]
    have hd1 : Disjoint resL.toSet mid.toSet :=
      ChartSeg.Precedes.disjoint (Or.inr ⟨rfl, rfl⟩)
    have hu2 : (⟨lo.a, hi.b, false⟩ : ChartSeg).toSet ∪ resR.toSet = lo.toSet :=
      ChartSeg.splitAt_union (s := lo) (hle_a.trans hhi.2.1) hlt_bb.le
    have hd2 : Disjoint (⟨lo.a, hi.b, false⟩ : ChartSeg).toSet resR.toSet :=
      lo.splitAt_disjoint hi.b
    have hresL_sub : resL.toSet ⊆ lo.toSet :=
      (hu1 ▸ Set.subset_union_left).trans (hu2 ▸ Set.subset_union_left)
    have hresR_sub : resR.toSet ⊆ lo.toSet := hu2 ▸ Set.subset_union_right
    have decomp_lo : ∀ u : CakeValuation,
        u.val (W.restrict lo).toSet =
          u.val (W.restrict resL).toSet + u.val (W.restrict hi).toSet +
            u.val (W.restrict resR).toSet := by
      intro u
      have h1 : u.val (W.restrict lo).toSet =
          u.val (W.restrict ⟨lo.a, hi.b, false⟩).toSet + u.val (W.restrict resR).toSet := by
        rw [W.restrict_toSet, ← hu2, ← W.restrict_union,
          u.val_union_disjoint (W.restrict_disjoint hd2) (Chart.measurableSet_toSet _)]
      have h2 : u.val (W.restrict ⟨lo.a, hi.b, false⟩).toSet =
          u.val (W.restrict resL).toSet + u.val (W.restrict mid).toSet := by
        rw [W.restrict_toSet, ← hu1, ← W.restrict_union,
          u.val_union_disjoint (W.restrict_disjoint hd1) (Chart.measurableSet_toSet _)]
      have hmid_eq : u.val (W.restrict mid).toSet = u.val (W.restrict hi).toSet :=
        val_restrict_ico_eq u hhi
      linarith
    have hμ_decomp := decomp_lo (V i_μ)
    have hμL_nn : 0 ≤ (V i_μ).val (W.restrict resL).toSet := (V i_μ).val_nonneg _
    have hμR_nn : 0 ≤ (V i_μ).val (W.restrict resR).toSet := (V i_μ).val_nonneg _
    have hμL_zero : (V i_μ).val (W.restrict resL).toSet = 0 := by linarith
    have hμR_zero : (V i_μ).val (W.restrict resR).toSet = 0 := by linarith
    have hv_decomp := decomp_lo (V i_v)
    have hvL_nn : 0 ≤ (V i_v).val (W.restrict resL).toSet := (V i_v).val_nonneg _
    have hvR_nn : 0 ≤ (V i_v).val (W.restrict resR).toSet := (V i_v).val_nonneg _
    have hv_diff_nn : 0 ≤ (V i_v).val (W.restrict lo).toSet - (V i_v).val (W.restrict hi).toSet := by
      linarith
    change RWTree.Spec V _ (2 + 2) _
    refine (evalChartInterval_spec V W resL i_v wvals_v hW hw_v).bind ?_
    intro vL hvL
    refine spec_map (evalChartInterval_spec V W resR i_v wvals_v hW hw_v) ?_
    intro vR hvR
    have hv_abs : |(V i_v).val (W.restrict lo).toSet - (V i_v).val (W.restrict hi).toSet| =
        vL + vR := by
      rw [abs_of_nonneg hv_diff_nn, hvL, hvR]; linarith
    split_ifs with hcmp
    · refine ⟨hresL_val, ChartSeg.empty_valid, hresL_sub, by simp, by simp, by simp,
        by rw [hμL_zero, Chart.restrict_empty, CakeValuation.val_empty], ?_⟩
      simp only [Chart.restrict_empty, CakeValuation.val_empty, sub_zero, ← hvL,
        abs_of_nonneg (hvL ▸ hvL_nn), hv_abs]
      linarith
    · refine ⟨hresR_val, ChartSeg.empty_valid, hresR_sub, by simp, by simp, by simp,
        by rw [hμR_zero, Chart.restrict_empty, CakeValuation.val_empty], ?_⟩
      simp only [Chart.restrict_empty, CakeValuation.val_empty, sub_zero, ← hvR,
        abs_of_nonneg (hvR ▸ hvR_nn), hv_abs]
      linarith

lemma cancelBoxOverlap_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_v : List ℝ)
    (b₁ b₂ : ChartSeg)
    (hW : W.Valid)
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hb₁ : b₁.Valid) (hb₂ : b₂.Valid)
    (heq_μ : (V i_μ).val (W.restrict b₁).toSet = (V i_μ).val (W.restrict b₂).toSet) :
    RWTree.Spec V
      (fun LR =>
        LR.1.Valid ∧ LR.2.Valid ∧
        ((LR.1.toSet ⊆ b₁.toSet ∧ LR.2.toSet ⊆ b₂.toSet) ∨
         (LR.1.toSet ⊆ b₂.toSet ∧ LR.2.toSet ⊆ b₁.toSet)) ∧
        Disjoint LR.1.toSet LR.2.toSet ∧
        Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
        (V i_μ).val (W.restrict LR.1).toSet = (V i_μ).val (W.restrict LR.2).toSet ∧
        |(V i_v).val (W.restrict b₁).toSet - (V i_v).val (W.restrict b₂).toSet| / 2 ≤
          |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet|)
      4
      (cancelBoxOverlap W i_v wvals_v b₁ b₂) := by
  unfold cancelBoxOverlap
  split_ifs with hle
  · refine (cancelOrderedBoxOverlap_spec V W i_μ i_v wvals_v b₁ b₂ hW hw_v hb₁ hb₂ hle heq_μ).mono_post ?_
    rintro LR ⟨h1, h2, hs1, hs2, hd1, hd2, hμ, hv⟩
    exact ⟨h1, h2, Or.inl ⟨hs1, hs2⟩, hd1, hd2, hμ, hv⟩
  · have hle' : b₂.a ≤ b₁.a := le_of_not_ge hle
    refine (cancelOrderedBoxOverlap_spec V W i_μ i_v wvals_v b₂ b₁ hW hw_v hb₂ hb₁ hle' heq_μ.symm).mono_post ?_
    rintro LR ⟨h1, h2, hs1, hs2, hd1, hd2, hμ, hv⟩
    rw [abs_sub_comm] at hv
    exact ⟨h1, h2, Or.inr ⟨hs1, hs2⟩, hd1, hd2, hμ, hv⟩

end IntervalListTestHelpers

/-- `RWTree` subroutine for **Lemma A.4 Part (1)** (`res:A.4(1)`, p. 24, lines 1251–1255):
given lists `L, R` of chart-interval boxes on recorded chart `W` (`t = L.length + R.length` terms
in total) with `μ(L) ≥ μ(R)` and `v(R) > v(L)`, uses at most `9 * t + 9` (`O(t + 1)`) queries to
find disjoint equal-`μ` chart-interval boxes `(I₁, I₂)` whose `v`-values differ by at least
`(v(R) - v(L)) / (6 * t + 4)`. -/
noncomputable def intervalListTest {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (L R : List ChartSeg) : RWTree n (ChartSeg × ChartSeg) :=
  (evalBoxListDual W i_μ i_v wvals_μ wvals_v L).bind fun L_eval =>
    (evalBoxListDual W i_μ i_v wvals_μ wvals_v R).bind fun R_eval =>
      let R_zero := R_eval.filter (fun x => decide (x.2.1 ≤ 0))
      let R_pos := R_eval.filter (fun x => !decide (x.2.1 ≤ 0))
      let L_pos := L_eval.filter (fun x => !decide (x.2.1 ≤ 0))
      let target_μ := (R_pos.map (fun x => x.2.1)).sum
      (trimPosBoxList W i_μ i_v wvals_μ wvals_v L_pos target_μ).bind fun L_trim =>
        let fuel := L_trim.length + R_pos.length
        (alignPosBoxLists W i_μ i_v wvals_μ wvals_v fuel L_trim R_pos).bind fun aligned =>
          let zeroPairs := R_zero.map (fun x => ((ChartSeg.empty, (0 : ℝ)), (x.1, x.2.2)))
          let allPairs := zeroPairs ++ aligned
          let best := pickMaxExcessPair allPairs
          cancelBoxOverlap W i_v wvals_v best.1.1 best.2.1

private lemma filter_sum_partition {α : Type*} (xs : List α) (p : α → Bool) (g : α → ℝ) :
    ((xs.filter p).map g).sum + ((xs.filter (fun x => !p x)).map g).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        List.map_cons, List.sum_cons] <;> linarith

private lemma filter_length_partition {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        List.length_cons] <;> omega

/-- **Lemma A.4 Part (1) (First interval test)** (`res:A.4`, p. 24, lines 1251–1255):
for lists `L, R` of chart intervals on `W` with `t = L.length + R.length` terms in total,
`μ(L) ≥ μ(R)`, and `v(R) > v(L)`, `intervalListTest` uses at most `9 * t + 9` (`O(t + 1)`)
Robertson–Webb queries and finds disjoint equal-`μ` chart intervals `(W.restrict I₁, W.restrict I₂)`
with `|v(I₁) - v(I₂)| ≥ (v(R) - v(L)) / (6 * t + 4)` (and each `I₁, I₂` contained in an input box
or empty, preserving single-host membership). -/
theorem lemma_A4_part1_list_alignment {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (L R : List ChartSeg)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hL_valid : ∀ b ∈ L, b.Valid)
    (hR_valid : ∀ b ∈ R, b.Valid)
    (hμ_ge : (R.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum ≤
             (L.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum)
    (hv_gt : (L.map (fun b => (V i_v).val (W.restrict b).toSet)).sum <
             (R.map (fun b => (V i_v).val (W.restrict b).toSet)).sum) :
    let t := L.length + R.length
    let μ_L := (L.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum
    let v_L := (L.map (fun b => (V i_v).val (W.restrict b).toSet)).sum
    let v_R := (R.map (fun b => (V i_v).val (W.restrict b).toSet)).sum
    let _ := μ_L
    RWTree.Spec V
      (fun LR =>
        LR.1.Valid ∧ LR.2.Valid ∧
        (W.restrict LR.1).Valid ∧ (W.restrict LR.2).Valid ∧
        (∃ b₀ ∈ ChartSeg.empty :: (L ++ R), LR.1.toSet ⊆ b₀.toSet) ∧
        (∃ b₀ ∈ ChartSeg.empty :: (L ++ R), LR.2.toSet ⊆ b₀.toSet) ∧
        Disjoint LR.1.toSet LR.2.toSet ∧
        Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
        (V i_μ).val (W.restrict LR.1).toSet = (V i_μ).val (W.restrict LR.2).toSet ∧
        (v_R - v_L) / (6 * (t : ℝ) + 4) ≤
          |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet|)
      (9 * (L.length + R.length) + 9)
      (intervalListTest W i_μ i_v wvals_μ wvals_v L R) := by
  dsimp only
  set t := L.length + R.length
  set v_L := (L.map (fun b => (V i_v).val (W.restrict b).toSet)).sum
  set v_R := (R.map (fun b => (V i_v).val (W.restrict b).toSet)).sum
  unfold intervalListTest
  have hbud_outer :
      4 * L.length + (4 * R.length + (5 + (5 * t + 4))) ≤ 9 * t + 9 := by
    dsimp [t]; omega
  refine ((evalBoxListDual_spec V W i_μ i_v wvals_μ wvals_v L hW hw_μ hw_v hL_valid).bind ?_).mono_budget hbud_outer
  rintro L_eval ⟨hL_len, hL_all, hL_sum_μ, hL_sum_v⟩
  refine (evalBoxListDual_spec V W i_μ i_v wvals_μ wvals_v R hW hw_μ hw_v hR_valid).bind ?_
  rintro R_eval ⟨hR_len, hR_all, hR_sum_μ, hR_sum_v⟩
  set R_zero := R_eval.filter (fun x => decide (x.2.1 ≤ 0))
  set R_pos := R_eval.filter (fun x => !decide (x.2.1 ≤ 0))
  set L_pos := L_eval.filter (fun x => !decide (x.2.1 ≤ 0))
  set target_μ := (R_pos.map (fun x => x.2.1)).sum
  -- Zero-μ filtered lists have μ-sum 0 and v-sum ≥ 0
  have hzero_μ_sum : ∀ (xs : List (ChartSeg × ℝ × ℝ)),
      (∀ x ∈ xs, x.2.1 = (V i_μ).val (W.restrict x.1).toSet) →
      (((xs.filter (fun x => decide (x.2.1 ≤ 0))).map (fun x => x.2.1)).sum) = 0 := by
    intro xs hxs
    refine List.sum_eq_zero fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    refine le_antisymm (of_decide_eq_true (List.mem_filter.mp hx).2) ?_
    rw [hxs x (List.mem_of_mem_filter hx)]
    exact (V i_μ).val_nonneg _
  have hL_zero_v_nn : 0 ≤ (((L_eval.filter (fun x => decide (x.2.1 ≤ 0))).map (fun x => x.2.2)).sum) := by
    refine List.sum_nonneg ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [(hL_all x (List.mem_of_mem_filter hx)).2.2.2]
    exact (V i_v).val_nonneg _
  have hR_μ_part := filter_sum_partition R_eval (fun x => decide (x.2.1 ≤ 0)) (fun x => x.2.1)
  have hL_μ_part := filter_sum_partition L_eval (fun x => decide (x.2.1 ≤ 0)) (fun x => x.2.1)
  have hR_v_part := filter_sum_partition R_eval (fun x => decide (x.2.1 ≤ 0)) (fun x => x.2.2)
  have hL_v_part := filter_sum_partition L_eval (fun x => decide (x.2.1 ≤ 0)) (fun x => x.2.2)
  have hR_zero_μ := hzero_μ_sum R_eval (fun x hx => (hR_all x hx).2.2.1)
  have hL_zero_μ := hzero_μ_sum L_eval (fun x hx => (hL_all x hx).2.2.1)
  have htarget_nn : 0 ≤ target_μ := by
    refine List.sum_nonneg ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hgt : ¬ (x.2.1 ≤ 0) := by
      have hm := (List.mem_filter.mp hx).2
      simpa using hm
    linarith
  have htarget_le_Lpos : target_μ ≤ (L_pos.map (fun x => x.2.1)).sum := by
    dsimp [target_μ, R_pos, L_pos] at hR_μ_part hL_μ_part ⊢
    linarith [hR_sum_μ, hL_sum_μ, hμ_ge, hR_zero_μ, hL_zero_μ]
  have hL_pos_all : ∀ x ∈ L_pos,
      x.1.Valid ∧ (∃ b₀ ∈ L, x.1.toSet ⊆ b₀.toSet) ∧
      0 < x.2.1 ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet := by
    intro x hx
    have hmem := List.mem_of_mem_filter hx
    have hnot : ¬ (x.2.1 ≤ 0) := by
      have hm := (List.mem_filter.mp hx).2
      simpa using hm
    rcases hL_all x hmem with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, lt_of_not_ge hnot, h3, h4⟩
  have hR_pos_all : ∀ x ∈ R_pos,
      x.1.Valid ∧ (∃ b₀ ∈ R, x.1.toSet ⊆ b₀.toSet) ∧
      0 < x.2.1 ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet := by
    intro x hx
    have hmem := List.mem_of_mem_filter hx
    have hnot : ¬ (x.2.1 ≤ 0) := by
      have hm := (List.mem_filter.mp hx).2
      simpa using hm
    rcases hR_all x hmem with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, lt_of_not_ge hnot, h3, h4⟩
  refine (trimPosBoxList_spec V W i_μ i_v wvals_μ wvals_v L L_pos target_μ
    hW hw_μ hw_v hL_pos_all htarget_nn htarget_le_Lpos).bind ?_
  rintro L_trim ⟨hLtrim_len, hLtrim_all, hLtrim_μ, hLtrim_v⟩
  set fuel := L_trim.length + R_pos.length
  have hR_len_part := filter_length_partition R_eval (fun x => decide (x.2.1 ≤ 0))
  have hLpos_len : L_pos.length ≤ L.length :=
    (List.length_filter_le _ L_eval).trans_eq hL_len
  have hfuel_le_t : fuel ≤ t := by
    dsimp [fuel, t, R_pos]
    omega
  have hbud_align : 5 * fuel + 4 ≤ 5 * t + 4 := by omega
  refine ((alignPosBoxLists_spec V W i_μ i_v wvals_μ wvals_v L R fuel L_trim R_pos
    hW hw_μ hw_v le_rfl hLtrim_all hR_pos_all hLtrim_μ).bind ?_).mono_budget hbud_align
  rintro aligned ⟨halign_len, halign_all, halign_sum⟩
  set zeroPairs := R_zero.map (fun x => ((ChartSeg.empty, (0 : ℝ)), (x.1, x.2.2)))
  set allPairs := zeroPairs ++ aligned
  -- Total number of pairs ≤ R_zero.length + fuel ≤ t ≤ 3 * t + 2
  have hallPairs_len : allPairs.length ≤ t := by
    simp only [allPairs, zeroPairs, List.length_append, List.length_map]
    dsimp [fuel, t, R_zero, R_pos] at halign_len hR_len_part ⊢
    omega
  -- Sum of excesses over allPairs is ≥ v_R - v_L > 0!
  have hzeroPairs_sum :
      (zeroPairs.map (fun p => p.2.2 - p.1.2)).sum =
        (R_zero.map (fun x => x.2.2)).sum := by
    dsimp [zeroPairs]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => sub_zero x.2.2)
  have hallPairs_sum :
      v_R - v_L ≤ (allPairs.map (fun p => p.2.2 - p.1.2)).sum := by
    simp only [allPairs, List.map_append, List.sum_append, hzeroPairs_sum, halign_sum]
    dsimp [R_zero, R_pos, L_pos] at hR_v_part hL_v_part ⊢
    linarith [hR_sum_v, hL_sum_v, hL_zero_v_nn, hLtrim_v]
  have hv_excess_pos : 0 < v_R - v_L := sub_pos.mpr hv_gt
  have hallPairs_ne : allPairs ≠ [] := by
    intro hnil
    rw [hnil, List.map_nil, List.sum_nil] at hallPairs_sum
    linarith
  obtain ⟨hbest_mem, _, hbest_avg⟩ := pickMaxExcessPair_spec hallPairs_ne
  set best := pickMaxExcessPair allPairs
  -- Check best's validity, host containment, μ-equality, and v-excess
  have hbest_props :
      best.1.1.Valid ∧ best.2.1.Valid ∧
      (∃ b₀ ∈ ChartSeg.empty :: (L ++ R), best.1.1.toSet ⊆ b₀.toSet) ∧
      (∃ b₀ ∈ ChartSeg.empty :: (L ++ R), best.2.1.toSet ⊆ b₀.toSet) ∧
      (V i_μ).val (W.restrict best.1.1).toSet = (V i_μ).val (W.restrict best.2.1).toSet ∧
      best.1.2 = (V i_v).val (W.restrict best.1.1).toSet ∧
      best.2.2 = (V i_v).val (W.restrict best.2.1).toSet := by
    rcases List.mem_append.mp hbest_mem with hmem_z | hmem_a
    · rcases List.mem_map.mp hmem_z with ⟨x, hx_mem, hx_eq⟩
      have hx_R := hR_all x (List.mem_of_mem_filter hx_mem)
      have hx_μ_le0 : x.2.1 ≤ 0 := of_decide_eq_true (List.mem_filter.mp hx_mem).2
      have hx_μ0 : (V i_μ).val (W.restrict x.1).toSet = 0 :=
        le_antisymm (hx_R.2.2.1 ▸ hx_μ_le0) ((V i_μ).val_nonneg _)
      rw [← hx_eq]
      rcases hx_R.2.1 with ⟨b₀, hb₀, hsub₀⟩
      exact ⟨ChartSeg.empty_valid, hx_R.1,
        ⟨ChartSeg.empty, List.mem_cons_self, Set.Subset.rfl⟩,
        ⟨b₀, List.mem_cons_of_mem _ (List.mem_append_right _ hb₀), hsub₀⟩,
        by dsimp only; rw [Chart.restrict_empty, CakeValuation.val_empty, hx_μ0],
        by simp, hx_R.2.2.2⟩
    · rcases halign_all best hmem_a with ⟨hv1, hv2, ⟨bL₀, hbL₀, hs1⟩, ⟨bR₀, hbR₀, hs2⟩, hμ, hvv1, hvv2⟩
      exact ⟨hv1, hv2,
        ⟨bL₀, List.mem_cons_of_mem _ (List.mem_append_left _ hbL₀), hs1⟩,
        ⟨bR₀, List.mem_cons_of_mem _ (List.mem_append_right _ hbR₀), hs2⟩,
        hμ, hvv1, hvv2⟩
  have hbest_gap :
      (v_R - v_L) / (3 * (t : ℝ) + 2) ≤
        |(V i_v).val (W.restrict best.1.1).toSet - (V i_v).val (W.restrict best.2.1).toSet| := by
    have hsum_le : v_R - v_L ≤ (allPairs.length : ℝ) * (best.2.2 - best.1.2) :=
      hallPairs_sum.trans hbest_avg
    have hlen_pos : (0 : ℝ) < (allPairs.length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hallPairs_ne)
    have hdiff_pos : 0 < best.2.2 - best.1.2 := by
      by_contra hnot
      have : (allPairs.length : ℝ) * (best.2.2 - best.1.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlen_pos.le (le_of_not_gt hnot)
      linarith
    have hlen_le : (allPairs.length : ℝ) ≤ 3 * (t : ℝ) + 2 := by
      have h1 : (allPairs.length : ℝ) ≤ (t : ℝ) := by exact_mod_cast hallPairs_len
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    have h3t2_pos : (0 : ℝ) < 3 * (t : ℝ) + 2 := by positivity
    have hdiv_le : (v_R - v_L) / (3 * (t : ℝ) + 2) ≤ best.2.2 - best.1.2 := by
      rw [div_le_iff₀ h3t2_pos]
      calc
        v_R - v_L ≤ (allPairs.length : ℝ) * (best.2.2 - best.1.2) := hsum_le
        _ ≤ (3 * (t : ℝ) + 2) * (best.2.2 - best.1.2) :=
          mul_le_mul_of_nonneg_right hlen_le hdiff_pos.le
        _ = (best.2.2 - best.1.2) * (3 * (t : ℝ) + 2) := mul_comm _ _
    rw [abs_sub_comm, ← hbest_props.2.2.2.2.2.1, ← hbest_props.2.2.2.2.2.2]
    exact hdiv_le.trans (le_abs_self _)
  -- Finally, cancel overlap of (best.1.1, best.2.1) losing at most factor 2 -> 2 * (3*t + 2) = 6*t + 4!
  refine (cancelBoxOverlap_spec V W i_μ i_v wvals_v best.1.1 best.2.1
    hW hw_v hbest_props.1 hbest_props.2.1 hbest_props.2.2.2.2.1).mono_post ?_
  rintro LR ⟨hv1, hv2, hsub_or, hd1, hd2, hμ_eq, hv_half⟩
  have hhosts :
      (∃ b₀ ∈ ChartSeg.empty :: (L ++ R), LR.1.toSet ⊆ b₀.toSet) ∧
      (∃ b₀ ∈ ChartSeg.empty :: (L ++ R), LR.2.toSet ⊆ b₀.toSet) := by
    rcases hbest_props.2.2.1 with ⟨b₁₀, hb₁₀, hs₁₀⟩
    rcases hbest_props.2.2.2.1 with ⟨b₂₀, hb₂₀, hs₂₀⟩
    rcases hsub_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨b₁₀, hb₁₀, h1.trans hs₁₀⟩, ⟨b₂₀, hb₂₀, h2.trans hs₂₀⟩⟩
    · exact ⟨⟨b₂₀, hb₂₀, h1.trans hs₂₀⟩, ⟨b₁₀, hb₁₀, h2.trans hs₁₀⟩⟩
  have hfinal_gap :
      (v_R - v_L) / (6 * (t : ℝ) + 4) ≤
        |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet| := by
    have h6t4 : (v_R - v_L) / (6 * (t : ℝ) + 4) = ((v_R - v_L) / (3 * (t : ℝ) + 2)) / 2 := by
      rw [div_div]
      congr 1
      ring
    rw [h6t4]
    exact (div_le_div_of_nonneg_right hbest_gap (by norm_num)).trans hv_half
  exact ⟨hv1, hv2, W.restrict_valid hW LR.1, W.restrict_valid hW LR.2,
    hhosts.1, hhosts.2, hd1, hd2, hμ_eq, hfinal_gap⟩

/-- Optional spare-host separation of **Lemma A.4 Part (1)** (p. 24, lines 1253–1255 & 1271–1273):
when a disjoint equal-`μ` pair `(box₁, box₂)` lies in a single host `boxHost` of `μ`-value `F`, its
common `μ`-value is at most `F / 2`; given a separate spare host `boxSpare` (`Disjoint`) with
`μ(boxSpare) ≥ F / 2`, `11` (`O(1)`) queries separate the pair onto distinct hosts `(boxHost, boxSpare)`
losing at most another factor `2` in `|v₁ - v₂|`. -/
noncomputable def separateSameHostPair {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (box₁ box₂ boxSpare : ChartSeg) :
    RWTree n (ChartSeg × ChartSeg) :=
  (evalChartInterval W box₁ i_μ wvals_μ).bind fun m_val =>
    (cutChartIntervalBoxes W boxSpare i_μ wvals_μ m_val).bind fun (boxSpPref, _) =>
      (evalChartInterval W box₁ i_v wvals_v).bind fun v₁ =>
        (evalChartInterval W box₂ i_v wvals_v).bind fun v₂ =>
          (evalChartInterval W boxSpPref i_v wvals_v).map fun v_sp =>
            if |v₂ - v_sp| ≤ |v₁ - v_sp| then (box₁, boxSpPref) else (box₂, boxSpPref)

theorem lemma_A4_spare_host_separation {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (box₁ box₂ boxHost boxSpare : ChartSeg)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hbox₁ : box₁.Valid) (hbox₂ : box₂.Valid) (hboxSpare : boxSpare.Valid)
    (hsub₁ : box₁.toSet ⊆ boxHost.toSet)
    (hsub₂ : box₂.toSet ⊆ boxHost.toSet)
    (hdisj12 : Disjoint (W.restrict box₁).toSet (W.restrict box₂).toSet)
    (hdisj_hosts : Disjoint (W.restrict boxHost).toSet (W.restrict boxSpare).toSet)
    (heq_μ : (V i_μ).val (W.restrict box₁).toSet = (V i_μ).val (W.restrict box₂).toSet)
    (hspare_fit : (V i_μ).val (W.restrict boxHost).toSet / 2 ≤
                  (V i_μ).val (W.restrict boxSpare).toSet) :
    RWTree.Spec V
      (fun LR =>
        LR.1.Valid ∧ LR.2.Valid ∧
        LR.1.toSet ⊆ boxHost.toSet ∧ LR.2.toSet ⊆ boxSpare.toSet ∧
        Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
        (V i_μ).val (W.restrict LR.1).toSet = (V i_μ).val (W.restrict LR.2).toSet ∧
        |(V i_v).val (W.restrict box₁).toSet - (V i_v).val (W.restrict box₂).toSet| / 2 ≤
          |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet|)
      11
      (separateSameHostPair W i_μ i_v wvals_μ wvals_v box₁ box₂ boxSpare) := by
  -- Common μ-value is ≤ F / 2 ≤ μ(boxSpare)
  have h2m_le : 2 * (V i_μ).val (W.restrict box₁).toSet ≤
      (V i_μ).val (W.restrict boxHost).toSet := by
    have hunion_sub : (W.restrict box₁).toSet ∪ (W.restrict box₂).toSet ⊆
        (W.restrict boxHost).toSet :=
      Set.union_subset (W.restrict_subset_of_subset hsub₁) (W.restrict_subset_of_subset hsub₂)
    have hsum := (V i_μ).val_mono hunion_sub
    rw [(V i_μ).val_union_disjoint hdisj12 (Chart.measurableSet_toSet _), ← heq_μ] at hsum
    linarith
  have hm_le_spare : (V i_μ).val (W.restrict box₁).toSet ≤
      (V i_μ).val (W.restrict boxSpare).toSet := by
    linarith [hspare_fit]
  unfold separateSameHostPair
  change RWTree.Spec V _ (2 + (3 + (2 + (2 + 2)))) _
  refine (evalChartInterval_spec V W box₁ i_μ wvals_μ hW hw_μ).bind ?_
  intro m_val hm_val
  have hm_nn : 0 ≤ m_val := hm_val ▸ (V i_μ).val_nonneg _
  have hm_fit : m_val ≤ (V i_μ).val (W.restrict boxSpare).toSet := hm_val ▸ hm_le_spare
  refine (cutChartIntervalBoxes_spec V W boxSpare i_μ wvals_μ m_val
    hW hboxSpare hw_μ hm_nn hm_fit).bind ?_
  rintro ⟨boxSpPref, _⟩ ⟨hsp_val, _, _, _, _, hsp_sub, _, _, _, hsp_μ, _⟩
  dsimp only at hsp_val hsp_sub hsp_μ ⊢
  refine (evalChartInterval_spec V W box₁ i_v wvals_v hW hw_v).bind ?_
  intro v₁ hv₁
  refine (evalChartInterval_spec V W box₂ i_v wvals_v hW hw_v).bind ?_
  intro v₂ hv₂
  refine spec_map (evalChartInterval_spec V W boxSpPref i_v wvals_v hW hw_v) ?_
  intro v_sp hv_sp
  have htri : |v₁ - v₂| ≤ |v₁ - v_sp| + |v₂ - v_sp| := by
    have : v₁ - v₂ = (v₁ - v_sp) - (v₂ - v_sp) := by ring
    rw [this]
    exact abs_sub _ _
  split_ifs with hcmp
  · refine ⟨hbox₁, hsp_val, hsub₁, hsp_sub,
      hdisj_hosts.mono (W.restrict_subset_of_subset hsub₁) (W.restrict_subset_of_subset hsp_sub),
      by rw [hsp_μ, hm_val], ?_⟩
    rw [← hv₁, ← hv₂, ← hv_sp]
    linarith
  · refine ⟨hbox₂, hsp_val, hsub₂, hsp_sub,
      hdisj_hosts.mono (W.restrict_subset_of_subset hsub₂) (W.restrict_subset_of_subset hsp_sub),
      by rw [hsp_μ, hm_val, heq_μ], ?_⟩
    rw [← hv₁, ← hv₂, ← hv_sp]
    linarith

/-! ### Part (2) of Lemma A.4: Dyadic Bisection (`res:A.4(2)`, p. 24, lines 1257–1260 & 1275–1280) -/

section DyadicBisectionHelpers

/-- Split recorded `segs` at target `t` in `V i_μ` while simultaneously updating `V i_v`'s
segment values, using `0` queries at an existing join and `2` queries (`1` cut + `1` eval) at an
interior split. -/
noncomputable def cutSegsDual {n : ℕ} (i_μ i_v : Fin n) :
    List ChartSeg → List ℝ → List ℝ → ℝ →
      RWTree n (List ChartSeg × List ℝ × List ℝ × List ChartSeg × List ℝ × List ℝ)
  | [], _, _, _ => .pure ([], [], [], [], [], [])
  | segs, [], _, _ => .pure (segs, [], [], [], [], [])
  | segs, _, [], _ => .pure (segs, [], [], [], [], [])
  | s :: ss, m_s :: ms, v_s :: vs, t =>
      if t ≤ 0 then
        .pure ([], [], [], s :: ss, m_s :: ms, v_s :: vs)
      else if t < m_s then
        (RWTree.askCut i_μ s.a t).bind fun r =>
          let x := max s.a (min r s.b)
          let sp := s.splitAt x
          (RWTree.askEval i_v s.a x).map fun vr =>
            ([sp.1], [t], [vr], sp.2 :: ss, (m_s - t) :: ms, (v_s - vr) :: vs)
      else if t ≤ m_s then
        .pure ([s], [m_s], [v_s], ss, ms, vs)
      else
        (cutSegsDual i_μ i_v ss ms vs (t - m_s)).map
          fun (ls, lm, lv, rs, rm, rv) =>
            (s :: ls, m_s :: lm, v_s :: lv, rs, rm, rv)

/-- `SubSeg s' s₀` records that `s'` was obtained by sub-splitting `s₀`: its endpoints lie within
`[s₀.a, s₀.b]`, and if `s'.b = s₀.b` then `s'` can only be right-closed if `s₀` was right-closed.
This relation is transitive, implies `s'.toSet ⊆ s₀.toSet`, and preserves `ChartSeg.Precedes` on
both sides. -/
def SubSeg (s' s₀ : ChartSeg) : Prop :=
  s₀.a ≤ s'.a ∧ s'.b ≤ s₀.b ∧ (s'.b = s₀.b → s'.rc = true → s₀.rc = true)

lemma SubSeg.refl (s : ChartSeg) : SubSeg s s :=
  ⟨le_rfl, le_rfl, fun _ h => h⟩

lemma SubSeg.trans {s₂ s₁ s₀ : ChartSeg} (h₂₁ : SubSeg s₂ s₁) (h₁₀ : SubSeg s₁ s₀) :
    SubSeg s₂ s₀ := by
  refine ⟨h₁₀.1.trans h₂₁.1, h₂₁.2.1.trans h₁₀.2.1, ?_⟩
  intro heq hrc₂
  have heq₂₁ : s₂.b = s₁.b := le_antisymm h₂₁.2.1 (heq ▸ h₁₀.2.1)
  have heq₁₀ : s₁.b = s₀.b := le_antisymm h₁₀.2.1 (heq₂₁ ▸ heq.symm ▸ le_rfl)
  exact h₁₀.2.2 heq₁₀ (h₂₁.2.2 heq₂₁ hrc₂)

lemma SubSeg.toSet_subset {s' s₀ : ChartSeg} (h : SubSeg s' s₀) :
    s'.toSet ⊆ s₀.toSet := by
  intro x hx
  have hbounds := s'.mem_toSet_bounds hx
  have hxa : s₀.a ≤ x := h.1.trans hbounds.1
  have hxb : x ≤ s₀.b := hbounds.2.trans h.2.1
  unfold ChartSeg.toSet
  cases hrc₀ : s₀.rc
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico]
    refine ⟨hxa, lt_of_le_of_ne hxb ?_⟩
    intro hx_eq
    have hsb_eq : s'.b = s₀.b := le_antisymm h.2.1 (hx_eq ▸ hbounds.2)
    cases hrc' : s'.rc
    · have hlt := s'.mem_toSet_lt_of_rc_false hrc' hx
      linarith
    · have := h.2.2 hsb_eq hrc'
      rw [this] at hrc₀
      cases hrc₀
  · simp only [↓reduceIte, Set.mem_Icc]
    exact ⟨hxa, hxb⟩

lemma SubSeg.precedes {s₁' s₁ s₂' s₂ : ChartSeg}
    (h₁ : SubSeg s₁' s₁) (h₂ : SubSeg s₂' s₂) (hp : ChartSeg.Precedes s₁ s₂) :
    ChartSeg.Precedes s₁' s₂' :=
  (hp.mono_left h₁.2.1 h₁.2.2).mono_right h₂.1

lemma SubSeg.splitAt_fst {s : ChartSeg} {r : ℝ} (hrb : r ≤ s.b) :
    SubSeg (s.splitAt r).1 s :=
  ⟨le_rfl, hrb, fun _ hrc => by cases hrc⟩

lemma SubSeg.splitAt_snd {s : ChartSeg} {r : ℝ} (har : s.a ≤ r) :
    SubSeg (s.splitAt r).2 s :=
  ⟨har, le_rfl, fun _ hrc => hrc⟩

lemma cutSegsDual_spec {n : ℕ} (V : Fin n → CakeValuation) (i_μ i_v : Fin n)
    (segs : List ChartSeg) (μvals vvals : List ℝ) (t : ℝ)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hμ : μvals = segs.map (fun s => (V i_μ).val s.toSet))
    (hv : vvals = segs.map (fun s => (V i_v).val s.toSet))
    (ht0 : 0 ≤ t) (ht1 : t ≤ μvals.sum) :
    RWTree.Spec V
      (fun res =>
        let (ls, lm, lv, rs, rm, rv) := res
        (⟨ls⟩ : Chart).Valid ∧ (⟨rs⟩ : Chart).Valid ∧
        (∀ s₁ ∈ ls, ∀ s₂ ∈ rs, ChartSeg.Precedes s₁ s₂) ∧
        (∀ s' ∈ ls, ∃ s₀ ∈ segs, SubSeg s' s₀) ∧
        (∀ s' ∈ rs, ∃ s₀ ∈ segs, SubSeg s' s₀) ∧
        Disjoint (⟨ls⟩ : Chart).toSet (⟨rs⟩ : Chart).toSet ∧
        (⟨ls⟩ : Chart).toSet ∪ (⟨rs⟩ : Chart).toSet = (⟨segs⟩ : Chart).toSet ∧
        lm = ls.map (fun s => (V i_μ).val s.toSet) ∧
        lv = ls.map (fun s => (V i_v).val s.toSet) ∧
        rm = rs.map (fun s => (V i_μ).val s.toSet) ∧
        rv = rs.map (fun s => (V i_v).val s.toSet) ∧
        lm.sum = t ∧
        rm.sum = μvals.sum - t ∧
        lv.sum + rv.sum = vvals.sum)
      2
      (cutSegsDual i_μ i_v segs μvals vvals t) := by
  induction segs generalizing μvals vvals t with
  | nil =>
      subst hμ hv
      simp only [List.map_nil, List.sum_nil] at ht1
      have ht_eq : t = 0 := le_antisymm ht1 ht0
      subst ht_eq
      dsimp [cutSegsDual]
      exact (.pure ⟨hvalid, hvalid, by simp, by simp, by simp, by simp, by simp,
        rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩ : RWTree.Spec V _ 0 _).mono_budget
        (Nat.zero_le _)
  | cons s ss ih =>
      subst hμ hv
      have hs_val : s.Valid := hvalid.1 s List.mem_cons_self
      have hss_val : (⟨ss⟩ : Chart).Valid := hvalid.tail
      have hprec_ss : ∀ s' ∈ ss, ChartSeg.Precedes s s' := (List.pairwise_cons.mp hvalid.2).1
      simp only [List.map_cons, List.sum_cons] at ht1 ⊢
      set m_s := (V i_μ).val s.toSet
      set ms := ss.map (fun s' => (V i_μ).val s'.toSet)
      set v_s := (V i_v).val s.toSet
      set vs := ss.map (fun s' => (V i_v).val s'.toSet)
      dsimp only [cutSegsDual]
      split_ifs with hle0 hlt hlem
      · have ht_eq : t = 0 := le_antisymm hle0 ht0
        refine (.pure ⟨Chart.empty_valid, hvalid, by simp, by simp, ?_, by simp, by simp,
          rfl, rfl, rfl, rfl, by simp [ht_eq], by simp [ht_eq, m_s, ms],
          by simp [v_s, vs]⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
        intro s' hs'
        exact ⟨s', hs', SubSeg.refl s'⟩
      · have hm_s_icc : m_s = (V i_μ).val (Set.Icc s.a s.b) := s.val_toSet (V i_μ) hs_val.2.1
        have ht_le_a1 : t ≤ (V i_μ).val (Set.Icc s.a 1) := by
          refine hlt.le.trans ?_
          rw [hm_s_icc]
          exact (V i_μ).val_mono (Set.Icc_subset_Icc_right hs_val.2.2)
        change RWTree.Spec V _ (1 + 1) _
        refine (RWTree.Spec.askCut i_μ hs_val.1 (hs_val.2.1.trans hs_val.2.2) ht0 ht_le_a1).bind ?_
        rintro r ⟨har, _, hval_r⟩
        have hrb : r ≤ s.b := by
          by_contra hnot
          have hgt : s.b < r := lt_of_not_ge hnot
          have hle_val : m_s ≤ t := by
            rw [hm_s_icc, ← hval_r]
            exact (V i_μ).val_mono (Set.Icc_subset_Icc_right hgt.le)
          exact (not_le_of_gt hlt) hle_val
        have hx_eq : max s.a (min r s.b) = r := by
          rw [min_eq_left hrb, max_eq_right har]
        rw [hx_eq]
        have hsp_val := ChartSeg.splitAt_valid hs_val har hrb
        refine spec_map (RWTree.Spec.askEval (V := V) i_v hs_val.1 har hsp_val.1.2.2) ?_
        intro vr hvr
        have hL_val : (⟨[(s.splitAt r).1]⟩ : Chart).Valid := by
          simp [Chart.Valid, hsp_val.1]
        have hR_val : (⟨(s.splitAt r).2 :: ss⟩ : Chart).Valid := by
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hss_val.2⟩⟩
          · intro s' hs'
            rcases List.mem_cons.mp hs' with rfl | hmem
            · exact hsp_val.2
            · exact hss_val.1 s' hmem
          · intro s' hs'
            exact (hprec_ss s' hs').mono_left le_rfl (fun _ h => h)
        have hLR_prec : ∀ s₁ ∈ [(s.splitAt r).1], ∀ s₂ ∈ (s.splitAt r).2 :: ss,
            ChartSeg.Precedes s₁ s₂ := by
          intro s₁ hs₁ s₂ hs₂
          simp only [List.mem_singleton] at hs₁
          rw [hs₁]
          rcases List.mem_cons.mp hs₂ with rfl | hmem
          · exact s.splitAt_precedes r
          · exact (s.splitAt_precedes r).trans_of_valid hsp_val.2.2.1
              ((hprec_ss s₂ hmem).mono_left le_rfl (fun _ h => h))
        have hsp1_μ : (V i_μ).val (s.splitAt r).1.toSet = t := by
          rw [(s.splitAt r).1.val_toSet (V i_μ) har]; exact hval_r
        have hsp2_μ : (V i_μ).val (s.splitAt r).2.toSet = m_s - t := by
          have hunion := ChartSeg.splitAt_union har hrb
          have hdisj := s.splitAt_disjoint r
          have hsum : m_s = (V i_μ).val (s.splitAt r).1.toSet + (V i_μ).val (s.splitAt r).2.toSet := by
            dsimp [m_s]
            rw [← hunion, (V i_μ).val_union_disjoint hdisj (s.splitAt r).2.measurableSet_toSet]
          linarith
        have hsp1_v : (V i_v).val (s.splitAt r).1.toSet = vr := by
          rw [(s.splitAt r).1.val_toSet (V i_v) har]; exact hvr.symm
        have hsp2_v : (V i_v).val (s.splitAt r).2.toSet = v_s - vr := by
          have hunion := ChartSeg.splitAt_union har hrb
          have hdisj := s.splitAt_disjoint r
          have hsum : v_s = (V i_v).val (s.splitAt r).1.toSet + (V i_v).val (s.splitAt r).2.toSet := by
            dsimp [v_s]
            rw [← hunion, (V i_v).val_union_disjoint hdisj (s.splitAt r).2.measurableSet_toSet]
          linarith
        refine ⟨hL_val, hR_val, hLR_prec, ?_, ?_,
          Chart.disjoint_of_precedes_lists hLR_prec, ?_,
          by simp [hsp1_μ], by simp [hsp1_v],
          by simp [hsp2_μ, ms], by simp [hsp2_v, vs],
          by simp, by simp; ring, by simp; ring⟩
        · intro s' hs'
          simp only [List.mem_singleton] at hs'
          rw [hs']; exact ⟨s, List.mem_cons_self, SubSeg.splitAt_fst hrb⟩
        · intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact ⟨s, List.mem_cons_self, SubSeg.splitAt_snd har⟩
          · exact ⟨s', List.mem_cons_of_mem _ hmem, SubSeg.refl s'⟩
        · simp only [Chart.toSet_cons, Chart.toSet_nil, Set.union_empty]
          rw [← Set.union_assoc, ChartSeg.splitAt_union har hrb]
      · have ht_eq : t = m_s := le_antisymm hlem (le_of_not_gt hlt)
        have hL_val : (⟨[s]⟩ : Chart).Valid := by simp [Chart.Valid, hs_val]
        have hLR_prec : ∀ s₁ ∈ [s], ∀ s₂ ∈ ss, ChartSeg.Precedes s₁ s₂ := by
          intro s₁ hs₁ s₂ hs₂
          simp only [List.mem_singleton] at hs₁
          rw [hs₁]; exact hprec_ss s₂ hs₂
        refine (.pure ⟨hL_val, hss_val, hLR_prec, ?_, ?_,
          Chart.disjoint_of_precedes_lists hLR_prec, by simp,
          rfl, rfl, rfl, rfl,
          by simp [ht_eq], by simp [ht_eq], by simp⟩ : RWTree.Spec V _ 0 _).mono_budget
          (Nat.zero_le _)
        · intro s' hs'
          simp only [List.mem_singleton] at hs'
          rw [hs']; exact ⟨s, List.mem_cons_self, SubSeg.refl s⟩
        · intro s' hs'
          exact ⟨s', List.mem_cons_of_mem _ hs', SubSeg.refl s'⟩
      · have hgt : m_s < t := lt_of_not_ge hlem
        have ht'_nn : 0 ≤ t - m_s := sub_nonneg.mpr hgt.le
        have ht'_le : t - m_s ≤ ms.sum := by linarith
        refine spec_map (ih ms vs (t - m_s) hss_val rfl rfl ht'_nn ht'_le) ?_
        rintro ⟨ls, lm, lv, rs, rm, rv⟩
          ⟨hL, hR, hLR_prec, hLsub, hRsub, _, hunion, hlm, hlv, hrm, hrv, hlm_s, hrm_s, hlv_s⟩
        have hs_prec_L : ∀ s' ∈ ls, ChartSeg.Precedes s s' := by
          intro s' hs'
          rcases hLsub s' hs' with ⟨s₀, hs₀, hsub⟩
          exact (hprec_ss s₀ hs₀).mono_right hsub.1
        have hs_prec_R : ∀ s' ∈ rs, ChartSeg.Precedes s s' := by
          intro s' hs'
          rcases hRsub s' hs' with ⟨s₀, hs₀, hsub⟩
          exact (hprec_ss s₀ hs₀).mono_right hsub.1
        have hL'_val : (⟨s :: ls⟩ : Chart).Valid := by
          refine ⟨?_, List.pairwise_cons.mpr ⟨hs_prec_L, hL.2⟩⟩
          intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact hs_val
          · exact hL.1 s' hmem
        have hLR'_prec : ∀ s₁ ∈ s :: ls, ∀ s₂ ∈ rs, ChartSeg.Precedes s₁ s₂ := by
          intro s₁ hs₁ s₂ hs₂
          rcases List.mem_cons.mp hs₁ with rfl | hmem
          · exact hs_prec_R s₂ hs₂
          · exact hLR_prec s₁ hmem s₂ hs₂
        refine ⟨hL'_val, hR, hLR'_prec, ?_, ?_,
          Chart.disjoint_of_precedes_lists hLR'_prec,
          by simp only [Chart.toSet_cons, Set.union_assoc, hunion],
          by simp [hlm, m_s], by simp [hlv, v_s], hrm, hrv,
          by simp [hlm_s], by rw [hrm_s]; ring, by simp; linarith⟩
        · intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact ⟨s', List.mem_cons_self, SubSeg.refl s'⟩
          · rcases hLsub s' hmem with ⟨s₀, hs₀, hsub⟩
            exact ⟨s₀, List.mem_cons_of_mem _ hs₀, hsub⟩
        · intro s' hs'
          rcases hRsub s' hs' with ⟨s₀, hs₀, hsub⟩
          exact ⟨s₀, List.mem_cons_of_mem _ hs₀, hsub⟩

/-- Recursive dyadic bisection on recorded segments `(segs, μvals, vvals)` for fraction
`y = m / 2^s ∈ [0, 1]` (`wantLow = true` for `v(S) ≤ y * v(T)`, `false` for `v(S) ≥ y * v(T)`),
using at most `2 * s` (`≤ 3 * s`) individual Robertson–Webb queries. -/
noncomputable def dyadicSegsAux {n : ℕ} (i_μ i_v : Fin n) (wantLow : Bool) :
    ℕ → ℕ → List ChartSeg → List ℝ → List ℝ → RWTree n (List ChartSeg)
  | s, m, segs, μvals, vvals =>
      if m = 0 then
        .pure []
      else if 2 ^ s ≤ m then
        .pure segs
      else
        match s with
        | 0 => .pure segs
        | s' + 1 =>
            (cutSegsDual i_μ i_v segs μvals vvals (μvals.sum / 2)).bind
              fun (ls, lm, lv, rs, rm, rv) =>
                let leftChosen := if wantLow then decide (lv.sum ≤ rv.sum) else decide (rv.sum ≤ lv.sum)
                if m ≤ 2 ^ s' then
                  if leftChosen then
                    dyadicSegsAux i_μ i_v wantLow s' m ls lm lv
                  else
                    dyadicSegsAux i_μ i_v wantLow s' m rs rm rv
                else
                  let m' := m - 2 ^ s'
                  if leftChosen then
                    (dyadicSegsAux i_μ i_v wantLow s' m' rs rm rv).map fun subR => ls ++ subR
                  else
                    (dyadicSegsAux i_μ i_v wantLow s' m' ls lm lv).map fun subL => subL ++ rs

lemma dyadicSegsAux_spec {n : ℕ} (V : Fin n → CakeValuation) (i_μ i_v : Fin n)
    (wantLow : Bool) (s m : ℕ)
    (segs : List ChartSeg) (μvals vvals : List ℝ)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hμ : μvals = segs.map (fun s' => (V i_μ).val s'.toSet))
    (hv : vvals = segs.map (fun s' => (V i_v).val s'.toSet))
    (hm_le : m ≤ 2 ^ s) :
    let y : ℝ := (m : ℝ) / (2 : ℝ) ^ s
    RWTree.Spec V
      (fun S =>
        (⟨S⟩ : Chart).Valid ∧
        (⟨S⟩ : Chart).toSet ⊆ (⟨segs⟩ : Chart).toSet ∧
        (∀ s' ∈ S, ∃ s₀ ∈ segs, SubSeg s' s₀) ∧
        (V i_μ).val (⟨S⟩ : Chart).toSet = y * μvals.sum ∧
        (if wantLow then
          (V i_v).val (⟨S⟩ : Chart).toSet ≤ y * vvals.sum
         else
          y * vvals.sum ≤ (V i_v).val (⟨S⟩ : Chart).toSet))
      (2 * s)
      (dyadicSegsAux i_μ i_v wantLow s m segs μvals vvals) := by
  induction s generalizing m segs μvals vvals with
  | zero =>
      dsimp only
      rw [dyadicSegsAux]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        subst hm0
        exact (.pure ⟨Chart.empty_valid, by simp, by simp,
          by simp, by cases wantLow <;> simp⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · have hm1 : m = 1 := by simp only [pow_zero] at hm_le; omega
        subst hm1
        simp only [hm0, pow_zero, le_refl, ↓reduceIte]
        have hval_μ : (V i_μ).val (⟨segs⟩ : Chart).toSet = μvals.sum := by
          rw [hvalid.val_toSet (V i_μ), hμ]
        have hval_v : (V i_v).val (⟨segs⟩ : Chart).toSet = vvals.sum := by
          rw [hvalid.val_toSet (V i_v), hv]
        refine (.pure ⟨hvalid, Set.Subset.rfl, fun s' hs' => ⟨s', hs', SubSeg.refl s'⟩,
          by simp [hval_μ], by cases wantLow <;> simp [hval_v]⟩ :
          RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
  | succ s' ih =>
      dsimp only
      rw [dyadicSegsAux]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        subst hm0
        exact (.pure ⟨Chart.empty_valid, by simp, by simp,
          by simp, by cases wantLow <;> simp⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · by_cases hfull : 2 ^ (s' + 1) ≤ m
        · simp only [hm0, hfull, ↓reduceIte]
          have hmeq : m = 2 ^ (s' + 1) := le_antisymm hm_le hfull
          have hy1 : ((m : ℝ) / (2 : ℝ) ^ (s' + 1)) = 1 := by
            rw [hmeq, Nat.cast_pow, Nat.cast_ofNat]
            exact div_self (pow_ne_zero _ (by norm_num))
          have hval_μ : (V i_μ).val (⟨segs⟩ : Chart).toSet = μvals.sum := by
            rw [hvalid.val_toSet (V i_μ), hμ]
          have hval_v : (V i_v).val (⟨segs⟩ : Chart).toSet = vvals.sum := by
            rw [hvalid.val_toSet (V i_v), hv]
          refine (.pure ⟨hvalid, Set.Subset.rfl, fun s' hs' => ⟨s', hs', SubSeg.refl s'⟩,
            by rw [hy1, one_mul, hval_μ],
            by cases wantLow <;> simp [hy1, hval_v]⟩ :
            RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
        · simp only [hm0, hfull, ↓reduceIte]
          have hμ_nn : 0 ≤ μvals.sum := by
            rw [hμ]
            refine List.sum_nonneg ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨s₀, _, rfl⟩
            exact (V i_μ).val_nonneg _
          have ht_nn : 0 ≤ μvals.sum / 2 := by linarith
          have ht_le : μvals.sum / 2 ≤ μvals.sum := by linarith
          have hbud : 2 + 2 * s' ≤ 2 * (s' + 1) := by omega
          refine ((cutSegsDual_spec V i_μ i_v segs μvals vvals (μvals.sum / 2)
            hvalid hμ hv ht_nn ht_le).bind ?_).mono_budget hbud
          rintro ⟨ls, lm, lv, rs, rm, rv⟩
            ⟨hL, hR, hLR_prec, hLsub, hRsub, _, _, hlm, hlv, hrm, hrv, hlm_s, hrm_s, hlv_s⟩
          dsimp only
          set y : ℝ := (m : ℝ) / (2 : ℝ) ^ (s' + 1)
          have hy_nn : 0 ≤ y := div_nonneg (Nat.cast_nonneg m) (pow_nonneg (by norm_num) _)
          have hy_le1 : y ≤ 1 := by
            dsimp [y]
            rw [div_le_one (by positivity)]
            exact_mod_cast hm_le
          have hrm_half : rm.sum = μvals.sum / 2 := by linarith
          have hsub_to_segs : ∀ {S : List ChartSeg},
              (∀ s₁ ∈ S, ∃ s₀ ∈ segs, SubSeg s₁ s₀) →
              (⟨S⟩ : Chart).toSet ⊆ (⟨segs⟩ : Chart).toSet := by
            intro S hS x hx
            simp only [Chart.toSet, Set.mem_iUnion, exists_prop] at hx ⊢
            rcases hx with ⟨s₁, hs₁, hxs₁⟩
            rcases hS s₁ hs₁ with ⟨s₀, hs₀, hsub⟩
            exact ⟨s₀, hs₀, hsub.toSet_subset hxs₁⟩
          by_cases hm_half : m ≤ 2 ^ s'
          · -- Case `m ≤ 2 ^ s'`: recurse into a single half (`y' = 2 * y`)
            simp only [hm_half, ↓reduceIte]
            have hy' : ((m : ℝ) / (2 : ℝ) ^ s') = 2 * y := by
              dsimp [y]
              rw [pow_succ]
              ring
            cases wantLow
            · -- wantLow = false
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hchoose : decide (rv.sum ≤ lv.sum) = true
              · simp only [hchoose, ↓reduceIte]
                have hcmp : rv.sum ≤ lv.sum := of_decide_eq_true hchoose
                refine (ih m ls lm lv hL hlm hlv hm_half).mono_post ?_
                rintro S ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                have hS_segs : ∀ s₁ ∈ S, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := fun s₁ hs₁ => by
                  rcases hS_sub s₁ hs₁ with ⟨s₂, hs₂, h12⟩
                  rcases hLsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                  exact ⟨s₀, hs₀, h12.trans h20⟩
                refine ⟨hS_val, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [hS_μ, hy', hlm_s]; ring
                · rw [hy'] at hS_v
                  have : y * vvals.sum ≤ (2 * y) * lv.sum := by
                    have hdiff : (2 * y) * lv.sum - y * vvals.sum = y * (lv.sum - rv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact this.trans hS_v
              · simp only [hchoose]
                have hcmp : lv.sum ≤ rv.sum := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine (ih m rs rm rv hR hrm hrv hm_half).mono_post ?_
                rintro S ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                have hS_segs : ∀ s₁ ∈ S, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := fun s₁ hs₁ => by
                  rcases hS_sub s₁ hs₁ with ⟨s₂, hs₂, h12⟩
                  rcases hRsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                  exact ⟨s₀, hs₀, h12.trans h20⟩
                refine ⟨hS_val, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [hS_μ, hy', hrm_half]; ring
                · rw [hy'] at hS_v
                  have : y * vvals.sum ≤ (2 * y) * rv.sum := by
                    have hdiff : (2 * y) * rv.sum - y * vvals.sum = y * (rv.sum - lv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact this.trans hS_v
            · -- wantLow = true
              simp only [↓reduceIte]
              by_cases hchoose : decide (lv.sum ≤ rv.sum) = true
              · simp only [hchoose, ↓reduceIte]
                have hcmp : lv.sum ≤ rv.sum := of_decide_eq_true hchoose
                refine (ih m ls lm lv hL hlm hlv hm_half).mono_post ?_
                rintro S ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                have hS_segs : ∀ s₁ ∈ S, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := fun s₁ hs₁ => by
                  rcases hS_sub s₁ hs₁ with ⟨s₂, hs₂, h12⟩
                  rcases hLsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                  exact ⟨s₀, hs₀, h12.trans h20⟩
                refine ⟨hS_val, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [hS_μ, hy', hlm_s]; ring
                · rw [hy'] at hS_v
                  have : (2 * y) * lv.sum ≤ y * vvals.sum := by
                    have hdiff : y * vvals.sum - (2 * y) * lv.sum = y * (rv.sum - lv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact hS_v.trans this
              · simp only [hchoose]
                have hcmp : rv.sum ≤ lv.sum := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine (ih m rs rm rv hR hrm hrv hm_half).mono_post ?_
                rintro S ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                have hS_segs : ∀ s₁ ∈ S, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := fun s₁ hs₁ => by
                  rcases hS_sub s₁ hs₁ with ⟨s₂, hs₂, h12⟩
                  rcases hRsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                  exact ⟨s₀, hs₀, h12.trans h20⟩
                refine ⟨hS_val, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [hS_μ, hy', hrm_half]; ring
                · rw [hy'] at hS_v
                  have : (2 * y) * rv.sum ≤ y * vvals.sum := by
                    have hdiff : y * vvals.sum - (2 * y) * rv.sum = y * (lv.sum - rv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact hS_v.trans this
          · -- Case `2 ^ s' < m`: keep one full half and recurse with `m' = m - 2 ^ s'` (`y' = 2 * y - 1`)
            simp only [hm_half, ↓reduceIte]
            have hm_gt : 2 ^ s' < m := lt_of_not_ge hm_half
            have hm'_le : m - 2 ^ s' ≤ 2 ^ s' := by
              rw [pow_succ] at hm_le
              omega
            have hy' : (((m - 2 ^ s' : ℕ) : ℝ) / (2 : ℝ) ^ s') = 2 * y - 1 := by
              rw [Nat.cast_sub hm_gt.le, Nat.cast_pow, Nat.cast_ofNat]
              dsimp [y]
              have h2ne : (2 : ℝ) ^ s' ≠ 0 := pow_ne_zero _ (by norm_num)
              rw [pow_succ, sub_div, div_self h2ne]
              ring
            have hL_val_μ : (V i_μ).val (⟨ls⟩ : Chart).toSet = lm.sum := by
              rw [hL.val_toSet (V i_μ), hlm]
            have hR_val_μ : (V i_μ).val (⟨rs⟩ : Chart).toSet = rm.sum := by
              rw [hR.val_toSet (V i_μ), hrm]
            have hL_val_v : (V i_v).val (⟨ls⟩ : Chart).toSet = lv.sum := by
              rw [hL.val_toSet (V i_v), hlv]
            have hR_val_v : (V i_v).val (⟨rs⟩ : Chart).toSet = rv.sum := by
              rw [hR.val_toSet (V i_v), hrv]
            cases wantLow
            · -- wantLow = false
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hchoose : decide (rv.sum ≤ lv.sum) = true
              · -- keep `ls`, recurse on `rs`
                simp only [hchoose, ↓reduceIte]
                have hcmp : rv.sum ≤ lv.sum := of_decide_eq_true hchoose
                refine spec_map (ih (m - 2 ^ s') rs rm rv hR hrm hrv hm'_le) ?_
                rintro subR ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                have hprec_app : ∀ s₁ ∈ ls, ∀ s₂ ∈ subR, ChartSeg.Precedes s₁ s₂ := by
                  intro s₁ hs₁ s₂ hs₂
                  rcases hS_sub s₂ hs₂ with ⟨s₂₀, hs₂₀, hsub₂⟩
                  exact SubSeg.precedes (SubSeg.refl s₁) hsub₂ (hLR_prec s₁ hs₁ s₂₀ hs₂₀)
                have hdisj_app := Chart.disjoint_of_precedes_lists hprec_app
                have hS_segs : ∀ s₁ ∈ ls ++ subR, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := by
                  intro s₁ hs₁
                  rcases List.mem_append.mp hs₁ with h1 | h2
                  · exact hLsub s₁ h1
                  · rcases hS_sub s₁ h2 with ⟨s₂, hs₂, h12⟩
                    rcases hRsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                    exact ⟨s₀, hs₀, h12.trans h20⟩
                refine ⟨Chart.Valid.append hL hS_val hprec_app, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [Chart.toSet_append,
                    (V i_μ).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hL_val_μ, hS_μ, hy', hlm_s, hrm_half]
                  ring
                · rw [Chart.toSet_append,
                    (V i_v).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hL_val_v]
                  rw [hy'] at hS_v
                  have : y * vvals.sum ≤ lv.sum + (2 * y - 1) * rv.sum := by
                    have hdiff : (lv.sum + (2 * y - 1) * rv.sum) - y * vvals.sum =
                        (1 - y) * (lv.sum - rv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  linarith
              · -- recurse on `ls`, keep `rs`
                simp only [hchoose]
                have hcmp : lv.sum ≤ rv.sum := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine spec_map (ih (m - 2 ^ s') ls lm lv hL hlm hlv hm'_le) ?_
                rintro subL ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                have hprec_app : ∀ s₁ ∈ subL, ∀ s₂ ∈ rs, ChartSeg.Precedes s₁ s₂ := by
                  intro s₁ hs₁ s₂ hs₂
                  rcases hS_sub s₁ hs₁ with ⟨s₁₀, hs₁₀, hsub₁⟩
                  exact SubSeg.precedes hsub₁ (SubSeg.refl s₂) (hLR_prec s₁₀ hs₁₀ s₂ hs₂)
                have hdisj_app := Chart.disjoint_of_precedes_lists hprec_app
                have hS_segs : ∀ s₁ ∈ subL ++ rs, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := by
                  intro s₁ hs₁
                  rcases List.mem_append.mp hs₁ with h1 | h2
                  · rcases hS_sub s₁ h1 with ⟨s₂, hs₂, h12⟩
                    rcases hLsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                    exact ⟨s₀, hs₀, h12.trans h20⟩
                  · exact hRsub s₁ h2
                refine ⟨Chart.Valid.append hS_val hR hprec_app, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [Chart.toSet_append,
                    (V i_μ).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hS_μ, hR_val_μ, hy', hlm_s, hrm_half]
                  ring
                · rw [Chart.toSet_append,
                    (V i_v).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hR_val_v]
                  rw [hy'] at hS_v
                  have : y * vvals.sum ≤ (2 * y - 1) * lv.sum + rv.sum := by
                    have hdiff : ((2 * y - 1) * lv.sum + rv.sum) - y * vvals.sum =
                        (1 - y) * (rv.sum - lv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  linarith
            · -- wantLow = true
              simp only [↓reduceIte]
              by_cases hchoose : decide (lv.sum ≤ rv.sum) = true
              · -- keep `ls`, recurse on `rs`
                simp only [hchoose, ↓reduceIte]
                have hcmp : lv.sum ≤ rv.sum := of_decide_eq_true hchoose
                refine spec_map (ih (m - 2 ^ s') rs rm rv hR hrm hrv hm'_le) ?_
                rintro subR ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                have hprec_app : ∀ s₁ ∈ ls, ∀ s₂ ∈ subR, ChartSeg.Precedes s₁ s₂ := by
                  intro s₁ hs₁ s₂ hs₂
                  rcases hS_sub s₂ hs₂ with ⟨s₂₀, hs₂₀, hsub₂⟩
                  exact SubSeg.precedes (SubSeg.refl s₁) hsub₂ (hLR_prec s₁ hs₁ s₂₀ hs₂₀)
                have hdisj_app := Chart.disjoint_of_precedes_lists hprec_app
                have hS_segs : ∀ s₁ ∈ ls ++ subR, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := by
                  intro s₁ hs₁
                  rcases List.mem_append.mp hs₁ with h1 | h2
                  · exact hLsub s₁ h1
                  · rcases hS_sub s₁ h2 with ⟨s₂, hs₂, h12⟩
                    rcases hRsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                    exact ⟨s₀, hs₀, h12.trans h20⟩
                refine ⟨Chart.Valid.append hL hS_val hprec_app, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [Chart.toSet_append,
                    (V i_μ).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hL_val_μ, hS_μ, hy', hlm_s, hrm_half]
                  ring
                · rw [Chart.toSet_append,
                    (V i_v).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hL_val_v]
                  rw [hy'] at hS_v
                  have : lv.sum + (2 * y - 1) * rv.sum ≤ y * vvals.sum := by
                    have hdiff : y * vvals.sum - (lv.sum + (2 * y - 1) * rv.sum) =
                        (1 - y) * (rv.sum - lv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  linarith
              · -- recurse on `ls`, keep `rs`
                simp only [hchoose]
                have hcmp : rv.sum ≤ lv.sum := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine spec_map (ih (m - 2 ^ s') ls lm lv hL hlm hlv hm'_le) ?_
                rintro subL ⟨hS_val, _, hS_sub, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                have hprec_app : ∀ s₁ ∈ subL, ∀ s₂ ∈ rs, ChartSeg.Precedes s₁ s₂ := by
                  intro s₁ hs₁ s₂ hs₂
                  rcases hS_sub s₁ hs₁ with ⟨s₁₀, hs₁₀, hsub₁⟩
                  exact SubSeg.precedes hsub₁ (SubSeg.refl s₂) (hLR_prec s₁₀ hs₁₀ s₂ hs₂)
                have hdisj_app := Chart.disjoint_of_precedes_lists hprec_app
                have hS_segs : ∀ s₁ ∈ subL ++ rs, ∃ s₀ ∈ segs, SubSeg s₁ s₀ := by
                  intro s₁ hs₁
                  rcases List.mem_append.mp hs₁ with h1 | h2
                  · rcases hS_sub s₁ h1 with ⟨s₂, hs₂, h12⟩
                    rcases hLsub s₂ hs₂ with ⟨s₀, hs₀, h20⟩
                    exact ⟨s₀, hs₀, h12.trans h20⟩
                  · exact hRsub s₁ h2
                refine ⟨Chart.Valid.append hS_val hR hprec_app, hsub_to_segs hS_segs, hS_segs, ?_, ?_⟩
                · rw [Chart.toSet_append,
                    (V i_μ).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hS_μ, hR_val_μ, hy', hlm_s, hrm_half]
                  ring
                · rw [Chart.toSet_append,
                    (V i_v).val_union_disjoint hdisj_app (Chart.measurableSet_toSet _),
                    hR_val_v]
                  rw [hy'] at hS_v
                  have : (2 * y - 1) * lv.sum + rv.sum ≤ y * vvals.sum := by
                    have hdiff : y * vvals.sum - ((2 * y - 1) * lv.sum + rv.sum) =
                        (1 - y) * (lv.sum - rv.sum) := by
                      rw [← hlv_s]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  linarith

end DyadicBisectionHelpers

/-- `RWTree` subroutine for **Lemma A.4 Part (2)** (`res:A.4(2)`, p. 24, lines 1257–1260):
on a recorded chart `T` (`μ(T) > 0`), for `y = m / 2^s ∈ [0, 1]` (`m ≤ 2^s`), at most `s`
bisections (`≤ 2 * s ≤ 3 * s` individual queries) produce a valid subchart `S ⊆ T` worth
`y * μ(T)` to `μ` and at most `y * v(T)` (when `wantLow = true`) or at least `y * v(T)` (when
`wantLow = false`) to `v`. -/
noncomputable def dyadicChartSubset {n : ℕ} (T : Chart) (i_μ i_v : Fin n)
    (tvals_μ tvals_v : List ℝ) (s m : ℕ) (wantLow : Bool) : RWTree n Chart :=
  (dyadicSegsAux i_μ i_v wantLow s m T.segs tvals_μ tvals_v).map Chart.mk

/-- **Lemma A.4 Part (2): Dyadic fraction on a recorded chart** (`res:A.4(2)`, p. 24,
lines 1257–1260 & 1275–1280).

For `y = m / 2^s ∈ [0, 1]` (`m ≤ 2^s`) and a recorded chart `T`, at most `s` bisections
(`2 * s ≤ 3 * s` individual Robertson–Webb queries) produce a valid subchart `S` (`S.toSet ⊆ T.toSet`,
hence an `IsCakeBundle`) with `(V i_μ).val S.toSet = y * (V i_μ).val T.toSet` and
`(V i_v).val S.toSet ≤ y * (V i_v).val T.toSet` (when `wantLow = true`) or
`(V i_v).val S.toSet ≥ y * (V i_v).val T.toSet` (when `wantLow = false`). -/
theorem lemma_A4_part2_dyadic_chart {n : ℕ} (V : Fin n → CakeValuation)
    (T : Chart) (hT : T.Valid)
    (i_μ i_v : Fin n) (tvals_μ tvals_v : List ℝ)
    (ht_μ : tvals_μ = T.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (ht_v : tvals_v = T.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (s m : ℕ) (hm_le : m ≤ 2 ^ s) (wantLow : Bool) :
    let y : ℝ := (m : ℝ) / (2 : ℝ) ^ s
    RWTree.Spec V
      (fun S =>
        S.Valid ∧
        IsCakeBundle S.toSet ∧
        S.toSet ⊆ T.toSet ∧
        (V i_μ).val S.toSet = y * (V i_μ).val T.toSet ∧
        (if wantLow then
          (V i_v).val S.toSet ≤ y * (V i_v).val T.toSet
         else
          y * (V i_v).val T.toSet ≤ (V i_v).val S.toSet))
      (2 * s)
      (dyadicChartSubset T i_μ i_v tvals_μ tvals_v s m wantLow) := by
  have ht_μ_set : tvals_μ = T.segs.map (fun s' => (V i_μ).val s'.toSet) := by
    rw [ht_μ]
    refine List.map_congr_left fun s' hs' => ?_
    exact (s'.val_toSet (V i_μ) (hT.1 s' hs').2.1).symm
  have ht_v_set : tvals_v = T.segs.map (fun s' => (V i_v).val s'.toSet) := by
    rw [ht_v]
    refine List.map_congr_left fun s' hs' => ?_
    exact (s'.val_toSet (V i_v) (hT.1 s' hs').2.1).symm
  have hT_val_μ : (V i_μ).val T.toSet = tvals_μ.sum := by
    rw [hT.val_toSet_Icc (V i_μ), ht_μ]
  have hT_val_v : (V i_v).val T.toSet = tvals_v.sum := by
    rw [hT.val_toSet_Icc (V i_v), ht_v]
  unfold dyadicChartSubset
  refine spec_map (dyadicSegsAux_spec V i_μ i_v wantLow s m T.segs tvals_μ tvals_v
    hT ht_μ_set ht_v_set hm_le) ?_
  rintro S ⟨hS_val, hS_sub, _, hS_μ, hS_v⟩
  refine ⟨hS_val, hS_val.isCakeBundle, ?_, ?_, ?_⟩
  · simpa using hS_sub
  · rw [hT_val_μ]; exact hS_μ
  · rw [hT_val_v]; exact hS_v

/-! ### Single-Interval (`y = 2^{-s}`) and Multi-Run (`y = m / 2^s`) Dyadic Bisection -/

section SingleAndMultiRunDyadicHelpers

private lemma valid_chart_getLast_eq_or_precedes :
    ∀ {l : List ChartSeg} (hl : l ≠ []),
      (⟨l⟩ : Chart).Valid →
      ∀ s₁ ∈ l, s₁ = l.getLast hl ∨ ChartSeg.Precedes s₁ (l.getLast hl)
  | [], hl, _, _, _ => False.elim (hl rfl)
  | [s], _, _, s₁, hs₁ => by
      simp only [List.mem_singleton] at hs₁
      exact Or.inl hs₁
  | s :: s₂ :: ss, _, hval, s₁, hs₁ => by
      have hne' : s₂ :: ss ≠ [] := List.cons_ne_nil _ _
      have hlast_eq : (s :: s₂ :: ss).getLast (List.cons_ne_nil _ _) = (s₂ :: ss).getLast hne' :=
        List.getLast_cons hne'
      rw [hlast_eq]
      rcases List.mem_cons.mp hs₁ with rfl | hmem
      · exact Or.inr ((List.pairwise_cons.mp hval.2).1 _ (List.getLast_mem hne'))
      · exact valid_chart_getLast_eq_or_precedes hne' hval.tail s₁ hmem

private lemma valid_chart_head_eq_or_precedes :
    ∀ {l : List ChartSeg} (hl : l ≠ []),
      (⟨l⟩ : Chart).Valid →
      ∀ s₂ ∈ l, s₂ = l.head hl ∨ ChartSeg.Precedes (l.head hl) s₂
  | [], hl, _, _, _ => False.elim (hl rfl)
  | s :: ss, _, hval, s₂, hs₂ => by
      rcases List.mem_cons.mp hs₂ with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr ((List.pairwise_cons.mp hval.2).1 s₂ hmem)

private lemma eq_of_subset_of_union_eq_of_disjoint {α : Type*} {A B C D : Set α}
    (hAC : A ⊆ C) (hBD : B ⊆ D) (hU : A ∪ B = C ∪ D) (hCD : Disjoint C D) :
    A = C ∧ B = D := by
  constructor
  · refine Set.Subset.antisymm hAC fun x hxC => ?_
    have hxU : x ∈ A ∪ B := hU.symm ▸ Or.inl hxC
    rcases hxU with hxA | hxB
    · exact hxA
    · exact False.elim (Set.disjoint_left.mp hCD hxC (hBD hxB))
  · refine Set.Subset.antisymm hBD fun x hxD => ?_
    have hxU : x ∈ A ∪ B := hU.symm ▸ Or.inr hxD
    rcases hxU with hxA | hxB
    · exact False.elim (Set.disjoint_left.mp hCD (hAC hxA) hxD)
    · exact hxB

/-- Recursive single-interval dyadic bisection (`y = 2^{-s}`) tracking both the bounding `box` on
`W` and the recorded segments `(segs, μvals, vvals)` of `W.restrict box`, using at most `2 * s`
(`≤ 3 * s`) Robertson–Webb queries. -/
noncomputable def dyadicSingleIntervalAux {n : ℕ} (i_μ i_v : Fin n) (wantLow : Bool) :
    ℕ → ChartSeg → List ChartSeg → List ℝ → List ℝ → RWTree n ChartSeg
  | 0, box, _, _, _ => .pure box
  | s' + 1, box, segs, μvals, vvals =>
      (cutSegsDual i_μ i_v segs μvals vvals (μvals.sum / 2)).bind
        fun (ls, lm, lv, rs, rm, rv) =>
          let x : ℝ :=
            match ls.getLast?, rs.head? with
            | some sL, some sR => if sL.rc then (sL.b + sR.a) / 2 else sL.b
            | _, _ => box.a
          let sp := box.splitAt x
          let leftChosen := if wantLow then decide (lv.sum ≤ rv.sum) else decide (rv.sum ≤ lv.sum)
          if leftChosen then
            dyadicSingleIntervalAux i_μ i_v wantLow s' sp.1 ls lm lv
          else
            dyadicSingleIntervalAux i_μ i_v wantLow s' sp.2 rs rm rv

lemma dyadicSingleIntervalAux_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wantLow : Bool)
    (s : ℕ) (box : ChartSeg) (segs : List ChartSeg) (μvals vvals : List ℝ)
    (hbox : box.Valid)
    (hvalid : (⟨segs⟩ : Chart).Valid)
    (hset : (⟨segs⟩ : Chart).toSet = (W.restrict box).toSet)
    (hsub_box : ∀ s₀ ∈ segs, SubSeg s₀ box)
    (hμ : μvals = segs.map (fun s₀ => (V i_μ).val s₀.toSet))
    (hv : vvals = segs.map (fun s₀ => (V i_v).val s₀.toSet))
    (hpos : 0 < μvals.sum) :
    RWTree.Spec V
      (fun box_res =>
        box_res.Valid ∧
        box_res.toSet ⊆ box.toSet ∧
        (V i_μ).val (W.restrict box_res).toSet = ((1 / 2 : ℝ) ^ s) * μvals.sum ∧
        (if wantLow then
          (V i_v).val (W.restrict box_res).toSet ≤ ((1 / 2 : ℝ) ^ s) * vvals.sum
         else
          ((1 / 2 : ℝ) ^ s) * vvals.sum ≤ (V i_v).val (W.restrict box_res).toSet))
      (2 * s)
      (dyadicSingleIntervalAux i_μ i_v wantLow s box segs μvals vvals) := by
  induction s generalizing box segs μvals vvals with
  | zero =>
      dsimp [dyadicSingleIntervalAux]
      have hval_μ : (V i_μ).val (W.restrict box).toSet = μvals.sum := by
        rw [← hset, hvalid.val_toSet (V i_μ), hμ]
      have hval_v : (V i_v).val (W.restrict box).toSet = vvals.sum := by
        rw [← hset, hvalid.val_toSet (V i_v), hv]
      refine .pure ⟨hbox, Set.Subset.rfl, ?_, ?_⟩
      · rw [hval_μ]; ring
      · cases wantLow <;> (rw [hval_v]; simp)
  | succ s' ih =>
      dsimp only [dyadicSingleIntervalAux]
      have ht_pos : 0 < μvals.sum / 2 := by linarith
      have ht_le : μvals.sum / 2 ≤ μvals.sum := by linarith
      have hbud : 2 + 2 * s' ≤ 2 * (s' + 1) := by omega
      refine ((cutSegsDual_spec V i_μ i_v segs μvals vvals (μvals.sum / 2)
        hvalid hμ hv ht_pos.le ht_le).bind ?_).mono_budget hbud
      rintro ⟨ls, lm, lv, rs, rm, rv⟩
        ⟨hL, hR, hLR_prec, hLsub, hRsub, _, hunion, hlm, hlv, hrm, hrv, hlm_s, hrm_s, hlv_s⟩
      dsimp only
      have hrm_half : rm.sum = μvals.sum / 2 := by linarith
      have hls_ne : ls ≠ [] := by
        intro hnil
        rw [hnil, List.map_nil] at hlm
        rw [hlm, List.sum_nil] at hlm_s
        linarith
      have hrs_ne : rs ≠ [] := by
        intro hnil
        rw [hnil, List.map_nil] at hrm
        rw [hrm, List.sum_nil] at hrm_half
        linarith
      set sL := ls.getLast hls_ne
      set sR := rs.head hrs_ne
      have hsL_mem : sL ∈ ls := List.getLast_mem hls_ne
      have hsR_mem : sR ∈ rs := List.head_mem hrs_ne
      have hgetLast_eq : ls.getLast? = some sL := List.getLast?_eq_some_getLast hls_ne
      have hhead_eq : rs.head? = some sR := List.head?_eq_some_head hrs_ne
      rw [hgetLast_eq, hhead_eq]
      dsimp only
      set x : ℝ := if sL.rc then (sL.b + sR.a) / 2 else sL.b
      have hp_LR : ChartSeg.Precedes sL sR := hLR_prec sL hsL_mem sR hsR_mem
      have hsL_val : sL.Valid := hL.1 sL hsL_mem
      have hsR_val : sR.Valid := hR.1 sR hsR_mem
      have hsL_box : SubSeg sL box := by
        rcases hLsub sL hsL_mem with ⟨s₀, hs₀, h10⟩
        exact h10.trans (hsub_box s₀ hs₀)
      have hsR_box : SubSeg sR box := by
        rcases hRsub sR hsR_mem with ⟨s₀, hs₀, h10⟩
        exact h10.trans (hsub_box s₀ hs₀)
      have hsLb_le_x : sL.b ≤ x := by
        dsimp [x]
        split_ifs
        · have := hp_LR.b_le_a; linarith
        · exact le_rfl
      have hx_le_sRa : x ≤ sR.a := by
        dsimp [x]
        split_ifs
        · have := hp_LR.b_le_a; linarith
        · exact hp_LR.b_le_a
      have hbox_a_x : box.a ≤ x := (hsL_box.1.trans hsL_val.2.1).trans hsLb_le_x
      have hx_box_b : x ≤ box.b := (hx_le_sRa.trans hsR_val.2.1).trans hsR_box.2.1
      have hsp_val := ChartSeg.splitAt_valid hbox hbox_a_x hx_box_b
      have hsp_union := ChartSeg.splitAt_union hbox_a_x hx_box_b
      have hsp1_sub : (box.splitAt x).1.toSet ⊆ box.toSet := hsp_union ▸ Set.subset_union_left
      have hsp2_sub : (box.splitAt x).2.toSet ⊆ box.toSet := hsp_union ▸ Set.subset_union_right
      have hls_sub_sp1 : ∀ s₁ ∈ ls, SubSeg s₁ (box.splitAt x).1 := by
        intro s₁ hs₁
        have hs₁_box : SubSeg s₁ box := by
          rcases hLsub s₁ hs₁ with ⟨s₀, hs₀, h10⟩
          exact h10.trans (hsub_box s₀ hs₀)
        have hlast := valid_chart_getLast_eq_or_precedes hls_ne hL s₁ hs₁
        change SubSeg s₁ ⟨box.a, x, false⟩
        cases hrcL : sL.rc
        · have hx_def : x = sL.b := by simp [x, hrcL]
          rcases hlast with rfl | hp1
          · exact ⟨hs₁_box.1, hx_def.symm.le, fun _ h => by rw [hrcL] at h; cases h⟩
          · have hb1 : s₁.b ≤ sL.b := hp1.b_le_a.trans hsL_val.2.1
            refine ⟨hs₁_box.1, hb1.trans_eq hx_def.symm, fun heq_x hrc₁ => ?_⟩
            have heq_b : s₁.b = sL.a :=
              le_antisymm hp1.b_le_a ((hsL_val.2.1.trans_eq hx_def.symm).trans_eq heq_x.symm)
            rcases hp1 with hlt1 | ⟨_, hrc1_f⟩
            · linarith
            · rw [hrc1_f] at hrc₁; cases hrc₁
        · have hlt_LR : sL.b < sR.a := by
            rcases hp_LR with hlt | ⟨_, hrc_f⟩
            · exact hlt
            · rw [hrcL] at hrc_f; cases hrc_f
          have hsLb_lt_x : sL.b < x := by
            dsimp [x]; rw [hrcL]; simp only [↓reduceIte]; linarith
          have hs₁b_lt_x : s₁.b < x := by
            rcases hlast with rfl | hp1
            · exact hsLb_lt_x
            · exact (hp1.b_le_a.trans hsL_val.2.1).trans_lt hsLb_lt_x
          exact ⟨hs₁_box.1, hs₁b_lt_x.le, fun heq_x _ => False.elim (hs₁b_lt_x.ne heq_x)⟩
      have hrs_sub_sp2 : ∀ s₂ ∈ rs, SubSeg s₂ (box.splitAt x).2 := by
        intro s₂ hs₂
        have hs₂_box : SubSeg s₂ box := by
          rcases hRsub s₂ hs₂ with ⟨s₀, hs₀, h10⟩
          exact h10.trans (hsub_box s₀ hs₀)
        have hfirst := valid_chart_head_eq_or_precedes hrs_ne hR s₂ hs₂
        have hsRa_le : sR.a ≤ s₂.a := by
          rcases hfirst with rfl | hp2
          · exact le_rfl
          · exact hsR_val.2.1.trans hp2.b_le_a
        exact ⟨hx_le_sRa.trans hsRa_le, hs₂_box.2.1, hs₂_box.2.2⟩
      have hls_in_W : (⟨ls⟩ : Chart).toSet ⊆ W.toSet := by
        have h1 : (⟨ls⟩ : Chart).toSet ⊆ (⟨segs⟩ : Chart).toSet :=
          hunion ▸ Set.subset_union_left
        exact h1.trans (by rw [hset, W.restrict_toSet]; exact Set.inter_subset_left)
      have hrs_in_W : (⟨rs⟩ : Chart).toSet ⊆ W.toSet := by
        have h1 : (⟨rs⟩ : Chart).toSet ⊆ (⟨segs⟩ : Chart).toSet :=
          hunion ▸ Set.subset_union_right
        exact h1.trans (by rw [hset, W.restrict_toSet]; exact Set.inter_subset_left)
      have hls_sub_rest : (⟨ls⟩ : Chart).toSet ⊆ (W.restrict (box.splitAt x).1).toSet := by
        rw [W.restrict_toSet]
        refine Set.subset_inter hls_in_W ?_
        intro y hy
        simp only [Chart.toSet, Set.mem_iUnion, exists_prop] at hy
        rcases hy with ⟨s₁, hs₁, hys₁⟩
        exact (hls_sub_sp1 s₁ hs₁).toSet_subset hys₁
      have hrs_sub_rest : (⟨rs⟩ : Chart).toSet ⊆ (W.restrict (box.splitAt x).2).toSet := by
        rw [W.restrict_toSet]
        refine Set.subset_inter hrs_in_W ?_
        intro y hy
        simp only [Chart.toSet, Set.mem_iUnion, exists_prop] at hy
        rcases hy with ⟨s₂, hs₂, hys₂⟩
        exact (hrs_sub_sp2 s₂ hs₂).toSet_subset hys₂
      have hrest_union :
          (⟨ls⟩ : Chart).toSet ∪ (⟨rs⟩ : Chart).toSet =
            (W.restrict (box.splitAt x).1).toSet ∪ (W.restrict (box.splitAt x).2).toSet := by
        rw [hunion, hset, W.restrict_union, hsp_union, ← W.restrict_toSet]
      obtain ⟨hsetL, hsetR⟩ := eq_of_subset_of_union_eq_of_disjoint
        hls_sub_rest hrs_sub_rest hrest_union (W.restrict_disjoint (box.splitAt_disjoint x))
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s' := pow_nonneg (by norm_num) _
      cases wantLow
      · -- wantLow = false
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hchoose : decide (rv.sum ≤ lv.sum) = true
        · simp only [hchoose, ↓reduceIte]
          have hcmp : rv.sum ≤ lv.sum := of_decide_eq_true hchoose
          refine (ih (box.splitAt x).1 ls lm lv hsp_val.1 hL hsetL hls_sub_sp1 hlm hlv
            (hlm_s.symm ▸ ht_pos)).mono_post ?_
          rintro box_res ⟨hb_val, hb_sub, hb_μ, hb_v⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hb_v
          refine ⟨hb_val, hb_sub.trans hsp1_sub, ?_, ?_⟩
          · rw [hb_μ, hlm_s, pow_succ]; ring
          · have : ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum ≤ ((1 / 2 : ℝ) ^ s') * lv.sum := by
              have hdiff : ((1 / 2 : ℝ) ^ s') * lv.sum - ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum =
                  ((1 / 2 : ℝ) ^ s') * ((lv.sum - rv.sum) / 2) := by
                rw [← hlv_s, pow_succ]; ring
              linarith [mul_nonneg hpow_nn (div_nonneg (sub_nonneg.mpr hcmp) (by norm_num : (0 : ℝ) ≤ 2))]
            exact this.trans hb_v
        · simp only [hchoose]
          have hcmp : lv.sum ≤ rv.sum := le_of_not_ge fun h => hchoose (decide_eq_true h)
          refine (ih (box.splitAt x).2 rs rm rv hsp_val.2 hR hsetR hrs_sub_sp2 hrm hrv
            (hrm_half.symm ▸ ht_pos)).mono_post ?_
          rintro box_res ⟨hb_val, hb_sub, hb_μ, hb_v⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hb_v
          refine ⟨hb_val, hb_sub.trans hsp2_sub, ?_, ?_⟩
          · rw [hb_μ, hrm_half, pow_succ]; ring
          · have : ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum ≤ ((1 / 2 : ℝ) ^ s') * rv.sum := by
              have hdiff : ((1 / 2 : ℝ) ^ s') * rv.sum - ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum =
                  ((1 / 2 : ℝ) ^ s') * ((rv.sum - lv.sum) / 2) := by
                rw [← hlv_s, pow_succ]; ring
              linarith [mul_nonneg hpow_nn (div_nonneg (sub_nonneg.mpr hcmp) (by norm_num : (0 : ℝ) ≤ 2))]
            exact this.trans hb_v
      · -- wantLow = true
        simp only [↓reduceIte]
        by_cases hchoose : decide (lv.sum ≤ rv.sum) = true
        · simp only [hchoose, ↓reduceIte]
          have hcmp : lv.sum ≤ rv.sum := of_decide_eq_true hchoose
          refine (ih (box.splitAt x).1 ls lm lv hsp_val.1 hL hsetL hls_sub_sp1 hlm hlv
            (hlm_s.symm ▸ ht_pos)).mono_post ?_
          rintro box_res ⟨hb_val, hb_sub, hb_μ, hb_v⟩
          simp only [↓reduceIte] at hb_v
          refine ⟨hb_val, hb_sub.trans hsp1_sub, ?_, ?_⟩
          · rw [hb_μ, hlm_s, pow_succ]; ring
          · have : ((1 / 2 : ℝ) ^ s') * lv.sum ≤ ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum := by
              have hdiff : ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum - ((1 / 2 : ℝ) ^ s') * lv.sum =
                  ((1 / 2 : ℝ) ^ s') * ((rv.sum - lv.sum) / 2) := by
                rw [← hlv_s, pow_succ]; ring
              linarith [mul_nonneg hpow_nn (div_nonneg (sub_nonneg.mpr hcmp) (by norm_num : (0 : ℝ) ≤ 2))]
            exact hb_v.trans this
        · simp only [hchoose]
          have hcmp : rv.sum ≤ lv.sum := le_of_not_ge fun h => hchoose (decide_eq_true h)
          refine (ih (box.splitAt x).2 rs rm rv hsp_val.2 hR hsetR hrs_sub_sp2 hrm hrv
            (hrm_half.symm ▸ ht_pos)).mono_post ?_
          rintro box_res ⟨hb_val, hb_sub, hb_μ, hb_v⟩
          simp only [↓reduceIte] at hb_v
          refine ⟨hb_val, hb_sub.trans hsp2_sub, ?_, ?_⟩
          · rw [hb_μ, hrm_half, pow_succ]; ring
          · have : ((1 / 2 : ℝ) ^ s') * rv.sum ≤ ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum := by
              have hdiff : ((1 / 2 : ℝ) ^ (s' + 1)) * vvals.sum - ((1 / 2 : ℝ) ^ s') * rv.sum =
                  ((1 / 2 : ℝ) ^ s') * ((lv.sum - rv.sum) / 2) := by
                rw [← hlv_s, pow_succ]; ring
              linarith [mul_nonneg hpow_nn (div_nonneg (sub_nonneg.mpr hcmp) (by norm_num : (0 : ℝ) ≤ 2))]
            exact hb_v.trans this

/-- Split an evaluated list of chart intervals `items : List (ChartSeg × ℝ × ℝ)` on `W` at target
`t` in `V i_μ` while updating `V i_v`'s values, using at most `5` queries (`3` for
`cutChartIntervalBoxes` + `2` for `evalChartInterval`) and splitting at most one interval, so
`ls.length ≤ items.length`, `rs.length ≤ items.length`, and `ls.length + rs.length ≤ items.length + 1`. -/
noncomputable def cutBoxesDual {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) :
    List (ChartSeg × ℝ × ℝ) → ℝ →
      RWTree n (List (ChartSeg × ℝ × ℝ) × List (ChartSeg × ℝ × ℝ))
  | [], _ => .pure ([], [])
  | (b, m_b, v_b) :: rest, t =>
      if t ≤ 0 then
        .pure ([], (b, m_b, v_b) :: rest)
      else if t < m_b then
        (cutChartIntervalBoxes W b i_μ wvals_μ t).bind fun (b₁, b₂) =>
          (evalChartInterval W b₁ i_v wvals_v).map fun v₁ =>
            ([(b₁, t, v₁)], (b₂, m_b - t, v_b - v₁) :: rest)
      else if t ≤ m_b then
        .pure ([(b, m_b, v_b)], rest)
      else
        (cutBoxesDual W i_μ i_v wvals_μ wvals_v rest (t - m_b)).map fun (ls, rs) =>
          ((b, m_b, v_b) :: ls, rs)

lemma cutBoxesDual_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (items : List (ChartSeg × ℝ × ℝ)) (t : ℝ)
    (hW : W.Valid)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hall : ∀ x ∈ items,
      x.1.Valid ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet)
    (ht0 : 0 ≤ t) (ht1 : t ≤ (items.map (fun x => x.2.1)).sum) :
    RWTree.Spec V
      (fun res =>
        let (ls, rs) := res
        ls.length ≤ items.length ∧
        rs.length ≤ items.length ∧
        ls.length + rs.length ≤ items.length + 1 ∧
        (∀ x ∈ ls,
          x.1.Valid ∧ (∃ b₀ ∈ items.map Prod.fst, x.1.toSet ⊆ b₀.toSet) ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet) ∧
        (∀ x ∈ rs,
          x.1.Valid ∧ (∃ b₀ ∈ items.map Prod.fst, x.1.toSet ⊆ b₀.toSet) ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet) ∧
        ((items.map Prod.fst).Pairwise
            (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet) →
          ((ls ++ rs).map Prod.fst).Pairwise
            (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet)) ∧
        (ls.map (fun x => x.2.1)).sum = t ∧
        (rs.map (fun x => x.2.1)).sum = (items.map (fun x => x.2.1)).sum - t ∧
        (ls.map (fun x => x.2.2)).sum + (rs.map (fun x => x.2.2)).sum =
          (items.map (fun x => x.2.2)).sum)
      5
      (cutBoxesDual W i_μ i_v wvals_μ wvals_v items t) := by
  induction items generalizing t with
  | nil =>
      simp only [List.map_nil, List.sum_nil] at ht1
      have ht_eq : t = 0 := le_antisymm ht1 ht0
      subst ht_eq
      dsimp [cutBoxesDual]
      exact (.pure ⟨le_rfl, le_rfl, by simp, by simp, by simp, fun _ => by simp,
        by simp, by simp, by simp⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
  | cons hd rest ih =>
      rcases hd with ⟨b, m_b, v_b⟩
      have hhd := hall (b, m_b, v_b) List.mem_cons_self
      rcases hhd with ⟨hb_val, hm_eq, hv_eq⟩
      dsimp only at hb_val hm_eq hv_eq
      have hrest : ∀ x ∈ rest,
          x.1.Valid ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hall_sub : ∀ x ∈ (b, m_b, v_b) :: rest,
          x.1.Valid ∧ (∃ b₀ ∈ (((b, m_b, v_b) :: rest).map Prod.fst), x.1.toSet ⊆ b₀.toSet) ∧
          x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
          x.2.2 = (V i_v).val (W.restrict x.1).toSet := by
        intro x hx
        rcases hall x hx with ⟨h1, h2, h3⟩
        exact ⟨h1, ⟨x.1, List.mem_map_of_mem hx, Set.Subset.rfl⟩, h2, h3⟩
      simp only [List.map_cons, List.sum_cons] at ht1 ⊢
      dsimp only [cutBoxesDual]
      split_ifs with hle0 hlt hlem
      · have ht_eq : t = 0 := le_antisymm hle0 ht0
        exact (.pure ⟨Nat.zero_le _, le_rfl, by simp, by simp, hall_sub,
          fun h => by simpa using h, by simp [ht_eq], by simp [ht_eq], by simp⟩ :
          RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · have ht_le_b : t ≤ (V i_μ).val (W.restrict b).toSet := hm_eq ▸ hlt.le
        change RWTree.Spec V _ (3 + 2) _
        refine (cutChartIntervalBoxes_spec V W b i_μ wvals_μ t
          hW hb_val hw_μ ht0 ht_le_b).bind ?_
        rintro ⟨b₁, b₂⟩ ⟨hb₁_v, hb₂_v, _, _, _, hb₁_sub, hb₂_sub, hr_disj, hr_u, hb₁_μ, hb₂_μ⟩
        dsimp only at hb₁_v hb₂_v hb₁_sub hb₂_sub hr_disj hr_u hb₁_μ hb₂_μ ⊢
        refine spec_map (evalChartInterval_spec V W b₁ i_v wvals_v hW hw_v) ?_
        intro v₁ hv₁
        have hv₂ : v_b - v₁ = (V i_v).val (W.restrict b₂).toSet := by
          have htot : v_b = v₁ + (V i_v).val (W.restrict b₂).toSet := by
            rw [hv_eq, hv₁, ← hr_u,
              (V i_v).val_union_disjoint hr_disj (Chart.measurableSet_toSet _)]
          linarith
        refine ⟨by simp, by simp, by simp; omega, ?_, ?_, ?_, by simp, by simp; ring, by simp; ring⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          rw [hx]
          exact ⟨hb₁_v, ⟨b, List.mem_cons_self, hb₁_sub⟩, hb₁_μ.symm, hv₁⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨hb₂_v, ⟨b, List.mem_cons_self, hb₂_sub⟩, by rw [hb₂_μ, ← hm_eq], hv₂⟩
          · rcases hrest x hmem with ⟨h1, h2, h3⟩
            exact ⟨h1, ⟨x.1, List.mem_cons_of_mem _ (List.mem_map_of_mem hmem), Set.Subset.rfl⟩,
              h2, h3⟩
        · intro hp_orig
          simp only [List.pairwise_cons] at hp_orig
          simp only [List.singleton_append, List.map_cons, List.pairwise_cons]
          refine ⟨?_, ?_, hp_orig.2⟩
          · intro b' hb'
            rcases List.mem_cons.mp hb' with rfl | hmem
            · exact hr_disj
            · exact (hp_orig.1 b' hmem).mono_left (W.restrict_subset_of_subset hb₁_sub)
          · intro b' hb'
            exact (hp_orig.1 b' hb').mono_left (W.restrict_subset_of_subset hb₂_sub)
      · have ht_eq : t = m_b := le_antisymm hlem (le_of_not_gt hlt)
        refine (.pure ⟨by simp, by simp, by simp; omega, ?_, ?_, fun h => by simpa using h,
          by simp [ht_eq], by simp [ht_eq], by simp⟩ :
          RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
        · intro x hx
          simp only [List.mem_singleton] at hx
          rw [hx]
          exact ⟨hb_val, ⟨b, List.mem_cons_self, Set.Subset.rfl⟩, hm_eq, hv_eq⟩
        · intro x hx
          exact hall_sub x (List.mem_cons_of_mem _ hx)
      · have hgt : m_b < t := lt_of_not_ge hlem
        have ht'_nn : 0 ≤ t - m_b := sub_nonneg.mpr hgt.le
        have ht'_le : t - m_b ≤ (rest.map (fun x => x.2.1)).sum := by linarith
        refine spec_map (ih (t - m_b) hrest ht'_nn ht'_le) ?_
        rintro ⟨ls, rs⟩
          ⟨hls_len, hrs_len, hsum_len, hls_all, hrs_all, hpair_fn, hls_μ, hrs_μ, hlr_v⟩
        refine ⟨by simp [hls_len], by simp; omega, by simp; omega, ?_, ?_, ?_,
          by simp [hls_μ], by rw [hrs_μ]; ring, by simp; linarith⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨hb_val, ⟨b, List.mem_cons_self, Set.Subset.rfl⟩, hm_eq, hv_eq⟩
          · rcases hls_all x hmem with ⟨h1, ⟨b₀, hb₀, hsub⟩, h2, h3⟩
            exact ⟨h1, ⟨b₀, List.mem_cons_of_mem _ hb₀, hsub⟩, h2, h3⟩
        · intro x hx
          rcases hrs_all x hx with ⟨h1, ⟨b₀, hb₀, hsub⟩, h2, h3⟩
          exact ⟨h1, ⟨b₀, List.mem_cons_of_mem _ hb₀, hsub⟩, h2, h3⟩
        · intro hp_orig
          simp only [List.pairwise_cons] at hp_orig
          simp only [List.cons_append, List.map_cons, List.pairwise_cons]
          refine ⟨?_, hpair_fn hp_orig.2⟩
          intro b' hb'
          rcases List.mem_map.mp hb' with ⟨x, hx, rfl⟩
          have hsub_rest : ∃ b₀ ∈ rest.map Prod.fst, x.1.toSet ⊆ b₀.toSet := by
            rcases List.mem_append.mp hx with hxl | hxr
            · exact (hls_all x hxl).2.1
            · exact (hrs_all x hxr).2.1
          rcases hsub_rest with ⟨b₀, hb₀, hsub₀⟩
          exact (hp_orig.1 b₀ hb₀).mono_right (W.restrict_subset_of_subset hsub₀)

/-- Recursive multi-run dyadic bisection on evaluated chart intervals `items` for fraction
`y = m / 2^s ∈ [0, 1]`, increasing the run count by at most `s` (`S.length ≤ items.length + s`)
and using at most `5 * s` queries. -/
noncomputable def dyadicBoxesAux {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (wantLow : Bool) :
    ℕ → ℕ → List (ChartSeg × ℝ × ℝ) → RWTree n (List ChartSeg)
  | s, m, items =>
      if m = 0 then
        .pure []
      else if 2 ^ s ≤ m then
        .pure (items.map Prod.fst)
      else
        match s with
        | 0 => .pure (items.map Prod.fst)
        | s' + 1 =>
            let μ_tot := (items.map (fun x => x.2.1)).sum
            (cutBoxesDual W i_μ i_v wvals_μ wvals_v items (μ_tot / 2)).bind
              fun (ls, rs) =>
                let lv := (ls.map (fun x => x.2.2)).sum
                let rv := (rs.map (fun x => x.2.2)).sum
                let leftChosen := if wantLow then decide (lv ≤ rv) else decide (rv ≤ lv)
                if m ≤ 2 ^ s' then
                  if leftChosen then
                    dyadicBoxesAux W i_μ i_v wvals_μ wvals_v wantLow s' m ls
                  else
                    dyadicBoxesAux W i_μ i_v wvals_μ wvals_v wantLow s' m rs
                else
                  let m' := m - 2 ^ s'
                  if leftChosen then
                    (dyadicBoxesAux W i_μ i_v wvals_μ wvals_v wantLow s' m' rs).map
                      fun subR => (ls.map Prod.fst) ++ subR
                  else
                    (dyadicBoxesAux W i_μ i_v wvals_μ wvals_v wantLow s' m' ls).map
                      fun subL => subL ++ (rs.map Prod.fst)

lemma dyadicBoxesAux_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (wantLow : Bool) (s m : ℕ) (items : List (ChartSeg × ℝ × ℝ))
    (hW : W.Valid)
    (hw_μ : wvals_μ = W.segs.map (fun s₀ => (V i_μ).val (Set.Icc s₀.a s₀.b)))
    (hw_v : wvals_v = W.segs.map (fun s₀ => (V i_v).val (Set.Icc s₀.a s₀.b)))
    (hall : ∀ x ∈ items,
      x.1.Valid ∧
      x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
      x.2.2 = (V i_v).val (W.restrict x.1).toSet)
    (hm_le : m ≤ 2 ^ s) :
    let y : ℝ := (m : ℝ) / (2 : ℝ) ^ s
    RWTree.Spec V
      (fun S =>
        S.length ≤ items.length + s ∧
        (∀ b ∈ S, b.Valid ∧ ∃ b₀ ∈ items.map Prod.fst, b.toSet ⊆ b₀.toSet) ∧
        ((items.map Prod.fst).Pairwise
            (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet) →
          S.Pairwise (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet)) ∧
        (S.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum =
          y * (items.map (fun x => x.2.1)).sum ∧
        (if wantLow then
          (S.map (fun b => (V i_v).val (W.restrict b).toSet)).sum ≤
            y * (items.map (fun x => x.2.2)).sum
         else
          y * (items.map (fun x => x.2.2)).sum ≤
            (S.map (fun b => (V i_v).val (W.restrict b).toSet)).sum))
      (5 * s)
      (dyadicBoxesAux W i_μ i_v wvals_μ wvals_v wantLow s m items) := by
  have items_sum_eq : ∀ {xs : List (ChartSeg × ℝ × ℝ)},
      (∀ x ∈ xs,
        x.1.Valid ∧
        x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
        x.2.2 = (V i_v).val (W.restrict x.1).toSet) →
      ((xs.map Prod.fst).map (fun b => (V i_μ).val (W.restrict b).toSet)).sum =
        (xs.map (fun x => x.2.1)).sum ∧
      ((xs.map Prod.fst).map (fun b => (V i_v).val (W.restrict b).toSet)).sum =
        (xs.map (fun x => x.2.2)).sum := by
    intro xs hxs
    rw [List.map_map, List.map_map]
    exact ⟨congrArg List.sum (List.map_congr_left fun x hx => (hxs x hx).2.1.symm),
           congrArg List.sum (List.map_congr_left fun x hx => (hxs x hx).2.2.symm)⟩
  induction s generalizing m items with
  | zero =>
      dsimp only
      rw [dyadicBoxesAux]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        subst hm0
        exact (.pure ⟨Nat.zero_le _, by simp, fun _ => by simp, by simp,
          by cases wantLow <;> simp⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · have hm1 : m = 1 := by simp only [pow_zero] at hm_le; omega
        subst hm1
        simp only [hm0, pow_zero, le_refl, ↓reduceIte]
        obtain ⟨hμ_s, hv_s⟩ := items_sum_eq hall
        refine (.pure ⟨by simp, ?_, fun h => h, by rw [hμ_s]; simp,
          by cases wantLow <;> (rw [hv_s]; simp)⟩ :
          RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
        intro b hb
        rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
        exact ⟨(hall x hx).1, ⟨x.1, List.mem_map_of_mem hx, Set.Subset.rfl⟩⟩
  | succ s' ih =>
      dsimp only
      rw [dyadicBoxesAux]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        subst hm0
        exact (.pure ⟨Nat.zero_le _, by simp, fun _ => by simp, by simp,
          by cases wantLow <;> simp⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · by_cases hfull : 2 ^ (s' + 1) ≤ m
        · simp only [hm0, hfull, ↓reduceIte]
          have hmeq : m = 2 ^ (s' + 1) := le_antisymm hm_le hfull
          have hy1 : ((m : ℝ) / (2 : ℝ) ^ (s' + 1)) = 1 := by
            rw [hmeq, Nat.cast_pow, Nat.cast_ofNat]
            exact div_self (pow_ne_zero _ (by norm_num))
          obtain ⟨hμ_s, hv_s⟩ := items_sum_eq hall
          refine (.pure ⟨by simp, ?_, fun h => h, by rw [hy1, one_mul, hμ_s],
            by cases wantLow <;> (rw [hy1, one_mul, hv_s]; simp)⟩ :
            RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
          intro b hb
          rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
          exact ⟨(hall x hx).1, ⟨x.1, List.mem_map_of_mem hx, Set.Subset.rfl⟩⟩
        · simp only [hm0, hfull, ↓reduceIte]
          set μ_tot := (items.map (fun x => x.2.1)).sum
          set v_tot := (items.map (fun x => x.2.2)).sum
          have hμ_nn : 0 ≤ μ_tot := by
            refine List.sum_nonneg ?_
            intro z hz
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
            rw [(hall x hx).2.1]
            exact (V i_μ).val_nonneg _
          have ht_nn : 0 ≤ μ_tot / 2 := by linarith
          have ht_le : μ_tot / 2 ≤ μ_tot := by linarith
          have hbud : 5 + 5 * s' ≤ 5 * (s' + 1) := by omega
          refine ((cutBoxesDual_spec V W i_μ i_v wvals_μ wvals_v items (μ_tot / 2)
            hW hw_μ hw_v hall ht_nn ht_le).bind ?_).mono_budget hbud
          rintro ⟨ls, rs⟩
            ⟨hls_len, hrs_len, hsum_len, hls_all, hrs_all, hpair_lr, hls_μ, hrs_μ, hlr_v⟩
          dsimp only
          have hls_clean : ∀ x ∈ ls,
              x.1.Valid ∧
              x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
              x.2.2 = (V i_v).val (W.restrict x.1).toSet :=
            fun x hx => ⟨(hls_all x hx).1, (hls_all x hx).2.2.1, (hls_all x hx).2.2.2⟩
          have hrs_clean : ∀ x ∈ rs,
              x.1.Valid ∧
              x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
              x.2.2 = (V i_v).val (W.restrict x.1).toSet :=
            fun x hx => ⟨(hrs_all x hx).1, (hrs_all x hx).2.2.1, (hrs_all x hx).2.2.2⟩
          set lv := (ls.map (fun x => x.2.2)).sum
          set rv := (rs.map (fun x => x.2.2)).sum
          set y : ℝ := (m : ℝ) / (2 : ℝ) ^ (s' + 1)
          have hy_nn : 0 ≤ y := div_nonneg (Nat.cast_nonneg m) (pow_nonneg (by norm_num) _)
          have hy_le1 : y ≤ 1 := by
            dsimp [y]
            rw [div_le_one (by positivity)]
            exact_mod_cast hm_le
          have hrs_half : (rs.map (fun x => x.2.1)).sum = μ_tot / 2 := by linarith
          by_cases hm_half : m ≤ 2 ^ s'
          · -- Case `m ≤ 2 ^ s'`
            simp only [hm_half, ↓reduceIte]
            have hy' : ((m : ℝ) / (2 : ℝ) ^ s') = 2 * y := by
              dsimp [y]; rw [pow_succ]; ring
            cases wantLow
            · -- wantLow = false
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hchoose : decide (rv ≤ lv) = true
              · simp only [hchoose, ↓reduceIte]
                have hcmp : rv ≤ lv := of_decide_eq_true hchoose
                refine (ih m ls hls_clean hm_half).mono_post ?_
                rintro S ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                refine ⟨by omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases hS_all b hb with ⟨hb_v, b₁, hb₁, hsub₁⟩
                  rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                  rcases (hls_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                  exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  exact hS_pair hp_both.1
                · rw [hS_μ, hy', hls_μ]; ring
                · rw [hy'] at hS_v
                  have : y * v_tot ≤ (2 * y) * lv := by
                    have hdiff : (2 * y) * lv - y * v_tot = y * (lv - rv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact this.trans hS_v
              · simp only [hchoose]
                have hcmp : lv ≤ rv := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine (ih m rs hrs_clean hm_half).mono_post ?_
                rintro S ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                refine ⟨by omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases hS_all b hb with ⟨hb_v, b₁, hb₁, hsub₁⟩
                  rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                  rcases (hrs_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                  exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  exact hS_pair hp_both.2.1
                · rw [hS_μ, hy', hrs_half]; ring
                · rw [hy'] at hS_v
                  have : y * v_tot ≤ (2 * y) * rv := by
                    have hdiff : (2 * y) * rv - y * v_tot = y * (rv - lv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact this.trans hS_v
            · -- wantLow = true
              simp only [↓reduceIte]
              by_cases hchoose : decide (lv ≤ rv) = true
              · simp only [hchoose, ↓reduceIte]
                have hcmp : lv ≤ rv := of_decide_eq_true hchoose
                refine (ih m ls hls_clean hm_half).mono_post ?_
                rintro S ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                refine ⟨by omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases hS_all b hb with ⟨hb_v, b₁, hb₁, hsub₁⟩
                  rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                  rcases (hls_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                  exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  exact hS_pair hp_both.1
                · rw [hS_μ, hy', hls_μ]; ring
                · rw [hy'] at hS_v
                  have : (2 * y) * lv ≤ y * v_tot := by
                    have hdiff : y * v_tot - (2 * y) * lv = y * (rv - lv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact hS_v.trans this
              · simp only [hchoose]
                have hcmp : rv ≤ lv := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine (ih m rs hrs_clean hm_half).mono_post ?_
                rintro S ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                refine ⟨by omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases hS_all b hb with ⟨hb_v, b₁, hb₁, hsub₁⟩
                  rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                  rcases (hrs_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                  exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  exact hS_pair hp_both.2.1
                · rw [hS_μ, hy', hrs_half]; ring
                · rw [hy'] at hS_v
                  have : (2 * y) * rv ≤ y * v_tot := by
                    have hdiff : y * v_tot - (2 * y) * rv = y * (lv - rv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg hy_nn (sub_nonneg.mpr hcmp)]
                  exact hS_v.trans this
          · -- Case `2 ^ s' < m`
            simp only [hm_half, ↓reduceIte]
            have hm_gt : 2 ^ s' < m := lt_of_not_ge hm_half
            have hm'_le : m - 2 ^ s' ≤ 2 ^ s' := by
              rw [pow_succ] at hm_le; omega
            have hy' : (((m - 2 ^ s' : ℕ) : ℝ) / (2 : ℝ) ^ s') = 2 * y - 1 := by
              rw [Nat.cast_sub hm_gt.le, Nat.cast_pow, Nat.cast_ofNat]
              dsimp [y]
              have h2ne : (2 : ℝ) ^ s' ≠ 0 := pow_ne_zero _ (by norm_num)
              rw [pow_succ, sub_div, div_self h2ne]
              ring
            obtain ⟨hls_map_μ, hls_map_v⟩ := items_sum_eq hls_clean
            obtain ⟨hrs_map_μ, hrs_map_v⟩ := items_sum_eq hrs_clean
            cases wantLow
            · -- wantLow = false
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hchoose : decide (rv ≤ lv) = true
              · -- keep `ls`, recurse on `rs`
                simp only [hchoose, ↓reduceIte]
                have hcmp : rv ≤ lv := of_decide_eq_true hchoose
                refine spec_map (ih (m - 2 ^ s') rs hrs_clean hm'_le) ?_
                rintro subR ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases List.mem_append.mp hb with h1 | h2
                  · rcases List.mem_map.mp h1 with ⟨x₁, hx₁, rfl⟩
                    exact ⟨(hls_all x₁ hx₁).1, (hls_all x₁ hx₁).2.1⟩
                  · rcases hS_all b h2 with ⟨hb_v, b₁, hb₁, hsub₁⟩
                    rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                    rcases (hrs_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                    exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  refine List.pairwise_append.mpr ⟨hp_both.1, hS_pair hp_both.2.1, ?_⟩
                  intro b₁ hb₁ b₂ hb₂
                  rcases (hS_all b₂ hb₂).2 with ⟨b₂₀, hb₂₀, hsub₂⟩
                  exact (hp_both.2.2 b₁ hb₁ b₂₀ hb₂₀).mono_right
                    (W.restrict_subset_of_subset hsub₂)
                · rw [List.map_append, List.sum_append, hls_map_μ, hS_μ, hy', hls_μ, hrs_half]
                  ring
                · rw [List.map_append, List.sum_append, hls_map_v]
                  rw [hy'] at hS_v
                  have : y * v_tot ≤ lv + (2 * y - 1) * rv := by
                    have hdiff : (lv + (2 * y - 1) * rv) - y * v_tot = (1 - y) * (lv - rv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  dsimp [lv, rv] at this ⊢
                  linarith
              · -- recurse on `ls`, keep `rs`
                simp only [hchoose]
                have hcmp : lv ≤ rv := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine spec_map (ih (m - 2 ^ s') ls hls_clean hm'_le) ?_
                rintro subL ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hS_v
                refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases List.mem_append.mp hb with h1 | h2
                  · rcases hS_all b h1 with ⟨hb_v, b₁, hb₁, hsub₁⟩
                    rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                    rcases (hls_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                    exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                  · rcases List.mem_map.mp h2 with ⟨x₁, hx₁, rfl⟩
                    exact ⟨(hrs_all x₁ hx₁).1, (hrs_all x₁ hx₁).2.1⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  refine List.pairwise_append.mpr ⟨hS_pair hp_both.1, hp_both.2.1, ?_⟩
                  intro b₁ hb₁ b₂ hb₂
                  rcases (hS_all b₁ hb₁).2 with ⟨b₁₀, hb₁₀, hsub₁⟩
                  exact (hp_both.2.2 b₁₀ hb₁₀ b₂ hb₂).mono_left
                    (W.restrict_subset_of_subset hsub₁)
                · rw [List.map_append, List.sum_append, hrs_map_μ, hS_μ, hy', hls_μ, hrs_half]
                  ring
                · rw [List.map_append, List.sum_append, hrs_map_v]
                  rw [hy'] at hS_v
                  have : y * v_tot ≤ (2 * y - 1) * lv + rv := by
                    have hdiff : ((2 * y - 1) * lv + rv) - y * v_tot = (1 - y) * (rv - lv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  dsimp [lv, rv] at this ⊢
                  linarith
            · -- wantLow = true
              simp only [↓reduceIte]
              by_cases hchoose : decide (lv ≤ rv) = true
              · -- keep `ls`, recurse on `rs`
                simp only [hchoose, ↓reduceIte]
                have hcmp : lv ≤ rv := of_decide_eq_true hchoose
                refine spec_map (ih (m - 2 ^ s') rs hrs_clean hm'_le) ?_
                rintro subR ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases List.mem_append.mp hb with h1 | h2
                  · rcases List.mem_map.mp h1 with ⟨x₁, hx₁, rfl⟩
                    exact ⟨(hls_all x₁ hx₁).1, (hls_all x₁ hx₁).2.1⟩
                  · rcases hS_all b h2 with ⟨hb_v, b₁, hb₁, hsub₁⟩
                    rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                    rcases (hrs_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                    exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  refine List.pairwise_append.mpr ⟨hp_both.1, hS_pair hp_both.2.1, ?_⟩
                  intro b₁ hb₁ b₂ hb₂
                  rcases (hS_all b₂ hb₂).2 with ⟨b₂₀, hb₂₀, hsub₂⟩
                  exact (hp_both.2.2 b₁ hb₁ b₂₀ hb₂₀).mono_right
                    (W.restrict_subset_of_subset hsub₂)
                · rw [List.map_append, List.sum_append, hls_map_μ, hS_μ, hy', hls_μ, hrs_half]
                  ring
                · rw [List.map_append, List.sum_append, hls_map_v]
                  rw [hy'] at hS_v
                  have : lv + (2 * y - 1) * rv ≤ y * v_tot := by
                    have hdiff : y * v_tot - (lv + (2 * y - 1) * rv) = (1 - y) * (rv - lv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  dsimp [lv, rv] at this ⊢
                  linarith
              · -- recurse on `ls`, keep `rs`
                simp only [hchoose]
                have hcmp : rv ≤ lv := le_of_not_ge fun h => hchoose (decide_eq_true h)
                refine spec_map (ih (m - 2 ^ s') ls hls_clean hm'_le) ?_
                rintro subL ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
                simp only [↓reduceIte] at hS_v
                refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
                · intro b hb
                  rcases List.mem_append.mp hb with h1 | h2
                  · rcases hS_all b h1 with ⟨hb_v, b₁, hb₁, hsub₁⟩
                    rcases List.mem_map.mp hb₁ with ⟨x₁, hx₁, rfl⟩
                    rcases (hls_all x₁ hx₁).2.1 with ⟨b₀, hb₀, hsub₀⟩
                    exact ⟨hb_v, b₀, hb₀, hsub₁.trans hsub₀⟩
                  · rcases List.mem_map.mp h2 with ⟨x₁, hx₁, rfl⟩
                    exact ⟨(hrs_all x₁ hx₁).1, (hrs_all x₁ hx₁).2.1⟩
                · intro hp_orig
                  have hp_both := hpair_lr hp_orig
                  rw [List.map_append, List.pairwise_append] at hp_both
                  refine List.pairwise_append.mpr ⟨hS_pair hp_both.1, hp_both.2.1, ?_⟩
                  intro b₁ hb₁ b₂ hb₂
                  rcases (hS_all b₁ hb₁).2 with ⟨b₁₀, hb₁₀, hsub₁⟩
                  exact (hp_both.2.2 b₁₀ hb₁₀ b₂ hb₂).mono_left
                    (W.restrict_subset_of_subset hsub₁)
                · rw [List.map_append, List.sum_append, hrs_map_μ, hS_μ, hy', hls_μ, hrs_half]
                  ring
                · rw [List.map_append, List.sum_append, hrs_map_v]
                  rw [hy'] at hS_v
                  have : (2 * y - 1) * lv + rv ≤ y * v_tot := by
                    have hdiff : y * v_tot - ((2 * y - 1) * lv + rv) = (1 - y) * (lv - rv) := by
                      dsimp [v_tot, lv, rv] at hlr_v ⊢; rw [← hlr_v]; ring
                    linarith [mul_nonneg (sub_nonneg.mpr hy_le1) (sub_nonneg.mpr hcmp)]
                  dsimp [lv, rv] at this ⊢
                  linarith

end SingleAndMultiRunDyadicHelpers

/-- Single chart-interval dyadic bisection (`y = 2^{-s}`) on a recorded chart `T` (`μ(T) > 0`),
returning a bounding `box : ChartSeg` so that `T.restrict box` is a single chart interval of `T`,
using at most `2 * s` (`≤ 3 * s`) Robertson–Webb queries (Lemma A.4(2), line 1258). -/
noncomputable def dyadicSingleIntervalOnChart {n : ℕ} (T : Chart) (i_μ i_v : Fin n)
    (tvals_μ tvals_v : List ℝ) (s : ℕ) (wantLow : Bool) : RWTree n ChartSeg :=
  dyadicSingleIntervalAux i_μ i_v wantLow s ChartSeg.fullCake T.segs tvals_μ tvals_v

/-- **Lemma A.4 Part (2): Single chart-interval guarantee for `y = 2^{-s}`** (`res:A.4(2)`,
p. 24, lines 1258–1259 & 1279–1280).

On a recorded chart `T` with `(V i_μ).val T.toSet > 0`, at most `s` bisections (`2 * s ≤ 3 * s`
individual queries) produce a single chart interval `T.restrict box` (`box.Valid`) worth
`2^{-s} * μ(T)` to `μ` and at most (or at least) `2^{-s} * v(T)` to `v`. -/
theorem lemma_A4_part2_dyadic_single_interval {n : ℕ} (V : Fin n → CakeValuation)
    (T : Chart) (hT : T.Valid)
    (i_μ i_v : Fin n) (tvals_μ tvals_v : List ℝ)
    (ht_μ : tvals_μ = T.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (ht_v : tvals_v = T.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hT_pos : 0 < (V i_μ).val T.toSet)
    (s : ℕ) (wantLow : Bool) :
    RWTree.Spec V
      (fun box =>
        box.Valid ∧
        (T.restrict box).Valid ∧
        (T.restrict box).toSet ⊆ T.toSet ∧
        (V i_μ).val (T.restrict box).toSet = ((1 / 2 : ℝ) ^ s) * (V i_μ).val T.toSet ∧
        (if wantLow then
          (V i_v).val (T.restrict box).toSet ≤ ((1 / 2 : ℝ) ^ s) * (V i_v).val T.toSet
         else
          ((1 / 2 : ℝ) ^ s) * (V i_v).val T.toSet ≤ (V i_v).val (T.restrict box).toSet))
      (2 * s)
      (dyadicSingleIntervalOnChart T i_μ i_v tvals_μ tvals_v s wantLow) := by
  have ht_μ_set : tvals_μ = T.segs.map (fun s' => (V i_μ).val s'.toSet) := by
    rw [ht_μ]
    refine List.map_congr_left fun s' hs' => (s'.val_toSet (V i_μ) (hT.1 s' hs').2.1).symm
  have ht_v_set : tvals_v = T.segs.map (fun s' => (V i_v).val s'.toSet) := by
    rw [ht_v]
    refine List.map_congr_left fun s' hs' => (s'.val_toSet (V i_v) (hT.1 s' hs').2.1).symm
  have hT_val_μ : (V i_μ).val T.toSet = tvals_μ.sum := by
    rw [hT.val_toSet_Icc (V i_μ), ht_μ]
  have hT_val_v : (V i_v).val T.toSet = tvals_v.sum := by
    rw [hT.val_toSet_Icc (V i_v), ht_v]
  have hsub_fc : ∀ s₀ ∈ T.segs, SubSeg s₀ ChartSeg.fullCake := fun s₀ hs₀ =>
    ⟨(hT.1 s₀ hs₀).1, (hT.1 s₀ hs₀).2.2, fun _ _ => rfl⟩
  have hset_fc : (⟨T.segs⟩ : Chart).toSet = (T.restrict ChartSeg.fullCake).toSet :=
    (T.restrict_fullCake hT).symm
  unfold dyadicSingleIntervalOnChart
  refine (dyadicSingleIntervalAux_spec V T i_μ i_v wantLow s
    ChartSeg.fullCake T.segs tvals_μ tvals_v ChartSeg.fullCake_valid hT hset_fc hsub_fc
    ht_μ_set ht_v_set (hT_val_μ ▸ hT_pos)).mono_post ?_
  rintro box ⟨hb_val, _, hb_μ, hb_v⟩
  refine ⟨hb_val, T.restrict_valid hT box, ?_, ?_, ?_⟩
  · rw [T.restrict_toSet]; exact Set.inter_subset_left
  · rw [hT_val_μ]; exact hb_μ
  · rw [hT_val_v]; exact hb_v

/-- Single chart-interval dyadic bisection (`y = 2^{-s}`) on a chart interval `(W, box₀)` of a
recorded working chart `W` (`μ(W.restrict box₀) > 0`), using at most `2 * s + 4` queries (`4` to
evaluate `(W.restrict box₀)`'s partial end segments + `2 * s` for `s` bisections). -/
noncomputable def dyadicBoxInterval {n : ℕ} (W : Chart) (box₀ : ChartSeg)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ) (s : ℕ) (wantLow : Bool) :
    RWTree n ChartSeg :=
  (evalChartIntervalWithSegs W box₀ i_μ wvals_μ).bind fun (_, sub_μ) =>
    (evalChartIntervalWithSegs W box₀ i_v wvals_v).bind fun (_, sub_v) =>
      dyadicSingleIntervalAux i_μ i_v wantLow s box₀ (W.restrict box₀).segs sub_μ sub_v

theorem dyadicBoxInterval_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid) (box₀ : ChartSeg) (hbox₀ : box₀.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hpos : 0 < (V i_μ).val (W.restrict box₀).toSet)
    (s : ℕ) (wantLow : Bool) :
    RWTree.Spec V
      (fun box_res =>
        box_res.Valid ∧
        box_res.toSet ⊆ box₀.toSet ∧
        (V i_μ).val (W.restrict box_res).toSet =
          ((1 / 2 : ℝ) ^ s) * (V i_μ).val (W.restrict box₀).toSet ∧
        (if wantLow then
          (V i_v).val (W.restrict box_res).toSet ≤
            ((1 / 2 : ℝ) ^ s) * (V i_v).val (W.restrict box₀).toSet
         else
          ((1 / 2 : ℝ) ^ s) * (V i_v).val (W.restrict box₀).toSet ≤
            (V i_v).val (W.restrict box_res).toSet))
      (2 * s + 4)
      (dyadicBoxInterval W box₀ i_μ i_v wvals_μ wvals_v s wantLow) := by
  unfold dyadicBoxInterval
  have hbud : 2 + (2 + 2 * s) ≤ 2 * s + 4 := by omega
  refine ((evalChartIntervalWithSegs_spec V W box₀ i_μ wvals_μ hW hw_μ).bind ?_).mono_budget hbud
  rintro ⟨m₀, sub_μ⟩ ⟨hm₀, hsub_μ⟩
  dsimp only at hm₀ hsub_μ ⊢
  refine (evalChartIntervalWithSegs_spec V W box₀ i_v wvals_v hW hw_v).bind ?_
  rintro ⟨v₀, sub_v⟩ ⟨hv₀, hsub_v⟩
  dsimp only at hv₀ hsub_v ⊢
  have hrest_val : (W.restrict box₀).Valid := W.restrict_valid hW box₀
  have hsub_μ_sum : sub_μ.sum = (V i_μ).val (W.restrict box₀).toSet := by
    rw [hrest_val.val_toSet (V i_μ), hsub_μ]
  have hsub_v_sum : sub_v.sum = (V i_v).val (W.restrict box₀).toSet := by
    rw [hrest_val.val_toSet (V i_v), hsub_v]
  have hsub_box₀ : ∀ s' ∈ (W.restrict box₀).segs, SubSeg s' box₀ := by
    intro s' hs'
    rcases List.mem_filterMap.mp hs' with ⟨s, _, hopt⟩
    rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
    refine ⟨le_max_right _ _, min_le_right _ _, fun heq hrc => ?_⟩
    dsimp only at heq hrc
    unfold ChartSeg.interRC at hrc
    rw [heq] at hrc
    simp only [lt_self_iff_false, ↓reduceIte, Bool.and_eq_true] at hrc
    exact hrc.2
  refine (dyadicSingleIntervalAux_spec V W i_μ i_v wantLow s box₀ (W.restrict box₀).segs
    sub_μ sub_v hbox₀ hrest_val rfl hsub_box₀ hsub_μ hsub_v (hsub_μ_sum.symm ▸ hpos)).mono_post ?_
  rintro box_res ⟨hb_val, hb_sub, hb_μ, hb_v⟩
  rw [hsub_μ_sum] at hb_μ
  rw [hsub_v_sum] at hb_v
  exact ⟨hb_val, hb_sub, hb_μ, hb_v⟩

/-- Multi-run dyadic bisection (`y = m / 2^s ∈ [0, 1]`) on a region `(W, boxes)` given as a list
of chart intervals of `W`, increasing the run count by at most `s` (`S.length ≤ boxes.length + s`)
and using at most `4 * boxes.length + 5 * s` queries (used in Lemma F.1, line 2655). -/
noncomputable def dyadicBoxesSubset {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (boxes : List ChartSeg) (s m : ℕ) (wantLow : Bool) :
    RWTree n (List ChartSeg) :=
  (evalBoxListDual W i_μ i_v wvals_μ wvals_v boxes).bind fun items =>
    dyadicBoxesAux W i_μ i_v wvals_μ wvals_v wantLow s m items

theorem lemma_A4_part2_dyadic_boxes {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (boxes : List ChartSeg)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hboxes_valid : ∀ b ∈ boxes, b.Valid)
    (s m : ℕ) (hm_le : m ≤ 2 ^ s) (wantLow : Bool) :
    let y : ℝ := (m : ℝ) / (2 : ℝ) ^ s
    RWTree.Spec V
      (fun S =>
        S.length ≤ boxes.length + s ∧
        (∀ b ∈ S, b.Valid ∧ ∃ b₀ ∈ boxes, b.toSet ⊆ b₀.toSet) ∧
        (boxes.Pairwise (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet) →
          S.Pairwise (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet)) ∧
        (S.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum =
          y * (boxes.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum ∧
        (if wantLow then
          (S.map (fun b => (V i_v).val (W.restrict b).toSet)).sum ≤
            y * (boxes.map (fun b => (V i_v).val (W.restrict b).toSet)).sum
         else
          y * (boxes.map (fun b => (V i_v).val (W.restrict b).toSet)).sum ≤
            (S.map (fun b => (V i_v).val (W.restrict b).toSet)).sum))
      (4 * boxes.length + 5 * s)
      (dyadicBoxesSubset W i_μ i_v wvals_μ wvals_v boxes s m wantLow) := by
  -- Note: also verify evalBoxListDual preserves exact list `items.map Prod.fst = boxes`?
  -- Even without `items.map Prod.fst = boxes`, every `x ∈ items` has `∃ b₀ ∈ boxes, x.1.toSet ⊆ b₀.toSet`!
  -- Wait: for Pairwise Disjoint, let's check if `items.map Prod.fst = boxes` in `evalBoxListDual`!
  unfold dyadicBoxesSubset
  have items_fst : ∀ (bs : List ChartSeg) (V' : Fin n → CakeValuation),
      RWTree.Spec V'
        (fun items =>
          items.map Prod.fst = bs ∧
          (∀ x ∈ items,
            x.1.Valid ∧
            x.2.1 = (V' i_μ).val (W.restrict x.1).toSet ∧
            x.2.2 = (V' i_v).val (W.restrict x.1).toSet))
        (4 * bs.length)
        (evalBoxListDual W i_μ i_v
          (W.segs.map (fun s => (V' i_μ).val (Set.Icc s.a s.b)))
          (W.segs.map (fun s => (V' i_v).val (Set.Icc s.a s.b))) bs) →
      True := fun _ _ _ => trivial
  let _ := items_fst
  -- Prove directly that `evalBoxListDual` preserves `items.map Prod.fst = boxes`!
  have heval_exact :
      RWTree.Spec V
        (fun items =>
          items.map Prod.fst = boxes ∧
          items.length = boxes.length ∧
          (∀ x ∈ items,
            x.1.Valid ∧
            x.2.1 = (V i_μ).val (W.restrict x.1).toSet ∧
            x.2.2 = (V i_v).val (W.restrict x.1).toSet) ∧
          (items.map (fun x => x.2.1)).sum =
            (boxes.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum ∧
          (items.map (fun x => x.2.2)).sum =
            (boxes.map (fun b => (V i_v).val (W.restrict b).toSet)).sum)
        (4 * boxes.length)
        (evalBoxListDual W i_μ i_v wvals_μ wvals_v boxes) := by
    induction boxes with
    | nil =>
        dsimp [evalBoxListDual]
        exact .pure ⟨rfl, rfl, by simp, rfl, rfl⟩
    | cons b bs ih =>
        have hb_v : b.Valid := hboxes_valid b List.mem_cons_self
        have hbs_v : ∀ b' ∈ bs, b'.Valid :=
          fun b' hb' => hboxes_valid b' (List.mem_cons_of_mem _ hb')
        dsimp [evalBoxListDual]
        have hbud : 2 + (2 + 4 * bs.length) ≤ 4 * (bs.length + 1) := by omega
        refine ((evalChartInterval_spec V W b i_μ wvals_μ hW hw_μ).bind ?_).mono_budget hbud
        intro m_b hm_b
        refine (evalChartInterval_spec V W b i_v wvals_v hW hw_v).bind ?_
        intro v_b hv_b
        refine spec_map (ih hbs_v) ?_
        rintro rest ⟨hfst, hlen, hall_r, hsum_μ, hsum_v⟩
        refine ⟨by simp [hfst], by simp [hlen], ?_, by simp [hm_b, hsum_μ], by simp [hv_b, hsum_v]⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hb_v, hm_b, hv_b⟩
        · exact hall_r x hmem
  refine heval_exact.bind ?_
  rintro items ⟨hfst, hlen, hall, hsum_μ, hsum_v⟩
  refine (dyadicBoxesAux_spec V W i_μ i_v wvals_μ wvals_v wantLow s m items
    hW hw_μ hw_v hall hm_le).mono_post ?_
  rintro S ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩
  rw [hfst] at hS_all hS_pair
  rw [hlen] at hS_len
  rw [hsum_μ] at hS_μ
  rw [hsum_v] at hS_v
  exact ⟨hS_len, hS_all, hS_pair, hS_μ, hS_v⟩

/-! ### The Two Calibration Window Checks (Appendix A.3, p. 25, lines 1283–1304) -/

/-- Dyadic exponent `s = ⌊log₂(1 / u)⌋` placing `2^{-s} ∈ [u, 2u)` for `0 < u ≤ 1`
(low-window calibration check (1), line 1290). -/
noncomputable def lowWindowScale (u : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (1 / u))

lemma lowWindowScale_spec {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ≤ (1 / 2 : ℝ) ^ (lowWindowScale u) ∧
    (1 / 2 : ℝ) ^ (lowWindowScale u) < 2 * u := by
  set s := lowWindowScale u
  have h1u_ge1 : 1 ≤ 1 / u := (one_le_div hu0).mpr hu1
  have h1u_pos : 0 < 1 / u := div_pos zero_lt_one hu0
  have hlog_nn : 0 ≤ Real.logb 2 (1 / u) := Real.logb_nonneg one_lt_two h1u_ge1
  have hs_le : (s : ℝ) ≤ Real.logb 2 (1 / u) := Nat.floor_le hlog_nn
  have hlt_s1 : Real.logb 2 (1 / u) < ((s + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpow_le : (2 : ℝ) ^ s ≤ 1 / u := by
    have hr := (Real.le_logb_iff_rpow_le one_lt_two h1u_pos).mp hs_le
    rwa [Real.rpow_natCast] at hr
  have hlt_pow1 : 1 / u < (2 : ℝ) ^ (s + 1) := by
    have hr := (Real.logb_lt_iff_lt_rpow one_lt_two h1u_pos).mp hlt_s1
    rwa [Real.rpow_natCast] at hr
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  have hhalf_eq : (1 / 2 : ℝ) ^ s = 1 / ((2 : ℝ) ^ s) := by rw [div_pow, one_pow]
  rw [hhalf_eq]
  constructor
  · rw [le_div_iff₀ h2s_pos]
    have := (le_div_iff₀ hu0).mp hpow_le
    linarith
  · rw [div_lt_iff₀ h2s_pos]
    have := (div_lt_iff₀ hu0).mp hlt_pow1
    rw [pow_succ] at this
    linarith

/-- **Calibration Window Check (1): Low-window check** (Appendix A.3, p. 25, lines 1289–1292).

Given public calibration prefix `boxZ` (`H_Z = μ(Z) > 0`, `v(Z) ≤ 5 * c`) and an interval `boxI` on
a distinct host (`Disjoint`) worth `≥ ε * c` to incoming reader `v` and `≤ u * H_Z` (`0 < u ≤ 1`,
`u ≤ ε / 40`) in model `μ`, takes a low-`v` dyadic `2^{-s} ∈ [u, 2u)` window on `boxZ` and trims it
to `μ(boxI)`, producing disjoint equal-`μ` intervals `(boxI, boxJ)` on their distinct hosts with
`v(boxJ) ≤ 10 * u * c` and `v(boxI) - v(boxJ) ≥ ε * c / 8` using `2 * ⌊log₂(1 / u)⌋ + 9`
(`O(1 + log(1 / u))`) queries. -/
noncomputable def lowWindowCalibrationCheck {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (boxZ boxI : ChartSeg) (u : ℝ) :
    RWTree n (ChartSeg × ChartSeg) :=
  let s := lowWindowScale u
  (dyadicBoxInterval W boxZ i_μ i_v wvals_μ wvals_v s true).bind fun boxW =>
    (evalChartInterval W boxI i_μ wvals_μ).bind fun m_I =>
      (cutChartIntervalBoxes W boxW i_μ wvals_μ m_I).map fun (boxJ, _) =>
        (boxI, boxJ)

theorem lowWindowCalibrationCheck_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (boxZ boxI : ChartSeg) (c ε u : ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hboxZ : boxZ.Valid) (hboxI : boxI.Valid)
    (hdisj_IZ : Disjoint (W.restrict boxI).toSet (W.restrict boxZ).toSet)
    (hc : 0 < c)
    (hHZ : 0 < (V i_μ).val (W.restrict boxZ).toSet)
    (hvZ_hi : (V i_v).val (W.restrict boxZ).toSet ≤ 5 * c)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hu_eps : u ≤ ε / 40)
    (hvI : ε * c ≤ (V i_v).val (W.restrict boxI).toSet)
    (hμI : (V i_μ).val (W.restrict boxI).toSet ≤
           u * (V i_μ).val (W.restrict boxZ).toSet) :
    RWTree.Spec V
      (fun IJ =>
        IJ.1 = boxI ∧
        IJ.1.Valid ∧ IJ.2.Valid ∧
        (W.restrict IJ.1).Valid ∧ (W.restrict IJ.2).Valid ∧
        IJ.1.toSet ⊆ boxI.toSet ∧ IJ.2.toSet ⊆ boxZ.toSet ∧
        Disjoint (W.restrict IJ.1).toSet (W.restrict IJ.2).toSet ∧
        (V i_μ).val (W.restrict IJ.1).toSet = (V i_μ).val (W.restrict IJ.2).toSet ∧
        (V i_v).val (W.restrict IJ.2).toSet ≤ 10 * u * c ∧
        ε * c / 8 ≤
          (V i_v).val (W.restrict IJ.1).toSet - (V i_v).val (W.restrict IJ.2).toSet)
      (2 * lowWindowScale u + 9)
      (lowWindowCalibrationCheck W i_μ i_v wvals_μ wvals_v boxZ boxI u) := by
  obtain ⟨hscale_lo, hscale_hi⟩ := lowWindowScale_spec hu0 hu1
  set s := lowWindowScale u
  unfold lowWindowCalibrationCheck
  have hbud : (2 * s + 4) + (2 + 3) ≤ 2 * s + 9 := by omega
  refine ((dyadicBoxInterval_spec V W hW boxZ hboxZ i_μ i_v wvals_μ wvals_v
    hw_μ hw_v hHZ s true).bind ?_).mono_budget hbud
  rintro boxW ⟨hboxW_val, hboxW_sub, hboxW_μ, hboxW_v⟩
  simp only [↓reduceIte] at hboxW_v
  refine (evalChartInterval_spec V W boxI i_μ wvals_μ hW hw_μ).bind ?_
  intro m_I hm_I
  have hm_I_nn : 0 ≤ m_I := hm_I ▸ (V i_μ).val_nonneg _
  have hm_I_fit : m_I ≤ (V i_μ).val (W.restrict boxW).toSet := by
    rw [hm_I, hboxW_μ]
    exact hμI.trans (mul_le_mul_of_nonneg_right hscale_lo hHZ.le)
  refine spec_map (cutChartIntervalBoxes_spec V W boxW i_μ wvals_μ m_I
    hW hboxW_val hw_μ hm_I_nn hm_I_fit) ?_
  rintro ⟨boxJ, _⟩ ⟨hboxJ_val, _, _, _, _, hboxJ_subW, _, _, _, hboxJ_μ, _⟩
  dsimp only at hboxJ_val hboxJ_subW hboxJ_μ ⊢
  have hboxJ_subZ : boxJ.toSet ⊆ boxZ.toSet := hboxJ_subW.trans hboxW_sub
  have hvJ_le : (V i_v).val (W.restrict boxJ).toSet ≤ 10 * u * c := by
    have h1 : (V i_v).val (W.restrict boxJ).toSet ≤ (V i_v).val (W.restrict boxW).toSet :=
      (V i_v).val_mono (W.restrict_subset_of_subset hboxJ_subW)
    have h2 : ((1 / 2 : ℝ) ^ s) * (V i_v).val (W.restrict boxZ).toSet ≤ (2 * u) * (5 * c) :=
      mul_le_mul hscale_hi.le hvZ_hi ((V i_v).val_nonneg _) (by linarith)
    linarith [h1.trans (hboxW_v.trans h2)]
  have heps_pos : 0 < ε := by linarith
  have h10uc_le : 10 * u * c ≤ ε * c / 4 := by
    have : 10 * u ≤ ε / 4 := by linarith
    calc
      10 * u * c ≤ (ε / 4) * c := mul_le_mul_of_nonneg_right this hc.le
      _ = ε * c / 4 := by ring
  have hgap : ε * c / 8 ≤
      (V i_v).val (W.restrict boxI).toSet - (V i_v).val (W.restrict boxJ).toSet := by
    have hec_pos : 0 < ε * c := mul_pos heps_pos hc
    linarith
  exact ⟨rfl, hboxI, hboxJ_val, W.restrict_valid hW boxI, W.restrict_valid hW boxJ,
    Set.Subset.rfl, hboxJ_subZ,
    hdisj_IZ.mono_right (W.restrict_subset_of_subset hboxJ_subZ),
    by rw [hboxJ_μ, hm_I], hvJ_le, hgap⟩

/-- Dyadic exponent `s = ⌈log₂(2 / λ)⌉` placing `2^{-s} ∈ (λ / 4, λ / 2]` for `0 < λ ≤ 1`
(high-window calibration check (2), line 1296). -/
noncomputable def highWindowScale (lam : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (2 / lam))

lemma highWindowScale_spec {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    lam / 4 < (1 / 2 : ℝ) ^ (highWindowScale lam) ∧
    (1 / 2 : ℝ) ^ (highWindowScale lam) ≤ lam / 2 := by
  set s := highWindowScale lam
  have h2l_ge1 : 1 ≤ 2 / lam := by
    rw [one_le_div hlam0]; linarith
  have h2l_pos : 0 < 2 / lam := div_pos zero_lt_two hlam0
  have h4l_pos : 0 < 4 / lam := div_pos (by norm_num) hlam0
  have hlog_nn : 0 ≤ Real.logb 2 (2 / lam) := Real.logb_nonneg one_lt_two h2l_ge1
  have hle_s : Real.logb 2 (2 / lam) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < Real.logb 2 (4 / lam) := by
    have h1 : (s : ℝ) < Real.logb 2 (2 / lam) + 1 := Nat.ceil_lt_add_one hlog_nn
    have h4 : (4 / lam : ℝ) = 2 * (2 / lam) := by ring
    rw [h4, Real.logb_mul (by norm_num) h2l_pos.ne', Real.logb_self_eq_one one_lt_two]
    linarith
  have hle_pow : 2 / lam ≤ (2 : ℝ) ^ s := by
    have hr := (Real.logb_le_iff_le_rpow one_lt_two h2l_pos).mp hle_s
    rwa [Real.rpow_natCast] at hr
  have hpow_lt : (2 : ℝ) ^ s < 4 / lam := by
    have hr := (Real.lt_logb_iff_rpow_lt one_lt_two h4l_pos).mp hs_lt
    rwa [Real.rpow_natCast] at hr
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  have hhalf_eq : (1 / 2 : ℝ) ^ s = 1 / ((2 : ℝ) ^ s) := by rw [div_pow, one_pow]
  rw [hhalf_eq]
  constructor
  · rw [lt_div_iff₀ h2s_pos]
    have := (lt_div_iff₀ hlam0).mp hpow_lt
    linarith
  · rw [div_le_iff₀ h2s_pos]
    have := (div_le_iff₀ hlam0).mp hle_pow
    linarith

/-- **Calibration Window Check (2): High-window check** (Appendix A.3, p. 25, lines 1294–1304).

When model `μ` gives `L_win` a lead of `≥ λ * H_Z` over `L_trail`, while incoming `v` gives a lead
`≤ λ * c / 8` (`0 < λ ≤ 1`, `v(Z) ≥ c > 0`), adds a high-`v` dyadic `2^{-s} ∈ (λ / 4, λ / 2]`
window on `boxZ` to `L_trail` (`t = L_win.length + L_trail.length + 1` augmented terms) and aligns
the reversed comparison via `intervalListTest`, producing disjoint equal-`μ` intervals with
`|v₁ - v₂| ≥ λ * c / (8 * (6 * t + 4)) ≥ λ * c / (16 * P)` (and `≥ λ * c / (32 * P)`) for every
`P ≥ 6 * t + 4`. -/
noncomputable def highWindowCalibrationCheck {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (boxZ : ChartSeg) (L_win L_trail : List ChartSeg)
    (lam : ℝ) : RWTree n (ChartSeg × ChartSeg) :=
  let s := highWindowScale lam
  (dyadicBoxInterval W boxZ i_μ i_v wvals_μ wvals_v s false).bind fun boxW =>
    intervalListTest W i_μ i_v wvals_μ wvals_v L_win (boxW :: L_trail)

theorem highWindowCalibrationCheck_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (boxZ : ChartSeg) (L_win L_trail : List ChartSeg) (c lam : ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hboxZ : boxZ.Valid)
    (hLwin_val : ∀ b ∈ L_win, b.Valid)
    (hLtrail_val : ∀ b ∈ L_trail, b.Valid)
    (hc : 0 < c)
    (hHZ : 0 < (V i_μ).val (W.restrict boxZ).toSet)
    (hvZ_lo : c ≤ (V i_v).val (W.restrict boxZ).toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hμ_lead :
      lam * (V i_μ).val (W.restrict boxZ).toSet ≤
        (L_win.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum -
        (L_trail.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum)
    (hv_small :
      (L_win.map (fun b => (V i_v).val (W.restrict b).toSet)).sum -
        (L_trail.map (fun b => (V i_v).val (W.restrict b).toSet)).sum ≤
        lam * c / 8) :
    let t := L_win.length + L_trail.length + 1
    RWTree.Spec V
      (fun LR =>
        LR.1.Valid ∧ LR.2.Valid ∧
        (W.restrict LR.1).Valid ∧ (W.restrict LR.2).Valid ∧
        (∃ b₀ ∈ ChartSeg.empty :: (boxZ :: (L_win ++ L_trail)), LR.1.toSet ⊆ b₀.toSet) ∧
        (∃ b₀ ∈ ChartSeg.empty :: (boxZ :: (L_win ++ L_trail)), LR.2.toSet ⊆ b₀.toSet) ∧
        Disjoint LR.1.toSet LR.2.toSet ∧
        Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
        (V i_μ).val (W.restrict LR.1).toSet = (V i_μ).val (W.restrict LR.2).toSet ∧
        (∀ P : ℝ, 6 * (t : ℝ) + 4 ≤ P →
          lam * c / (16 * P) ≤
            |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet| ∧
          lam * c / (32 * P) ≤
            |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet|))
      (2 * highWindowScale lam + 9 * (L_win.length + L_trail.length + 1) + 13)
      (highWindowCalibrationCheck W i_μ i_v wvals_μ wvals_v boxZ L_win L_trail lam) := by
  dsimp only
  obtain ⟨hscale_lo, hscale_hi⟩ := highWindowScale_spec hlam0 hlam1
  set s := highWindowScale lam
  set t := L_win.length + L_trail.length + 1
  unfold highWindowCalibrationCheck
  have hbud : (2 * s + 4) + (9 * (L_win.length + (boxZ :: L_trail).length) + 9) ≤
      2 * s + 9 * t + 13 := by
    simp only [List.length_cons]
    dsimp [t]
    omega
  refine ((dyadicBoxInterval_spec V W hW boxZ hboxZ i_μ i_v wvals_μ wvals_v
    hw_μ hw_v hHZ s false).bind ?_).mono_budget hbud
  rintro boxW ⟨hboxW_val, hboxW_sub, hboxW_μ, hboxW_v⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hboxW_v
  have hRaug_val : ∀ b ∈ boxW :: L_trail, b.Valid := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hboxW_val
    · exact hLtrail_val b hmem
  have hμW_le : (V i_μ).val (W.restrict boxW).toSet ≤
      (lam / 2) * (V i_μ).val (W.restrict boxZ).toSet := by
    rw [hboxW_μ]
    exact mul_le_mul_of_nonneg_right hscale_hi hHZ.le
  have hvW_gt : lam * c / 4 < (V i_v).val (W.restrict boxW).toSet := by
    have h1 : (lam / 4) * c < ((1 / 2 : ℝ) ^ s) * (V i_v).val (W.restrict boxZ).toSet := by
      calc
        (lam / 4) * c < ((1 / 2 : ℝ) ^ s) * c := mul_lt_mul_of_pos_right hscale_lo hc
        _ ≤ ((1 / 2 : ℝ) ^ s) * (V i_v).val (W.restrict boxZ).toSet :=
          mul_le_mul_of_nonneg_left hvZ_lo (pow_nonneg (by norm_num) _)
    linarith [h1.trans_le hboxW_v]
  have hμ_ge :
      ((boxW :: L_trail).map (fun b => (V i_μ).val (W.restrict b).toSet)).sum ≤
        (L_win.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum := by
    simp only [List.map_cons, List.sum_cons]
    have : 0 ≤ (lam / 2) * (V i_μ).val (W.restrict boxZ).toSet :=
      mul_nonneg (by linarith) hHZ.le
    linarith
  have hv_rev :
      lam * c / 8 <
        ((boxW :: L_trail).map (fun b => (V i_v).val (W.restrict b).toSet)).sum -
          (L_win.map (fun b => (V i_v).val (W.restrict b).toSet)).sum := by
    simp only [List.map_cons, List.sum_cons]
    linarith
  have hv_gt :
      (L_win.map (fun b => (V i_v).val (W.restrict b).toSet)).sum <
        ((boxW :: L_trail).map (fun b => (V i_v).val (W.restrict b).toSet)).sum := by
    have : 0 < lam * c / 8 := by positivity
    linarith
  have hlen_eq : L_win.length + (boxW :: L_trail).length = t := by
    simp only [List.length_cons]; dsimp [t]; omega
  refine ((lemma_A4_part1_list_alignment V W hW i_μ i_v wvals_μ wvals_v
    L_win (boxW :: L_trail) hw_μ hw_v hLwin_val hRaug_val hμ_ge hv_gt).mono_budget
    (by simp only [List.length_cons]; exact le_rfl)) |>.mono_post ?_
  rintro LR ⟨hv1, hv2, hrv1, hrv2, hsub1, hsub2, hd1, hd2, hμ_eq, hgap0⟩
  have lift_host : ∀ {b : ChartSeg},
      (∃ b₀ ∈ ChartSeg.empty :: (L_win ++ (boxW :: L_trail)), b.toSet ⊆ b₀.toSet) →
      (∃ b₀ ∈ ChartSeg.empty :: (boxZ :: (L_win ++ L_trail)), b.toSet ⊆ b₀.toSet) := by
    rintro b ⟨b₀, hb₀, hsub⟩
    rcases List.mem_cons.mp hb₀ with rfl | hmem
    · exact ⟨ChartSeg.empty, List.mem_cons_self, hsub⟩
    · rcases List.mem_append.mp hmem with hL | hR
      · exact ⟨b₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hL)),
          hsub⟩
      · rcases List.mem_cons.mp hR with rfl | hRt
        · exact ⟨boxZ, List.mem_cons_of_mem _ List.mem_cons_self, hsub.trans hboxW_sub⟩
        · exact ⟨b₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hRt)),
            hsub⟩
  refine ⟨hv1, hv2, hrv1, hrv2, lift_host hsub1, lift_host hsub2, hd1, hd2, hμ_eq, ?_⟩
  intro P hP
  rw [hlen_eq] at hgap0
  have h6t4_pos : (0 : ℝ) < 6 * (t : ℝ) + 4 := by positivity
  have hP_pos : 0 < P := h6t4_pos.trans_le hP
  have h8P :
      lam * c / (8 * P) ≤
        |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet| := by
    have h1 : lam * c / (8 * P) ≤ (lam * c / 8) / (6 * (t : ℝ) + 4) := by
      rw [show lam * c / (8 * P) = (lam * c / 8) / P by ring]
      exact div_le_div_of_nonneg_left (by positivity) h6t4_pos hP
    have h2 : (lam * c / 8) / (6 * (t : ℝ) + 4) ≤
        (((boxW :: L_trail).map (fun b => (V i_v).val (W.restrict b).toSet)).sum -
         (L_win.map (fun b => (V i_v).val (W.restrict b).toSet)).sum) / (6 * (t : ℝ) + 4) :=
      div_le_div_of_nonneg_right hv_rev.le h6t4_pos.le
    exact (h1.trans h2).trans hgap0
  have h16_le_8 : lam * c / (16 * P) ≤ lam * c / (8 * P) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith
  have h32_le_16 : lam * c / (32 * P) ≤ lam * c / (16 * P) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith
  exact ⟨h16_le_8.trans h8P, (h32_le_16.trans h16_le_8).trans h8P⟩

/-- Distinct-host version of **Calibration Window Check (2)** (Appendix A.3, p. 25,
lines 1297–1304): when every term of `boxZ`, `L_win`, and `L_trail` lies on one of a pairwise
disjoint list of active `hosts` and a separate spare host `boxSpare` has `μ(boxSpare) ≥ μ(H) / 2`
for each `H ∈ hosts`, separates same-host arms onto `(H, boxSpare)` so the returned equal-`μ`
intervals lie on two distinct disjoint hosts and retain `|v₁ - v₂| ≥ λ * c / (32 * P)` for every
`P ≥ 6 * t + 4`. -/
noncomputable def highWindowCalibrationSeparated {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (hosts : List ChartSeg) (boxSpare boxZ : ChartSeg)
    (L_win L_trail : List ChartSeg) (lam : ℝ) : RWTree n (ChartSeg × ChartSeg) :=
  (highWindowCalibrationCheck W i_μ i_v wvals_μ wvals_v boxZ L_win L_trail lam).bind fun LR =>
    match hosts.find? (fun H => decide (LR.1.toSet ⊆ H.toSet ∧ LR.2.toSet ⊆ H.toSet)) with
    | some _ => separateSameHostPair W i_μ i_v wvals_μ wvals_v LR.1 LR.2 boxSpare
    | none => .pure LR

theorem highWindowCalibrationSeparated_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (hosts : List ChartSeg) (boxSpare boxZ : ChartSeg)
    (L_win L_trail : List ChartSeg) (c lam : ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s => (V i_μ).val (Set.Icc s.a s.b)))
    (hw_v : wvals_v = W.segs.map (fun s => (V i_v).val (Set.Icc s.a s.b)))
    (hboxSpare : boxSpare.Valid) (hboxZ : boxZ.Valid)
    (hLwin_val : ∀ b ∈ L_win, b.Valid)
    (hLtrail_val : ∀ b ∈ L_trail, b.Valid)
    (hhosts_disj : ∀ H₁ ∈ hosts, ∀ H₂ ∈ hosts, H₁ ≠ H₂ →
      Disjoint (W.restrict H₁).toSet (W.restrict H₂).toSet)
    (hspare_disj : ∀ H ∈ hosts, Disjoint (W.restrict H).toSet (W.restrict boxSpare).toSet)
    (hspare_fit : ∀ H ∈ hosts,
      (V i_μ).val (W.restrict H).toSet / 2 ≤ (V i_μ).val (W.restrict boxSpare).toSet)
    (hin_hosts : ∀ b ∈ boxZ :: (L_win ++ L_trail), ∃ H ∈ hosts, b.toSet ⊆ H.toSet)
    (hc : 0 < c)
    (hHZ : 0 < (V i_μ).val (W.restrict boxZ).toSet)
    (hvZ_lo : c ≤ (V i_v).val (W.restrict boxZ).toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hμ_lead :
      lam * (V i_μ).val (W.restrict boxZ).toSet ≤
        (L_win.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum -
        (L_trail.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum)
    (hv_small :
      (L_win.map (fun b => (V i_v).val (W.restrict b).toSet)).sum -
        (L_trail.map (fun b => (V i_v).val (W.restrict b).toSet)).sum ≤
        lam * c / 8) :
    let t := L_win.length + L_trail.length + 1
    RWTree.Spec V
      (fun LR =>
        LR.1.Valid ∧ LR.2.Valid ∧
        (W.restrict LR.1).Valid ∧ (W.restrict LR.2).Valid ∧
        (∃ H₁ ∈ boxSpare :: hosts, ∃ H₂ ∈ boxSpare :: hosts,
          Disjoint (W.restrict H₁).toSet (W.restrict H₂).toSet ∧
          LR.1.toSet ⊆ H₁.toSet ∧ LR.2.toSet ⊆ H₂.toSet) ∧
        Disjoint (W.restrict LR.1).toSet (W.restrict LR.2).toSet ∧
        (V i_μ).val (W.restrict LR.1).toSet = (V i_μ).val (W.restrict LR.2).toSet ∧
        (∀ P : ℝ, 6 * (t : ℝ) + 4 ≤ P →
          lam * c / (32 * P) ≤
            |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet|))
      (2 * highWindowScale lam + 9 * (L_win.length + L_trail.length + 1) + 24)
      (highWindowCalibrationSeparated W i_μ i_v wvals_μ wvals_v
        hosts boxSpare boxZ L_win L_trail lam) := by
  dsimp only
  set t := L_win.length + L_trail.length + 1
  unfold highWindowCalibrationSeparated
  have hbud : (2 * highWindowScale lam + 9 * t + 13) + 11 ≤
      2 * highWindowScale lam + 9 * t + 24 := by omega
  refine ((highWindowCalibrationCheck_spec V W hW i_μ i_v wvals_μ wvals_v
    boxZ L_win L_trail c lam hw_μ hw_v hboxZ hLwin_val hLtrail_val
    hc hHZ hvZ_lo hlam0 hlam1 hμ_lead hv_small).bind ?_).mono_budget hbud
  rintro LR ⟨hv1, hv2, hrv1, hrv2, hsub1, hsub2, _, hd12, hμ_eq, hgap_fn⟩
  cases hfind : hosts.find? (fun H => decide (LR.1.toSet ⊆ H.toSet ∧ LR.2.toSet ⊆ H.toSet)) with
  | some H =>
      have hH_mem : H ∈ hosts := List.mem_of_find?_eq_some hfind
      have hboth_dec :
          decide (LR.1.toSet ⊆ H.toSet ∧ LR.2.toSet ⊆ H.toSet) = true :=
        List.find?_some
          (p := fun (H' : ChartSeg) => decide (LR.1.toSet ⊆ H'.toSet ∧ LR.2.toSet ⊆ H'.toSet))
          hfind
      have hboth : LR.1.toSet ⊆ H.toSet ∧ LR.2.toSet ⊆ H.toSet :=
        of_decide_eq_true hboth_dec
      refine (lemma_A4_spare_host_separation V W hW i_μ i_v wvals_μ wvals_v
        LR.1 LR.2 H boxSpare hw_μ hw_v hv1 hv2 hboxSpare hboth.1 hboth.2
        hd12 (hspare_disj H hH_mem) hμ_eq (hspare_fit H hH_mem)).mono_post ?_
      rintro LR' ⟨hv1', hv2', hsubH, hsubSp, hd12', hμ_eq', hv_half⟩
      refine ⟨hv1', hv2', W.restrict_valid hW LR'.1, W.restrict_valid hW LR'.2,
        ⟨H, List.mem_cons_of_mem _ hH_mem, boxSpare, List.mem_cons_self,
          hspare_disj H hH_mem, hsubH, hsubSp⟩,
        hd12', hμ_eq', ?_⟩
      intro P hP
      have h16 := (hgap_fn P hP).1
      have hhalf16 : (lam * c / (16 * P)) / 2 = lam * c / (32 * P) := by ring
      linarith [div_le_div_of_nonneg_right h16 (by norm_num : (0 : ℝ) ≤ 2)]
  | none =>
      refine (.pure ⟨hv1, hv2, hrv1, hrv2, ?_, hd12, hμ_eq, fun P hP => (hgap_fn P hP).2⟩ :
        RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      have hno_same : ∀ H ∈ hosts, ¬ (LR.1.toSet ⊆ H.toSet ∧ LR.2.toSet ⊆ H.toSet) := by
        intro H hH hboth
        have hf := List.find?_eq_none.mp hfind H hH
        exact hf (decide_eq_true hboth)
      -- Classify each arm as either empty or inside some `H ∈ hosts`
      have arm_host : ∀ {b : ChartSeg},
          (∃ b₀ ∈ ChartSeg.empty :: (boxZ :: (L_win ++ L_trail)), b.toSet ⊆ b₀.toSet) →
          b.toSet = ∅ ∨ ∃ H ∈ hosts, b.toSet ⊆ H.toSet := by
        rintro b ⟨b₀, hb₀, hsub⟩
        rcases List.mem_cons.mp hb₀ with rfl | hmem
        · left
          exact Set.subset_empty_iff.mp (ChartSeg.empty_toSet ▸ hsub)
        · right
          rcases hin_hosts b₀ hmem with ⟨H, hH, hsubH⟩
          exact ⟨H, hH, hsub.trans hsubH⟩
      -- Both arms cannot be empty because `|v₁ - v₂| > 0`
      have hnot_both_empty : ¬ (LR.1.toSet = ∅ ∧ LR.2.toSet = ∅) := by
        rintro ⟨he1, he2⟩
        have hgap := (hgap_fn (6 * (t : ℝ) + 4) le_rfl).2
        have hpos : 0 < lam * c / (32 * (6 * (t : ℝ) + 4)) := by positivity
        have hr1 : (W.restrict LR.1).toSet = ∅ := by simp [he1]
        have hr2 : (W.restrict LR.2).toSet = ∅ := by simp [he2]
        rw [hr1, hr2, (V i_v).val_empty, sub_self, abs_zero] at hgap
        linarith
      rcases arm_host hsub1 with he1 | ⟨H₁, hH₁, hs1⟩
      · rcases arm_host hsub2 with he2 | ⟨H₂, hH₂, hs2⟩
        · exact False.elim (hnot_both_empty ⟨he1, he2⟩)
        · exact ⟨boxSpare, List.mem_cons_self, H₂, List.mem_cons_of_mem _ hH₂,
            (hspare_disj H₂ hH₂).symm, he1.symm ▸ Set.empty_subset _, hs2⟩
      · rcases arm_host hsub2 with he2 | ⟨H₂, hH₂, hs2⟩
        · exact ⟨H₁, List.mem_cons_of_mem _ hH₁, boxSpare, List.mem_cons_self,
            hspare_disj H₁ hH₁, hs1, he2.symm ▸ Set.empty_subset _⟩
        · have hne : H₁ ≠ H₂ := by
            intro heq
            subst heq
            exact hno_same H₁ hH₁ ⟨hs1, hs2⟩
          exact ⟨H₁, List.mem_cons_of_mem _ hH₁, H₂, List.mem_cons_of_mem _ hH₂,
            hhosts_disj H₁ hH₁ H₂ hH₂ hne, hs1, hs2⟩

/-! ## Section 6: Lemma F.1 — Transferring a Signed Comparison (Appendix F.3, p. 52, lines 2626–2658) -/

/-- Dyadic scale `s = ⌈log₂(1 / ξ)⌉` of **Lemma F.1** (line 2635). -/
noncomputable def signedTransferScale (ξ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (1 / ξ))

/-- Fixed polynomial factor `P_list = 1000 * (1 + t + c_E + (b₀ + 1) * s)` of **Lemma F.1**
(line 2635). -/
def signedTransferPoly (t c_E b₀ s : ℕ) : ℕ :=
  1000 * (1 + t + c_E + (b₀ + 1) * s)

lemma signedTransferScale_spec {ξ : ℝ} (hξ0 : 0 < ξ) :
    ((1 / 2 : ℝ) ^ (signedTransferScale ξ)) ≤ ξ := by
  set s := signedTransferScale ξ
  have h1x_pos : 0 < 1 / ξ := div_pos zero_lt_one hξ0
  have hle_s : Real.logb 2 (1 / ξ) ≤ (s : ℝ) := Nat.le_ceil _
  have hle_pow : 1 / ξ ≤ (2 : ℝ) ^ s := by
    have hr := (Real.logb_le_iff_le_rpow one_lt_two h1x_pos).mp hle_s
    rwa [Real.rpow_natCast] at hr
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  rw [div_pow, one_pow, div_le_iff₀ h2s_pos]
  have := (div_le_iff₀ hξ0).mp hle_pow
  linarith

/-- Total `u`-measure of a list of chart intervals (runs) on working chart `W`, counting
multiplicities. -/
noncomputable def boxListMeasure (W : Chart) (u : CakeValuation) (bs : List ChartSeg) : ℝ :=
  (bs.map (fun b => u.val (W.restrict b).toSet)).sum

/-- Total `u`-measure `u(E)` across the `b₀` regions of `E`. -/
noncomputable def regionTotalMeasure (W : Chart) (u : CakeValuation)
    (regions : List (List ChartSeg × ℝ)) : ℝ :=
  (regions.map (fun rg => boxListMeasure W u rg.1)).sum

/-- Step integral `∫_E g du` where `g` takes constant value `rg.2` on region `rg.1`. -/
noncomputable def regionStepIntegral (W : Chart) (u : CakeValuation)
    (regions : List (List ChartSeg × ℝ)) : ℝ :=
  (regions.map (fun rg => rg.2 * boxListMeasure W u rg.1)).sum

/-- Total run count `c_E = ∑_k reg_k.length` across all regions of `E`. -/
def regionRunCount (regions : List (List ChartSeg × ℝ)) : ℕ :=
  (regions.map (fun rg => rg.1.length)).sum

@[simp]
lemma boxListMeasure_nil (W : Chart) (u : CakeValuation) :
    boxListMeasure W u [] = 0 := rfl

lemma boxListMeasure_cons (W : Chart) (u : CakeValuation) (b : ChartSeg) (bs : List ChartSeg) :
    boxListMeasure W u (b :: bs) = u.val (W.restrict b).toSet + boxListMeasure W u bs := by
  unfold boxListMeasure
  rw [List.map_cons, List.sum_cons]

lemma boxListMeasure_append (W : Chart) (u : CakeValuation) (bs₁ bs₂ : List ChartSeg) :
    boxListMeasure W u (bs₁ ++ bs₂) = boxListMeasure W u bs₁ + boxListMeasure W u bs₂ := by
  unfold boxListMeasure
  rw [List.map_append, List.sum_append]

lemma boxListMeasure_nonneg (W : Chart) (u : CakeValuation) (bs : List ChartSeg) :
    0 ≤ boxListMeasure W u bs := by
  unfold boxListMeasure
  refine List.sum_nonneg ?_
  intro y hy
  rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
  exact u.val_nonneg _

lemma regionTotalMeasure_nonneg (W : Chart) (u : CakeValuation)
    (regions : List (List ChartSeg × ℝ)) :
    0 ≤ regionTotalMeasure W u regions := by
  unfold regionTotalMeasure
  refine List.sum_nonneg ?_
  intro y hy
  rcases List.mem_map.mp hy with ⟨rg, _, rfl⟩
  exact boxListMeasure_nonneg W u rg.1

/-- When the runs in `bs` are pairwise disjoint on `W`, `boxListMeasure W u bs` equals the exact
set measure `u.val (⋃ b ∈ bs, (W.restrict b).toSet)`. -/
lemma boxListMeasure_eq_val_biUnion (W : Chart) (u : CakeValuation) :
    ∀ {bs : List ChartSeg},
      bs.Pairwise (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet) →
      boxListMeasure W u bs = u.val (⋃ b ∈ bs, (W.restrict b).toSet)
  | [], _ => by simp [boxListMeasure]
  | b :: bs, hp => by
      have biUnion_cons : ∀ (b₀ : ChartSeg) (bs₀ : List ChartSeg),
          (⋃ b' ∈ b₀ :: bs₀, (W.restrict b').toSet) =
            (W.restrict b₀).toSet ∪ (⋃ b' ∈ bs₀, (W.restrict b').toSet) := by
        intro b₀ bs₀
        ext x
        simp
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
      have hdisj : Disjoint (W.restrict b).toSet (⋃ b' ∈ bs, (W.restrict b').toSet) := by
        rw [Set.disjoint_iUnion₂_right]
        exact hhead
      have hmeas : MeasurableSet (⋃ b' ∈ bs, (W.restrict b').toSet) := by
        clear hhead htail hp hdisj
        induction bs with
        | nil => simp
        | cons b₂ bs₂ ih₂ =>
            rw [biUnion_cons]
            exact (Chart.measurableSet_toSet _).union ih₂
      rw [boxListMeasure_cons, biUnion_cons, u.val_union_disjoint hdisj hmeas,
        boxListMeasure_eq_val_biUnion W u htail]

section SignedTransferHelpers

private lemma replicate_flatten_length (h : ℕ) (reg : List ChartSeg) :
    ((List.replicate h reg).flatten).length = h * reg.length := by
  induction h with
  | zero => simp
  | succ h' ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
      omega

private lemma mem_replicate_flatten {h : ℕ} {reg : List ChartSeg} {b : ChartSeg}
    (hb : b ∈ (List.replicate h reg).flatten) : b ∈ reg := by
  induction h with
  | zero => simp at hb
  | succ h' ih =>
      rw [List.replicate_succ, List.flatten_cons] at hb
      rcases List.mem_append.mp hb with h1 | h2
      · exact h1
      · exact ih h2

private lemma boxListMeasure_replicate_flatten (W : Chart) (u : CakeValuation)
    (h : ℕ) (reg : List ChartSeg) :
    boxListMeasure W u ((List.replicate h reg).flatten) =
      (h : ℝ) * boxListMeasure W u reg := by
  induction h with
  | zero => simp
  | succ h' ih =>
      rw [List.replicate_succ, List.flatten_cons, boxListMeasure_append, ih, Nat.cast_add,
        Nat.cast_one]
      ring

/-- Evaluate `boxListMeasure W (V j) bs` in at most `2 * bs.length` queries. -/
noncomputable def evalBoxListSingle {n : ℕ} (W : Chart) (j : Fin n) (wvals : List ℝ) :
    List ChartSeg → RWTree n ℝ
  | [] => .pure 0
  | b :: bs =>
      (evalChartInterval W b j wvals).bind fun v_b =>
        (evalBoxListSingle W j wvals bs).map fun v_rest => v_b + v_rest

lemma evalBoxListSingle_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (j : Fin n) (wvals : List ℝ) (bs : List ChartSeg)
    (hW : W.Valid)
    (hw : wvals = W.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun val => val = boxListMeasure W (V j) bs)
      (2 * bs.length)
      (evalBoxListSingle W j wvals bs) := by
  induction bs with
  | nil =>
      dsimp [evalBoxListSingle]
      exact .pure rfl
  | cons b rest ih =>
      dsimp [evalBoxListSingle]
      have hbud : 2 + 2 * rest.length ≤ 2 * (rest.length + 1) := by omega
      refine ((evalChartInterval_spec V W b j wvals hW hw).bind ?_).mono_budget hbud
      intro v_b hv_b
      refine spec_map ih ?_
      intro v_rest hv_rest
      rw [hv_b, hv_rest, ← boxListMeasure_cons]

/-- Maximum second coordinate across a nonempty list `hd :: rest` of `(pair, diff)` entries. -/
noncomputable def maxEntryDiff (hd : (ChartSeg × ChartSeg) × ℝ) :
    List ((ChartSeg × ChartSeg) × ℝ) → ℝ
  | [] => hd.2
  | e :: es => max hd.2 (maxEntryDiff e es)

lemma maxEntryDiff_spec (hd : (ChartSeg × ChartSeg) × ℝ) :
    ∀ (rest : List ((ChartSeg × ChartSeg) × ℝ)),
      (∀ e ∈ hd :: rest, e.2 ≤ maxEntryDiff hd rest) ∧
      (∃ e ∈ hd :: rest, e.2 = maxEntryDiff hd rest)
  | [] => ⟨fun e he => by simp only [List.mem_singleton] at he; rw [he]; exact le_rfl,
           ⟨hd, List.mem_cons_self, rfl⟩⟩
  | e₂ :: es => by
      obtain ⟨hbound, ⟨ew, hew_mem, hew_eq⟩⟩ := maxEntryDiff_spec e₂ es
      dsimp [maxEntryDiff]
      refine ⟨?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact le_max_left _ _
        · exact (hbound e hmem).trans (le_max_right _ _)
      · rcases max_choice hd.2 (maxEntryDiff e₂ es) with h1 | h2
        · exact ⟨hd, List.mem_cons_self, h1.symm⟩
        · exact ⟨ew, List.mem_cons_of_mem _ hew_mem, hew_eq.trans h2.symm⟩

/-- Replace `(g_reg - a) * ∫_{reg} du` on a single region `(reg, g_reg)` by integer copies of
`reg` plus a dyadic fractional subset from `dyadicBoxesAux` (lines 2646–2651), returning
`(L_add, R_add, μ_reg, zpairs)` in at most `4 * reg.length + 5 * s` queries. -/
noncomputable def transferOneRegion {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (a : ℝ) (s : ℕ) (reg : List ChartSeg) (g_reg : ℝ) :
    RWTree n (List ChartSeg × List ChartSeg × ℝ × List ((ChartSeg × ChartSeg) × ℝ)) :=
  (evalBoxListDual W i_μ i_v wvals_μ wvals_v reg).bind fun items =>
    let μ_reg := (items.map (fun z => z.2.1)).sum
    let zpairs := items.map (fun z => ((z.1, ChartSeg.empty), z.2.2))
    let coeff := g_reg - a
    let h := Nat.floor |coeff|
    let x := |coeff| - (h : ℝ)
    let intCopies := (List.replicate h reg).flatten
    if 0 ≤ coeff then
      if μ_reg ≤ 0 then
        .pure (intCopies, [], μ_reg, zpairs)
      else
        let m := Nat.ceil (x * (2 : ℝ) ^ s)
        (dyadicBoxesAux W i_μ i_v wvals_μ wvals_v true s m items).map fun frac =>
          (intCopies ++ frac, [], μ_reg, zpairs)
    else
      if μ_reg ≤ 0 then
        .pure ([], intCopies ++ reg, μ_reg, zpairs)
      else
        let m := Nat.floor (x * (2 : ℝ) ^ s)
        (dyadicBoxesAux W i_μ i_v wvals_μ wvals_v false s m items).map fun frac =>
          ([], intCopies ++ frac, μ_reg, zpairs)

lemma transferOneRegion_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (a : ℝ) (s : ℕ) (reg : List ChartSeg) (g_reg : ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s₀ => (V i_μ).val (Set.Icc s₀.a s₀.b)))
    (hw_v : wvals_v = W.segs.map (fun s₀ => (V i_v).val (Set.Icc s₀.a s₀.b)))
    (hreg_val : ∀ b ∈ reg, b.Valid)
    (hg_abs : |g_reg| ≤ 1)
    (ha_abs : |a| ≤ 20) :
    RWTree.Spec V
      (fun res =>
        let (L_add, R_add, μ_reg, zpairs) := res
        (∀ b ∈ L_add, b.Valid) ∧
        (∀ b ∈ R_add, b.Valid) ∧
        L_add.length + R_add.length ≤ 22 * reg.length + s ∧
        (g_reg - a) * boxListMeasure W (V i_μ) reg ≤
          boxListMeasure W (V i_μ) L_add - boxListMeasure W (V i_μ) R_add ∧
        boxListMeasure W (V i_v) L_add - boxListMeasure W (V i_v) R_add ≤
          (g_reg - a) * boxListMeasure W (V i_v) reg +
            ((1 / 2 : ℝ) ^ s) * boxListMeasure W (V i_v) reg ∧
        μ_reg = boxListMeasure W (V i_μ) reg ∧
        zpairs.length = reg.length ∧
        (zpairs.map Prod.snd).sum = boxListMeasure W (V i_v) reg ∧
        (∀ e ∈ zpairs,
          e.1.1.Valid ∧ e.1.2.Valid ∧
          Disjoint e.1.1.toSet e.1.2.toSet ∧
          (μ_reg = 0 →
            (V i_μ).val (W.restrict e.1.1).toSet = (V i_μ).val (W.restrict e.1.2).toSet) ∧
          e.2 = |(V i_v).val (W.restrict e.1.1).toSet - (V i_v).val (W.restrict e.1.2).toSet|))
      (4 * reg.length + 5 * s)
      (transferOneRegion W i_μ i_v wvals_μ wvals_v a s reg g_reg) := by
  unfold transferOneRegion
  refine (evalBoxListDual_spec V W i_μ i_v wvals_μ wvals_v reg hW hw_μ hw_v hreg_val).bind ?_
  rintro items ⟨hlen_it, hall_it, hsum_μ, hsum_v⟩
  have hall_clean : ∀ z ∈ items,
      z.1.Valid ∧
      z.2.1 = (V i_μ).val (W.restrict z.1).toSet ∧
      z.2.2 = (V i_v).val (W.restrict z.1).toSet :=
    fun z hz => ⟨(hall_it z hz).1, (hall_it z hz).2.2.1, (hall_it z hz).2.2.2⟩
  set μ_reg := (items.map (fun z => z.2.1)).sum
  set v_reg := boxListMeasure W (V i_v) reg
  set zpairs := items.map (fun z => ((z.1, ChartSeg.empty), z.2.2))
  set coeff := g_reg - a
  set h := Nat.floor |coeff|
  set x := |coeff| - (h : ℝ)
  set intCopies := (List.replicate h reg).flatten
  have hμ_reg_eq : μ_reg = boxListMeasure W (V i_μ) reg := hsum_μ
  have hv_reg_eq : (items.map (fun z => z.2.2)).sum = v_reg := hsum_v
  have hμ_reg_nn : 0 ≤ μ_reg := hμ_reg_eq ▸ boxListMeasure_nonneg W (V i_μ) reg
  have hv_reg_nn : 0 ≤ v_reg := boxListMeasure_nonneg W (V i_v) reg
  -- Coefficient decomposition bounds: `h ≤ 21` and `0 ≤ x < 1`
  have hcoeff_le : |coeff| ≤ 21 := by
    have htri : |g_reg - a| ≤ |g_reg| + |a| := abs_sub g_reg a
    dsimp [coeff]
    linarith
  have hh_cast_le : (h : ℝ) ≤ |coeff| := Nat.floor_le (abs_nonneg coeff)
  have hh_lt_one : |coeff| < (h : ℝ) + 1 := Nat.lt_floor_add_one |coeff|
  have hh_le21 : h ≤ 21 := by
    have : (h : ℝ) ≤ ((21 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  have hx_nn : 0 ≤ x := by dsimp [x]; linarith
  have hx_lt1 : x < 1 := by dsimp [x]; linarith
  -- Properties of `intCopies` and `zpairs`
  have hint_val : ∀ b ∈ intCopies, b.Valid :=
    fun b hb => hreg_val b (mem_replicate_flatten hb)
  have hint_len : intCopies.length = h * reg.length := replicate_flatten_length h reg
  have hint_len_le : intCopies.length ≤ 21 * reg.length := by
    rw [hint_len]
    exact Nat.mul_le_mul_right reg.length hh_le21
  have hint_μ : boxListMeasure W (V i_μ) intCopies = (h : ℝ) * μ_reg := by
    rw [boxListMeasure_replicate_flatten, hμ_reg_eq]
  have hint_v : boxListMeasure W (V i_v) intCopies = (h : ℝ) * v_reg :=
    boxListMeasure_replicate_flatten W (V i_v) h reg
  have hzpairs_len : zpairs.length = reg.length := by
    simp [zpairs, hlen_it]
  have hzpairs_sum : (zpairs.map Prod.snd).sum = v_reg := by
    dsimp [zpairs]
    rw [List.map_map]
    exact hv_reg_eq
  have hzpairs_all : ∀ e ∈ zpairs,
      e.1.1.Valid ∧ e.1.2.Valid ∧
      Disjoint e.1.1.toSet e.1.2.toSet ∧
      (μ_reg = 0 →
        (V i_μ).val (W.restrict e.1.1).toSet = (V i_μ).val (W.restrict e.1.2).toSet) ∧
      e.2 = |(V i_v).val (W.restrict e.1.1).toSet - (V i_v).val (W.restrict e.1.2).toSet| := by
    intro e he
    rcases List.mem_map.mp he with ⟨z, hz, rfl⟩
    obtain ⟨hz_v, hz_μ_eq, hz_v_eq⟩ := hall_clean z hz
    dsimp only
    refine ⟨hz_v, ChartSeg.empty_valid, by simp, ?_, ?_⟩
    · intro hμ0
      have hz_le : z.2.1 ≤ μ_reg := by
        dsimp [μ_reg]
        refine List.single_le_sum (fun w hw => ?_) z.2.1 (List.mem_map_of_mem hz)
        rcases List.mem_map.mp hw with ⟨z', hz', rfl⟩
        rw [(hall_clean z' hz').2.1]
        exact (V i_μ).val_nonneg _
      have hz_nn : 0 ≤ z.2.1 := hz_μ_eq ▸ (V i_μ).val_nonneg _
      have hz0 : (V i_μ).val (W.restrict z.1).toSet = 0 := by linarith
      rw [hz0, Chart.restrict_empty, (V i_μ).val_empty]
    · rw [Chart.restrict_empty, (V i_v).val_empty, sub_zero, ← hz_v_eq,
        abs_of_nonneg (hz_v_eq ▸ (V i_v).val_nonneg _)]
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  have hhalf_eq : (1 / 2 : ℝ) ^ s = 1 / ((2 : ℝ) ^ s) := by rw [div_pow, one_pow]
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := pow_nonneg (by norm_num) s
  dsimp only
  by_cases hsign : 0 ≤ coeff
  · -- Positive region: `coeff ≥ 0`, `coeff = h + x`
    simp only [hsign, ↓reduceIte]
    have hcoeff_eq : coeff = (h : ℝ) + x := by
      dsimp [x]
      rw [abs_of_nonneg hsign]
      ring
    by_cases hμ0 : μ_reg ≤ 0
    · simp only [hμ0, ↓reduceIte]
      have hμ_zero : μ_reg = 0 := le_antisymm hμ0 hμ_reg_nn
      have hlen_tot0 : intCopies.length + ([] : List ChartSeg).length ≤ 22 * reg.length + s := by
        rw [List.length_nil]
        omega
      refine (.pure ⟨hint_val, by simp, hlen_tot0, ?_, ?_,
        hμ_reg_eq, hzpairs_len, hzpairs_sum, hzpairs_all⟩ :
        RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · rw [boxListMeasure_nil, sub_zero, hint_μ, ← hμ_reg_eq, hμ_zero, mul_zero, mul_zero]
      · rw [boxListMeasure_nil, sub_zero, hint_v]
        have h1 : (h : ℝ) * v_reg ≤ ((h : ℝ) + x) * v_reg :=
          mul_le_mul_of_nonneg_right (by linarith) hv_reg_nn
        have h2 : 0 ≤ ((1 / 2 : ℝ) ^ s) * v_reg := mul_nonneg hpow_nn hv_reg_nn
        rw [hcoeff_eq]
        linarith
    · simp only [hμ0, ↓reduceIte]
      set m := Nat.ceil (x * (2 : ℝ) ^ s)
      have hx2s_nn : 0 ≤ x * (2 : ℝ) ^ s := mul_nonneg hx_nn h2s_pos.le
      have hx2s_lt : x * (2 : ℝ) ^ s < (2 : ℝ) ^ s := by
        calc
          x * (2 : ℝ) ^ s < 1 * (2 : ℝ) ^ s := mul_lt_mul_of_pos_right hx_lt1 h2s_pos
          _ = (2 : ℝ) ^ s := one_mul _
      have hm_le : m ≤ 2 ^ s := by
        have hlt1 : (m : ℝ) < ((2 ^ s + 1 : ℕ) : ℝ) := by
          have hc := Nat.ceil_lt_add_one hx2s_nn
          push_cast
          linarith
        have hnat : m < 2 ^ s + 1 := Nat.cast_lt.mp hlt1
        omega
      set y : ℝ := (m : ℝ) / (2 : ℝ) ^ s
      have hx_le_y : x ≤ y := by
        dsimp [y]
        rw [le_div_iff₀ h2s_pos]
        exact Nat.le_ceil _
      have hy_le_x : y ≤ x + (1 / 2 : ℝ) ^ s := by
        dsimp [y]
        rw [hhalf_eq, div_le_iff₀ h2s_pos]
        have hc : (m : ℝ) ≤ x * (2 : ℝ) ^ s + 1 := (Nat.ceil_lt_add_one hx2s_nn).le
        have hmul_rhs : (x + 1 / (2 : ℝ) ^ s) * (2 : ℝ) ^ s = x * (2 : ℝ) ^ s + 1 := by
          rw [add_mul, div_mul_cancel₀ 1 h2s_pos.ne']
        linarith
      refine spec_map (dyadicBoxesAux_spec V W i_μ i_v wvals_μ wvals_v true s m items
        hW hw_μ hw_v hall_clean hm_le) ?_
      rintro frac ⟨hfrac_len, hfrac_all, _, hfrac_μ, hfrac_v⟩
      simp only [↓reduceIte] at hfrac_v
      have hfrac_val : ∀ b ∈ intCopies ++ frac, b.Valid := by
        intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hint_val b h1
        · exact (hfrac_all b h2).1
      have hlen_tot : (intCopies ++ frac).length + ([] : List ChartSeg).length ≤
          22 * reg.length + s := by
        rw [List.length_append, List.length_nil]
        rw [hlen_it] at hfrac_len
        omega
      refine ⟨hfrac_val, by simp, hlen_tot, ?_, ?_,
        hμ_reg_eq, hzpairs_len, hzpairs_sum, hzpairs_all⟩
      · rw [boxListMeasure_nil, sub_zero, boxListMeasure_append, hint_μ]
        rw [← hμ_reg_eq, show boxListMeasure W (V i_μ) frac = y * μ_reg from hfrac_μ, hcoeff_eq]
        have : ((h : ℝ) + x) * μ_reg ≤ ((h : ℝ) + y) * μ_reg :=
          mul_le_mul_of_nonneg_right (by linarith) hμ_reg_nn
        linarith
      · rw [boxListMeasure_nil, sub_zero, boxListMeasure_append, hint_v]
        have hfv : boxListMeasure W (V i_v) frac ≤ y * v_reg := by
          rw [← hv_reg_eq]; exact hfrac_v
        have hy_v : ((h : ℝ) + y) * v_reg ≤ ((h : ℝ) + x + (1 / 2 : ℝ) ^ s) * v_reg :=
          mul_le_mul_of_nonneg_right (by linarith) hv_reg_nn
        rw [hcoeff_eq]
        linarith
  · -- Negative region: `coeff < 0`, `coeff = -(h + x)`
    simp only [hsign, ↓reduceIte]
    have hcoeff_neg : coeff < 0 := lt_of_not_ge hsign
    have hcoeff_eq : coeff = -((h : ℝ) + x) := by
      dsimp [x]
      rw [abs_of_neg hcoeff_neg]
      ring
    by_cases hμ0 : μ_reg ≤ 0
    · simp only [hμ0, ↓reduceIte]
      have hμ_zero : μ_reg = 0 := le_antisymm hμ0 hμ_reg_nn
      have hR_val : ∀ b ∈ intCopies ++ reg, b.Valid := by
        intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hint_val b h1
        · exact hreg_val b h2
      have hlen_tot : ([] : List ChartSeg).length + (intCopies ++ reg).length ≤
          22 * reg.length + s := by
        rw [List.length_nil, List.length_append]
        omega
      refine (.pure ⟨by simp, hR_val, hlen_tot, ?_, ?_,
        hμ_reg_eq, hzpairs_len, hzpairs_sum, hzpairs_all⟩ :
        RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · rw [boxListMeasure_nil, boxListMeasure_append, hint_μ, ← hμ_reg_eq, hμ_zero]
        ring_nf
        exact le_rfl
      · rw [boxListMeasure_nil, zero_sub, boxListMeasure_append, hint_v]
        have h1 : ((h : ℝ) + x) * v_reg ≤ ((h : ℝ) + 1) * v_reg :=
          mul_le_mul_of_nonneg_right (by linarith) hv_reg_nn
        have h2 : 0 ≤ ((1 / 2 : ℝ) ^ s) * v_reg := mul_nonneg hpow_nn hv_reg_nn
        have hreg_v_eq : boxListMeasure W (V i_v) reg = v_reg := rfl
        rw [hreg_v_eq, hcoeff_eq]
        linarith
    · simp only [hμ0, ↓reduceIte]
      set m := Nat.floor (x * (2 : ℝ) ^ s)
      have hx2s_nn : 0 ≤ x * (2 : ℝ) ^ s := mul_nonneg hx_nn h2s_pos.le
      have hx2s_le : x * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ s := by
        calc
          x * (2 : ℝ) ^ s ≤ 1 * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_right hx_lt1.le h2s_pos.le
          _ = (2 : ℝ) ^ s := one_mul _
      have hm_le : m ≤ 2 ^ s := by
        have hle1 : (m : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
          have hf := Nat.floor_le hx2s_nn
          push_cast
          linarith
        exact Nat.cast_le.mp hle1
      set y : ℝ := (m : ℝ) / (2 : ℝ) ^ s
      have hy_le_x : y ≤ x := by
        dsimp [y]
        rw [div_le_iff₀ h2s_pos]
        exact Nat.floor_le hx2s_nn
      have hx_le_y : x - (1 / 2 : ℝ) ^ s ≤ y := by
        dsimp [y]
        rw [hhalf_eq, le_div_iff₀ h2s_pos]
        have hf : x * (2 : ℝ) ^ s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul_lhs : (x - 1 / (2 : ℝ) ^ s) * (2 : ℝ) ^ s = x * (2 : ℝ) ^ s - 1 := by
          rw [sub_mul, div_mul_cancel₀ 1 h2s_pos.ne']
        linarith
      refine spec_map (dyadicBoxesAux_spec V W i_μ i_v wvals_μ wvals_v false s m items
        hW hw_μ hw_v hall_clean hm_le) ?_
      rintro frac ⟨hfrac_len, hfrac_all, _, hfrac_μ, hfrac_v⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hfrac_v
      have hfrac_val : ∀ b ∈ intCopies ++ frac, b.Valid := by
        intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hint_val b h1
        · exact (hfrac_all b h2).1
      have hlen_tot : ([] : List ChartSeg).length + (intCopies ++ frac).length ≤
          22 * reg.length + s := by
        rw [List.length_nil, List.length_append]
        rw [hlen_it] at hfrac_len
        omega
      refine ⟨by simp, hfrac_val, hlen_tot, ?_, ?_,
        hμ_reg_eq, hzpairs_len, hzpairs_sum, hzpairs_all⟩
      · rw [boxListMeasure_nil, zero_sub, boxListMeasure_append, hint_μ]
        rw [← hμ_reg_eq, show boxListMeasure W (V i_μ) frac = y * μ_reg from hfrac_μ, hcoeff_eq]
        have : ((h : ℝ) + y) * μ_reg ≤ ((h : ℝ) + x) * μ_reg :=
          mul_le_mul_of_nonneg_right (by linarith) hμ_reg_nn
        linarith
      · rw [boxListMeasure_nil, zero_sub, boxListMeasure_append, hint_v]
        have hfv : y * v_reg ≤ boxListMeasure W (V i_v) frac := by
          rw [← hv_reg_eq]; exact hfrac_v
        have hy_v : ((h : ℝ) + x - (1 / 2 : ℝ) ^ s) * v_reg ≤ ((h : ℝ) + y) * v_reg :=
          mul_le_mul_of_nonneg_right (by linarith) hv_reg_nn
        rw [hcoeff_eq]
        linarith

/-- Process all `b₀` regions of `E` sequentially via `transferOneRegion`. -/
noncomputable def transferRegionsList {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (a : ℝ) (s : ℕ) :
    List (List ChartSeg × ℝ) →
      RWTree n (List ChartSeg × List ChartSeg × ℝ × List ((ChartSeg × ChartSeg) × ℝ))
  | [] => .pure ([], [], 0, [])
  | (reg, g_reg) :: rest =>
      (transferOneRegion W i_μ i_v wvals_μ wvals_v a s reg g_reg).bind
        fun (L₁, R₁, μ₁, zp₁) =>
          (transferRegionsList W i_μ i_v wvals_μ wvals_v a s rest).map
            fun (L₂, R₂, μ₂, zp₂) =>
              (L₁ ++ L₂, R₁ ++ R₂, μ₁ + μ₂, zp₁ ++ zp₂)

lemma transferRegionsList_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (a : ℝ) (s : ℕ) (regions : List (List ChartSeg × ℝ))
    (hw_μ : wvals_μ = W.segs.map (fun s₀ => (V i_μ).val (Set.Icc s₀.a s₀.b)))
    (hw_v : wvals_v = W.segs.map (fun s₀ => (V i_v).val (Set.Icc s₀.a s₀.b)))
    (hregs_val : ∀ rg ∈ regions, (∀ b ∈ rg.1, b.Valid) ∧ |rg.2| ≤ 1)
    (ha_abs : |a| ≤ 20) :
    RWTree.Spec V
      (fun res =>
        let (L_reg, R_reg, μ_E, allZPairs) := res
        (∀ b ∈ L_reg, b.Valid) ∧
        (∀ b ∈ R_reg, b.Valid) ∧
        L_reg.length + R_reg.length ≤ 22 * regionRunCount regions + regions.length * s ∧
        regionStepIntegral W (V i_μ) regions - a * regionTotalMeasure W (V i_μ) regions ≤
          boxListMeasure W (V i_μ) L_reg - boxListMeasure W (V i_μ) R_reg ∧
        boxListMeasure W (V i_v) L_reg - boxListMeasure W (V i_v) R_reg ≤
          regionStepIntegral W (V i_v) regions - a * regionTotalMeasure W (V i_v) regions +
            ((1 / 2 : ℝ) ^ s) * regionTotalMeasure W (V i_v) regions ∧
        μ_E = regionTotalMeasure W (V i_μ) regions ∧
        allZPairs.length = regionRunCount regions ∧
        (allZPairs.map Prod.snd).sum = regionTotalMeasure W (V i_v) regions ∧
        (∀ e ∈ allZPairs,
          e.1.1.Valid ∧ e.1.2.Valid ∧
          Disjoint e.1.1.toSet e.1.2.toSet ∧
          (μ_E = 0 →
            (V i_μ).val (W.restrict e.1.1).toSet = (V i_μ).val (W.restrict e.1.2).toSet) ∧
          e.2 = |(V i_v).val (W.restrict e.1.1).toSet - (V i_v).val (W.restrict e.1.2).toSet|))
      (4 * regionRunCount regions + 5 * (regions.length * s))
      (transferRegionsList W i_μ i_v wvals_μ wvals_v a s regions) := by
  induction regions with
  | nil =>
      dsimp [transferRegionsList, regionRunCount, regionStepIntegral, regionTotalMeasure]
      exact .pure ⟨by simp, by simp, by simp, by simp, by simp, rfl, rfl, rfl, by simp⟩
  | cons rg rest ih =>
      rcases rg with ⟨reg, g_reg⟩
      obtain ⟨hreg_v, hg_abs⟩ := hregs_val (reg, g_reg) List.mem_cons_self
      have hrest_v : ∀ rg' ∈ rest, (∀ b ∈ rg'.1, b.Valid) ∧ |rg'.2| ≤ 1 :=
        fun rg' hrg' => hregs_val rg' (List.mem_cons_of_mem _ hrg')
      dsimp only [transferRegionsList, regionRunCount, regionStepIntegral, regionTotalMeasure,
        List.map_cons, List.sum_cons, List.length_cons]
      have hbud : (4 * reg.length + 5 * s) + (4 * (rest.map (fun rg => rg.1.length)).sum +
          5 * (rest.length * s)) ≤
          4 * (reg.length + (rest.map (fun rg => rg.1.length)).sum) +
          5 * ((rest.length + 1) * s) := by
        have hmul_add : (rest.length + 1) * s = rest.length * s + s :=
          Nat.add_one_mul rest.length s
        rw [hmul_add]
        omega
      refine ((transferOneRegion_spec V W hW i_μ i_v wvals_μ wvals_v a s reg g_reg
        hw_μ hw_v hreg_v hg_abs ha_abs).bind ?_).mono_budget hbud
      rintro ⟨L₁, R₁, μ₁, zp₁⟩
        ⟨hL1_v, hR1_v, hlen1, hμ1_ineq, hv1_ineq, hμ1_eq, hzp1_len, hzp1_sum, hzp1_all⟩
      dsimp only
      refine spec_map (ih hrest_v) ?_
      rintro ⟨L₂, R₂, μ₂, zp₂⟩
        ⟨hL2_v, hR2_v, hlen2, hμ2_ineq, hv2_ineq, hμ2_eq, hzp2_len, hzp2_sum, hzp2_all⟩
      simp only [regionRunCount, regionStepIntegral, regionTotalMeasure,
        List.map_cons, List.sum_cons] at hlen2 hμ2_ineq hv2_ineq hμ2_eq hzp2_len hzp2_sum ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hμ1_eq, hμ2_eq], ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hL1_v b h1
        · exact hL2_v b h2
      · intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hR1_v b h1
        · exact hR2_v b h2
      · have hmul_add : (rest.length + 1) * s = rest.length * s + s :=
          Nat.add_one_mul rest.length s
        rw [List.length_append, List.length_append, hmul_add]
        omega
      · rw [boxListMeasure_append, boxListMeasure_append]
        linarith
      · rw [boxListMeasure_append, boxListMeasure_append]
        linarith
      · rw [List.length_append, hzp1_len, hzp2_len]
      · rw [List.map_append, List.sum_append, hzp1_sum, hzp2_sum]
      · intro e he
        have hμ1_nn : 0 ≤ μ₁ := hμ1_eq ▸ boxListMeasure_nonneg W (V i_μ) reg
        have hμ2_nn : 0 ≤ μ₂ := hμ2_eq ▸ regionTotalMeasure_nonneg W (V i_μ) rest
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨hv_a, hv_b, hd, h0, heq_d⟩ := hzp1_all e h1
          exact ⟨hv_a, hv_b, hd, fun hsum0 => h0 (by linarith), heq_d⟩
        · obtain ⟨hv_a, hv_b, hd, h0, heq_d⟩ := hzp2_all e h2
          exact ⟨hv_a, hv_b, hd, fun hsum0 => h0 (by linarith), heq_d⟩

end SignedTransferHelpers

/-- `RWTree` subroutine for **Lemma F.1: Transferring a signed comparison** (`res:F.1`, p. 52,
lines 2630–2658).

Returns `(pairs, d)` where `pairs` is a nonempty list of disjoint equal-`μ` chart-interval pairs on
`W` and `d` is their exact largest absolute `v`-difference, using at most `P_list` (`O(P_list)`)
individual Robertson–Webb queries. -/
noncomputable def transferSignedComparison {n : ℕ} (W : Chart) (i_μ i_v : Fin n)
    (wvals_μ wvals_v : List ℝ) (L R : List ChartSeg)
    (regions : List (List ChartSeg × ℝ)) (a ξ : ℝ) :
    RWTree n (List (ChartSeg × ChartSeg) × ℝ) :=
  let s := signedTransferScale ξ
  (transferRegionsList W i_μ i_v wvals_μ wvals_v a s regions).bind
    fun (L_reg, R_reg, μ_E, allZPairs) =>
      let L' := L ++ L_reg
      let R' := R ++ R_reg
      (evalBoxListSingle W i_v wvals_v L').bind fun v_L' =>
        (evalBoxListSingle W i_v wvals_v R').bind fun v_R' =>
          let getMainEntry : RWTree n ((ChartSeg × ChartSeg) × ℝ) :=
            if v_L' < v_R' then
              (intervalListTest W i_μ i_v wvals_μ wvals_v L' R').bind fun LR =>
                (evalChartInterval W LR.1 i_v wvals_v).bind fun v₁ =>
                  (evalChartInterval W LR.2 i_v wvals_v).map fun v₂ =>
                    (LR, |v₁ - v₂|)
            else
              .pure ((ChartSeg.empty, ChartSeg.empty), 0)
          getMainEntry.map fun mainEntry =>
            let extra := if μ_E ≤ 0 then allZPairs else []
            let d := maxEntryDiff mainEntry extra
            ((mainEntry :: extra).map Prod.fst, d)

/-- **Lemma F.1: Transferring a signed comparison** (`res:F.1`, Appendix F.3, p. 52,
lines 2630–2658).

Let `μ = V i_μ` and `v = V i_v` be readers of a recorded working chart `W`, `L, R` be lists of
chart intervals with `t = L.length + R.length` terms in all, and `regions` be `b₀ = regions.length`
recorded regions of `E` with `c_E = regionRunCount regions` runs in total and step values
`|g_k| ≤ 1`. Suppose `|a| ≤ 20` and
`μ(L) - μ(R) + ∫_E g dμ ≥ a * μ(E)`.
For `0 < ξ ≤ 1 / 2`, put `s = ⌈log₂(1 / ξ)⌉` and
`P_list = 1000 * (1 + t + c_E + (b₀ + 1) * s)`. Using at most `P_list` (`O(P_list)`) individual
queries, `transferSignedComparison` records a nonempty list `pairs` of disjoint equal-`μ` intervals
and their largest absolute `v`-difference `d`, satisfying inequality (F.1):
`v(L) - v(R) + ∫_E g dv ≥ a * v(E) - ξ * v(E) - P_list * d`,
and when `μ(E) = 0`, also `v(E) ≤ c_E * d`. -/
theorem lemma_F1_transfer_signed_comparison {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (L R : List ChartSeg)
    (regions : List (List ChartSeg × ℝ))
    (a ξ : ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s₀ => (V i_μ).val (Set.Icc s₀.a s₀.b)))
    (hw_v : wvals_v = W.segs.map (fun s₀ => (V i_v).val (Set.Icc s₀.a s₀.b)))
    (hL_val : ∀ b ∈ L, b.Valid)
    (hR_val : ∀ b ∈ R, b.Valid)
    (hregs_val : ∀ rg ∈ regions, (∀ b ∈ rg.1, b.Valid) ∧ |rg.2| ≤ 1)
    (ha_abs : |a| ≤ 20)
    (hξ0 : 0 < ξ) (_hξ_half : ξ ≤ 1 / 2)
    (hmodel_cmp :
      a * regionTotalMeasure W (V i_μ) regions ≤
        boxListMeasure W (V i_μ) L - boxListMeasure W (V i_μ) R +
          regionStepIntegral W (V i_μ) regions) :
    let t := L.length + R.length
    let c_E := regionRunCount regions
    let b₀ := regions.length
    let s := signedTransferScale ξ
    let P_list := signedTransferPoly t c_E b₀ s
    RWTree.Spec V
      (fun res =>
        let (pairs, d) := res
        pairs ≠ [] ∧
        0 ≤ d ∧
        (∀ p ∈ pairs,
          p.1.Valid ∧ p.2.Valid ∧
          (W.restrict p.1).Valid ∧ (W.restrict p.2).Valid ∧
          Disjoint p.1.toSet p.2.toSet ∧
          Disjoint (W.restrict p.1).toSet (W.restrict p.2).toSet ∧
          (V i_μ).val (W.restrict p.1).toSet = (V i_μ).val (W.restrict p.2).toSet ∧
          |(V i_v).val (W.restrict p.1).toSet - (V i_v).val (W.restrict p.2).toSet| ≤ d) ∧
        (∃ p ∈ pairs,
          |(V i_v).val (W.restrict p.1).toSet - (V i_v).val (W.restrict p.2).toSet| = d) ∧
        a * regionTotalMeasure W (V i_v) regions -
            ξ * regionTotalMeasure W (V i_v) regions - (P_list : ℝ) * d ≤
          boxListMeasure W (V i_v) L - boxListMeasure W (V i_v) R +
            regionStepIntegral W (V i_v) regions ∧
        (regionTotalMeasure W (V i_μ) regions = 0 →
          regionTotalMeasure W (V i_v) regions ≤ (c_E : ℝ) * d))
      (signedTransferPoly (L.length + R.length) (regionRunCount regions)
        regions.length (signedTransferScale ξ))
      (transferSignedComparison W i_μ i_v wvals_μ wvals_v L R regions a ξ) := by
  dsimp only
  set t := L.length + R.length
  set c_E := regionRunCount regions
  set b₀ := regions.length
  set s := signedTransferScale ξ
  set P_list := signedTransferPoly t c_E b₀ s
  have hscale_le : ((1 / 2 : ℝ) ^ s) ≤ ξ := signedTransferScale_spec hξ0
  unfold transferSignedComparison
  -- We allocate `4 * c_E + 5 * (b₀ * s)` for step 1 and the rest of `P_list` for steps 2–5
  set remBud := 11 * (t + 22 * c_E + b₀ * s) + 13
  have hbud_top : (4 * c_E + 5 * (b₀ * s)) + remBud ≤ P_list := by
    dsimp [P_list, signedTransferPoly, remBud]
    rw [Nat.succ_mul b₀ s]
    omega
  refine ((transferRegionsList_spec V W hW i_μ i_v wvals_μ wvals_v a s regions
    hw_μ hw_v hregs_val ha_abs).bind ?_).mono_budget hbud_top
  rintro ⟨L_reg, R_reg, μ_E, allZPairs⟩
    ⟨hLreg_v, hRreg_v, hreg_len, hμ_reg_ineq, hv_reg_ineq, hμE_eq, hzp_len, hzp_sum, hzp_all⟩
  dsimp only
  set L' := L ++ L_reg
  set R' := R ++ R_reg
  set T₀ := L'.length + R'.length
  have hT0_le : T₀ ≤ t + 22 * c_E + b₀ * s := by
    dsimp [T₀, L', R', t, c_E, b₀] at hreg_len ⊢
    rw [List.length_append, List.length_append]
    omega
  have h6T0_le_P : 6 * T₀ + 4 ≤ P_list := by
    dsimp [P_list, signedTransferPoly]
    rw [Nat.succ_mul b₀ s]
    omega
  have hbud_inner : 2 * L'.length + (2 * R'.length + ((9 * T₀ + 9) + 4)) ≤ remBud := by
    dsimp [remBud, T₀] at hT0_le ⊢
    omega
  have hL'_val : ∀ b ∈ L', b.Valid := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact hL_val b h1
    · exact hLreg_v b h2
  have hR'_val : ∀ b ∈ R', b.Valid := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact hR_val b h1
    · exact hRreg_v b h2
  -- Verify `μ(R') ≤ μ(L')` and the `v`-upper bound on `v(L') - v(R')`
  have hμ_L'_ge_R' : boxListMeasure W (V i_μ) R' ≤ boxListMeasure W (V i_μ) L' := by
    dsimp [L', R']
    rw [boxListMeasure_append, boxListMeasure_append]
    linarith
  have hv_E_nn : 0 ≤ regionTotalMeasure W (V i_v) regions :=
    regionTotalMeasure_nonneg W (V i_v) regions
  have hv_L'_sub_R'_le :
      boxListMeasure W (V i_v) L' - boxListMeasure W (V i_v) R' ≤
        boxListMeasure W (V i_v) L - boxListMeasure W (V i_v) R +
          regionStepIntegral W (V i_v) regions -
          a * regionTotalMeasure W (V i_v) regions +
          ξ * regionTotalMeasure W (V i_v) regions := by
    dsimp [L', R']
    rw [boxListMeasure_append, boxListMeasure_append]
    have hxi_mul :
        ((1 / 2 : ℝ) ^ s) * regionTotalMeasure W (V i_v) regions ≤
          ξ * regionTotalMeasure W (V i_v) regions :=
      mul_le_mul_of_nonneg_right hscale_le hv_E_nn
    linarith
  refine ((evalBoxListSingle_spec V W i_v wvals_v L' hW hw_v).bind ?_).mono_budget hbud_inner
  intro v_L' hv_L'
  refine (evalBoxListSingle_spec V W i_v wvals_v R' hW hw_v).bind ?_
  intro v_R' hv_R'
  -- Specify `getMainEntry` in both branches of `if v_L' < v_R'`
  have hmain_spec :
      RWTree.Spec V
        (fun mainEntry =>
          mainEntry.1.1.Valid ∧ mainEntry.1.2.Valid ∧
          Disjoint mainEntry.1.1.toSet mainEntry.1.2.toSet ∧
          (V i_μ).val (W.restrict mainEntry.1.1).toSet =
            (V i_μ).val (W.restrict mainEntry.1.2).toSet ∧
          mainEntry.2 =
            |(V i_v).val (W.restrict mainEntry.1.1).toSet -
             (V i_v).val (W.restrict mainEntry.1.2).toSet| ∧
          v_R' - v_L' ≤ (P_list : ℝ) * mainEntry.2)
        ((9 * T₀ + 9) + 4)
        (if v_L' < v_R' then
          (intervalListTest W i_μ i_v wvals_μ wvals_v L' R').bind fun LR =>
            (evalChartInterval W LR.1 i_v wvals_v).bind fun v₁ =>
              (evalChartInterval W LR.2 i_v wvals_v).map fun v₂ =>
                (LR, |v₁ - v₂|)
         else
          .pure ((ChartSeg.empty, ChartSeg.empty), 0)) := by
    split_ifs with hlt_v
    · have hv_gt' :
          (L'.map (fun b => (V i_v).val (W.restrict b).toSet)).sum <
            (R'.map (fun b => (V i_v).val (W.restrict b).toSet)).sum := by
        dsimp [boxListMeasure] at hv_L' hv_R'
        linarith
      have hμ_ge' :
          (R'.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum ≤
            (L'.map (fun b => (V i_μ).val (W.restrict b).toSet)).sum := hμ_L'_ge_R'
      refine (lemma_A4_part1_list_alignment V W hW i_μ i_v wvals_μ wvals_v L' R'
        hw_μ hw_v hL'_val hR'_val hμ_ge' hv_gt').bind ?_
      rintro LR ⟨hv1, hv2, _, _, _, _, hd1, _, hμ_eq, hgap⟩
      change RWTree.Spec V _ (2 + 2) _
      refine (evalChartInterval_spec V W LR.1 i_v wvals_v hW hw_v).bind ?_
      intro v₁ hv₁
      refine spec_map (evalChartInterval_spec V W LR.2 i_v wvals_v hW hw_v) ?_
      intro v₂ hv₂
      dsimp only
      have hd_eq :
          |v₁ - v₂| =
            |(V i_v).val (W.restrict LR.1).toSet - (V i_v).val (W.restrict LR.2).toSet| := by
        rw [hv₁, hv₂]
      refine ⟨hv1, hv2, hd1, hμ_eq, hd_eq, ?_⟩
      have h6T0_pos : (0 : ℝ) < 6 * (T₀ : ℝ) + 4 := by positivity
      have h6T0_le_Pr : 6 * (T₀ : ℝ) + 4 ≤ (P_list : ℝ) := by exact_mod_cast h6T0_le_P
      have hexcess_eq :
          (R'.map (fun b => (V i_v).val (W.restrict b).toSet)).sum -
            (L'.map (fun b => (V i_v).val (W.restrict b).toSet)).sum = v_R' - v_L' := by
        dsimp [boxListMeasure] at hv_L' hv_R'
        linarith
      rw [hexcess_eq, ← hd_eq] at hgap
      have hmul1 : v_R' - v_L' ≤ |v₁ - v₂| * (6 * (T₀ : ℝ) + 4) :=
        (div_le_iff₀ h6T0_pos).mp hgap
      calc
        v_R' - v_L' ≤ |v₁ - v₂| * (6 * (T₀ : ℝ) + 4) := hmul1
        _ = (6 * (T₀ : ℝ) + 4) * |v₁ - v₂| := mul_comm _ _
        _ ≤ (P_list : ℝ) * |v₁ - v₂| := mul_le_mul_of_nonneg_right h6T0_le_Pr (abs_nonneg _)
    · refine (.pure ⟨ChartSeg.empty_valid, ChartSeg.empty_valid, by simp, rfl, ?_, ?_⟩ :
        RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le _)
      · simp
      · linarith
  refine spec_map hmain_spec ?_
  rintro mainEntry ⟨hm_v1, hm_v2, hm_disj, hm_μ, hm_d_eq, hm_deficit⟩
  set extra := if μ_E ≤ 0 then allZPairs else []
  set entries := mainEntry :: extra
  set d := maxEntryDiff mainEntry extra
  obtain ⟨hd_upper, ⟨ew, hew_mem, hew_eq⟩⟩ := maxEntryDiff_spec mainEntry extra
  have hd_ge_main : mainEntry.2 ≤ d := hd_upper mainEntry List.mem_cons_self
  have hd_nn : 0 ≤ d := (hm_d_eq ▸ abs_nonneg _).trans hd_ge_main
  have hμE_nn : 0 ≤ μ_E := hμE_eq ▸ regionTotalMeasure_nonneg W (V i_μ) regions
  have hentries_valid : ∀ e ∈ entries,
      e.1.1.Valid ∧ e.1.2.Valid ∧
      Disjoint e.1.1.toSet e.1.2.toSet ∧
      (V i_μ).val (W.restrict e.1.1).toSet = (V i_μ).val (W.restrict e.1.2).toSet ∧
      e.2 = |(V i_v).val (W.restrict e.1.1).toSet - (V i_v).val (W.restrict e.1.2).toSet| := by
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨hm_v1, hm_v2, hm_disj, hm_μ, hm_d_eq⟩
    · dsimp [extra] at hmem
      split_ifs at hmem with hle0
      · have hμE_zero : μ_E = 0 := le_antisymm hle0 hμE_nn
        obtain ⟨h1, h2, h3, h4, h5⟩ := hzp_all e hmem
        exact ⟨h1, h2, h3, h4 hμE_zero, h5⟩
      · simp at hmem
  refine ⟨List.cons_ne_nil _ _, hd_nn, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    obtain ⟨hv1, hv2, hd_box, hμ_eq, hd_val⟩ := hentries_valid e he
    exact ⟨hv1, hv2, W.restrict_valid hW e.1.1, W.restrict_valid hW e.1.2,
      hd_box, W.restrict_disjoint hd_box, hμ_eq, hd_val ▸ hd_upper e he⟩
  · exact ⟨ew.1, List.mem_map_of_mem hew_mem, (hentries_valid ew hew_mem).2.2.2.2.symm.trans hew_eq⟩
  · -- Inequality (F.1)
    have hdeficit_d : v_R' - v_L' ≤ (P_list : ℝ) * d :=
      hm_deficit.trans (mul_le_mul_of_nonneg_left hd_ge_main (Nat.cast_nonneg P_list))
    rw [hv_L', hv_R'] at hdeficit_d
    linarith [hv_L'_sub_R'_le, hdeficit_d]
  · -- Zero-`μ(E)` clause: `μ(E) = 0 → v(E) ≤ c_E * d`
    intro hμ_zero_E
    have hμE_le0 : μ_E ≤ 0 := by linarith
    have hextra_eq : extra = allZPairs := by simp [extra, hμE_le0]
    have hzp_le_d : ∀ y ∈ allZPairs.map Prod.snd, y ≤ d := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      have he_in : e ∈ entries := List.mem_cons_of_mem _ (hextra_eq.symm ▸ he)
      exact hd_upper e he_in
    have list_sum_le_mul : ∀ {ys : List ℝ}, (∀ y ∈ ys, y ≤ d) → ys.sum ≤ (ys.length : ℝ) * d := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons y ys' ih_y =>
          have hy_le : y ≤ d := hys y List.mem_cons_self
          have hys'_le : ys'.sum ≤ (ys'.length : ℝ) * d :=
            ih_y fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')
          simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
    have hsum_le_len :
        (allZPairs.map Prod.snd).sum ≤ ((allZPairs.map Prod.snd).length : ℝ) * d :=
      list_sum_le_mul hzp_le_d
    rw [List.length_map, hzp_len] at hsum_le_len
    rwa [← hzp_sum]

/-- When the runs of `regions` are pairwise disjoint on `W` and partition a held subchart
`E : Chart` (`E.toSet = ⋃ rg ∈ regions, ⋃ b ∈ rg.1, (W.restrict b).toSet`), `regionTotalMeasure`
equals `u.val E.toSet` for every valuation `u`. -/
lemma regionTotalMeasure_eq_subchart_val (W E : Chart) (u : CakeValuation)
    (regions : List (List ChartSeg × ℝ))
    (hE_eq : E.toSet = ⋃ rg ∈ regions, ⋃ b ∈ rg.1, (W.restrict b).toSet)
    (hruns_disj : (regions.flatMap Prod.fst).Pairwise
      (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet)) :
    regionTotalMeasure W u regions = u.val E.toSet := by
  have hflat : regionTotalMeasure W u regions = boxListMeasure W u (regions.flatMap Prod.fst) := by
    clear hE_eq hruns_disj
    induction regions with
    | nil => rfl
    | cons rg rest ih =>
        unfold regionTotalMeasure at ih ⊢
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, boxListMeasure_append, ih]
  have hunion_eq :
      (⋃ b ∈ regions.flatMap Prod.fst, (W.restrict b).toSet) =
        (⋃ rg ∈ regions, ⋃ b ∈ rg.1, (W.restrict b).toSet) := by
    ext x
    simp
  rw [hflat, boxListMeasure_eq_val_biUnion W u hruns_disj, hunion_eq, ← hE_eq]

/-- Subchart corollary of **Lemma F.1** (`res:F.1`, p. 52, lines 2630–2658) written directly in
terms of `(V i_μ).val E.toSet` and `(V i_v).val E.toSet` for a held subchart `E` partitioned by
`regions`. -/
theorem lemma_F1_on_subchart {n : ℕ} (V : Fin n → CakeValuation)
    (W E : Chart) (hW : W.Valid)
    (i_μ i_v : Fin n) (wvals_μ wvals_v : List ℝ)
    (L R : List ChartSeg)
    (regions : List (List ChartSeg × ℝ))
    (a ξ : ℝ)
    (hw_μ : wvals_μ = W.segs.map (fun s₀ => (V i_μ).val (Set.Icc s₀.a s₀.b)))
    (hw_v : wvals_v = W.segs.map (fun s₀ => (V i_v).val (Set.Icc s₀.a s₀.b)))
    (hL_val : ∀ b ∈ L, b.Valid)
    (hR_val : ∀ b ∈ R, b.Valid)
    (hregs_val : ∀ rg ∈ regions, (∀ b ∈ rg.1, b.Valid) ∧ |rg.2| ≤ 1)
    (hE_eq : E.toSet = ⋃ rg ∈ regions, ⋃ b ∈ rg.1, (W.restrict b).toSet)
    (hruns_disj : (regions.flatMap Prod.fst).Pairwise
      (fun b₁ b₂ => Disjoint (W.restrict b₁).toSet (W.restrict b₂).toSet))
    (ha_abs : |a| ≤ 20)
    (hξ0 : 0 < ξ) (hξ_half : ξ ≤ 1 / 2)
    (hmodel_cmp :
      a * (V i_μ).val E.toSet ≤
        boxListMeasure W (V i_μ) L - boxListMeasure W (V i_μ) R +
          regionStepIntegral W (V i_μ) regions) :
    let t := L.length + R.length
    let c_E := regionRunCount regions
    let b₀ := regions.length
    let s := signedTransferScale ξ
    let P_list := signedTransferPoly t c_E b₀ s
    RWTree.Spec V
      (fun res =>
        let (pairs, d) := res
        pairs ≠ [] ∧
        0 ≤ d ∧
        (∀ p ∈ pairs,
          p.1.Valid ∧ p.2.Valid ∧
          (W.restrict p.1).Valid ∧ (W.restrict p.2).Valid ∧
          Disjoint p.1.toSet p.2.toSet ∧
          Disjoint (W.restrict p.1).toSet (W.restrict p.2).toSet ∧
          (V i_μ).val (W.restrict p.1).toSet = (V i_μ).val (W.restrict p.2).toSet ∧
          |(V i_v).val (W.restrict p.1).toSet - (V i_v).val (W.restrict p.2).toSet| ≤ d) ∧
        (∃ p ∈ pairs,
          |(V i_v).val (W.restrict p.1).toSet - (V i_v).val (W.restrict p.2).toSet| = d) ∧
        a * (V i_v).val E.toSet - ξ * (V i_v).val E.toSet - (P_list : ℝ) * d ≤
          boxListMeasure W (V i_v) L - boxListMeasure W (V i_v) R +
            regionStepIntegral W (V i_v) regions ∧
        ((V i_μ).val E.toSet = 0 → (V i_v).val E.toSet ≤ (c_E : ℝ) * d))
      (signedTransferPoly (L.length + R.length) (regionRunCount regions)
        regions.length (signedTransferScale ξ))
      (transferSignedComparison W i_μ i_v wvals_μ wvals_v L R regions a ξ) := by
  have hE_μ := regionTotalMeasure_eq_subchart_val W E (V i_μ) regions hE_eq hruns_disj
  have hE_v := regionTotalMeasure_eq_subchart_val W E (V i_v) regions hE_eq hruns_disj
  refine (lemma_F1_transfer_signed_comparison V W hW i_μ i_v wvals_μ wvals_v L R regions a ξ
    hw_μ hw_v hL_val hR_val hregs_val ha_abs hξ0 hξ_half (hE_μ.symm ▸ hmodel_cmp)).mono_post ?_
  rintro ⟨pairs, d⟩ ⟨hne, hd_nn, hall, hex, hineq, hzero⟩
  rw [hE_μ] at hzero
  rw [hE_v] at hineq hzero
  exact ⟨hne, hd_nn, hall, hex, hineq, hzero⟩

end LeanCubic.UpperBound

