import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import LeanCubic.UpperBound.ChartsAndIntervals
import LeanCubic.UpperBound.MomentRounding
import LeanCubic.UpperBound.PriceGrid
import LeanCubic.UpperBound.DivisionCore
import LeanCubic.UpperBound.MeasuredGapDivision
import LeanCubic.UpperBound.PhysicalDivision
import LeanCubic.UpperBound.GlobalComplexity
import LeanCubic.UpperBound.ProtocolDriver

/-!
# Unconditional Appendix B Physical Division Closure

This module wires together the proved subroutines of Appendix A and Appendix B end-to-end with
**zero unproved subroutine hypotheses**:

1. **Chart Canonicalization, Restricted Valuation Profiles, and Chart-Interval Simulation**:
   Canonicalizes arbitrary pairwise-disjoint segment lists (`ChartCell`, `PriceGrid.Seg`,
   `MeasuredGap.Seg`, `PhysicalDivision.Piece`) into `Precedes`-ordered `ChartsAndIntervals.Chart`s
   preserving `toSet` identically, and simulates any `RWTree` protocol on the restricted valuation
   profile `v.measure.restrict E.toSet` using at most `3` queries per simulated query.
2. **Unconditional Section B.3 Measured-Gap Division (`unconditional_b3_division`)**:
   Instantiates Section B.3's reserve/refund rounding (`MomentRounding.roundMomentsGeneral`),
   log-free option-arm rounding (`MomentRounding.roundMomentsLogFree` + bounded-`k` fallback), and
   fixed-holding price-grid allocation (`PriceGrid.accurateAllocation`) on recorded charts, covering
   both plain physical `v_i`-mean gaps and effective `w dv_i`-mean gaps on unspent accounts.
3. **Unconditional Appendix B Physical Division Compiler (`compilePhysicalDivision`)**:
   Instantiates Section B.1/B.4's binary sequential moment rounding (`roundMomentsLogFree` for
   `R < k^{0.95}`, `roundMomentsGeneral` below the cutoff `K₀ = 16`) and Section B.3's measured-gap
   fallback (`PhysicalDivision.B3Spec`), compiling any valid fractional division input on an
   unspent bank `E : Chart` into pairwise-disjoint physical title grants and child banks with
   within-part entrance tolerances, cross-part future-bank guards, prescribed child plans on
   restarts, and the Section B.5 amortized query bound.
-/

namespace LeanCubic.UpperBound.DivisionToolkitV2

open LeanCubic.UpperBound

open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: Chart Canonicalization, Bridges, and Restricted-Chart Simulation -/

section ChartBridges

/-- Whether a valid `ChartSeg` represents a nonempty subset of `[0, 1]`. -/
noncomputable def segNonempty (s : ChartSeg) : Bool :=
  decide (s.a < s.b) || s.rc

lemma segNonempty_true_iff {s : ChartSeg} (hs : s.Valid) :
    segNonempty s = true ↔ s.a ∈ s.toSet := by
  unfold segNonempty ChartSeg.toSet
  rcases hrc : s.rc with _ | _
  · simp only [Bool.or_false, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, mem_Ico, le_refl,
      true_and]
  · simp only [Bool.or_true, ↓reduceIte, mem_Icc, le_refl, hs.2.1, and_self]

lemma toSet_eq_empty_of_segNonempty_false {s : ChartSeg} (_hs : s.Valid)
    (h : segNonempty s = false) : s.toSet = ∅ := by
  unfold segNonempty at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
  unfold ChartSeg.toSet
  simp only [h.2, Bool.false_eq_true, ↓reduceIte]
  exact Ico_eq_empty (not_lt.mpr h.1)

/-- Total preorder on `ChartSeg` by left endpoint, used for canonical sorting. -/
noncomputable def segLeA (s₁ s₂ : ChartSeg) : Bool :=
  decide (s₁.a ≤ s₂.a)

/-- Two valid, nonempty, disjoint `ChartSeg`s ordered by `s₁.a ≤ s₂.a` satisfy `Precedes s₁ s₂`. -/
lemma precedes_of_le_a_disjoint {s₁ s₂ : ChartSeg}
    (hv₁ : s₁.Valid) (hv₂ : s₂.Valid)
    (hne₁ : segNonempty s₁ = true) (hne₂ : segNonempty s₂ = true)
    (hle : s₁.a ≤ s₂.a) (hdisj : Disjoint s₁.toSet s₂.toSet) :
    ChartSeg.Precedes s₁ s₂ := by
  have ha₁ : s₁.a ∈ s₁.toSet := (segNonempty_true_iff hv₁).mp hne₁
  have ha₂ : s₂.a ∈ s₂.toSet := (segNonempty_true_iff hv₂).mp hne₂
  have hlt_a : s₁.a < s₂.a := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      exact Set.disjoint_left.mp hdisj ha₁ (heq ▸ ha₂)
    · exact hlt
  have hb_le_a : s₁.b ≤ s₂.a := by
    by_contra hnot
    push Not at hnot
    have hin₁ : s₂.a ∈ s₁.toSet := by
      unfold ChartSeg.toSet
      split_ifs
      · exact ⟨hlt_a.le, hnot.le⟩
      · exact ⟨hlt_a.le, hnot⟩
    exact Set.disjoint_left.mp hdisj hin₁ ha₂
  rcases eq_or_lt_of_le hb_le_a with heq_ba | hlt_ba
  · refine Or.inr ⟨heq_ba, ?_⟩
    cases hrc : s₁.rc
    · rfl
    · exfalso
      have hb₁ : s₁.b ∈ s₁.toSet := by
        simp [ChartSeg.toSet, hrc, hv₁.2.1]
      exact Set.disjoint_left.mp hdisj hb₁ (heq_ba ▸ ha₂)
  · exact Or.inl hlt_ba

/-- Union of `toSet` over an arbitrary list of `ChartSeg`s. -/
def segListSet (L : List ChartSeg) : Set ℝ :=
  ⋃ s ∈ L, s.toSet

@[simp]
lemma segListSet_nil : segListSet [] = ∅ := by
  simp [segListSet]

@[simp]
lemma segListSet_cons (s : ChartSeg) (L : List ChartSeg) :
    segListSet (s :: L) = s.toSet ∪ segListSet L := by
  simp [segListSet]

lemma segListSet_append (L₁ L₂ : List ChartSeg) :
    segListSet (L₁ ++ L₂) = segListSet L₁ ∪ segListSet L₂ := by
  ext x; simp [segListSet, or_and_right, exists_or]

lemma chart_toSet_eq_segListSet (C : Chart) : C.toSet = segListSet C.segs := rfl

/-- Canonicalize any list of pairwise-disjoint valid `ChartSeg`s into a `Chart` satisfying
`Chart.Valid` (`Precedes`-sorted) with identical `toSet`, by filtering out empty segments and
sorting by left endpoint. -/
noncomputable def canonicalizeChart (L : List ChartSeg) : Chart :=
  ⟨(L.filter segNonempty).insertionSort (fun s₁ s₂ => s₁.a ≤ s₂.a)⟩

lemma canonicalizeChart_toSet {L : List ChartSeg} (hv : ∀ s ∈ L, s.Valid) :
    (canonicalizeChart L).toSet = segListSet L := by
  rw [chart_toSet_eq_segListSet]
  unfold canonicalizeChart
  dsimp only
  have hperm := List.perm_insertionSort (fun s₁ s₂ : ChartSeg => s₁.a ≤ s₂.a) (L.filter segNonempty)
  have h1 : segListSet ((L.filter segNonempty).insertionSort (fun s₁ s₂ => s₁.a ≤ s₂.a)) =
      segListSet (L.filter segNonempty) := by
    ext x
    simp only [segListSet, mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, hperm.subset hs, hx⟩,
      fun ⟨s, hs, hx⟩ => ⟨s, hperm.symm.subset hs, hx⟩⟩
  rw [h1]
  ext x
  simp only [segListSet, mem_iUnion, List.mem_filter, exists_prop]
  constructor
  · rintro ⟨s, ⟨hs, _⟩, hx⟩
    exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, hx⟩
    refine ⟨s, ⟨hs, ?_⟩, hx⟩
    cases hne : segNonempty s
    · rw [toSet_eq_empty_of_segNonempty_false (hv s hs) hne] at hx
      exact hx.elim
    · rfl

lemma canonicalizeChart_valid {L : List ChartSeg}
    (hv : ∀ s ∈ L, s.Valid)
    (hd : L.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet)) :
    (canonicalizeChart L).Valid := by
  unfold canonicalizeChart
  set F := L.filter segNonempty
  set S := F.insertionSort (fun s₁ s₂ => s₁.a ≤ s₂.a)
  have hperm : List.Perm S F := List.perm_insertionSort _ F
  have hvF : ∀ s ∈ F, s.Valid ∧ segNonempty s = true := by
    intro s hs
    rcases List.mem_filter.mp hs with ⟨hsL, hne⟩
    exact ⟨hv s hsL, hne⟩
  have hvS : ∀ s ∈ S, s.Valid ∧ segNonempty s = true :=
    fun s hs => hvF s (hperm.subset hs)
  have hdF : F.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) :=
    hd.filter _
  have hdS : S.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) :=
    hdF.perm hperm.symm (fun {_ _} h => h.symm)
  have hordS : S.Pairwise (fun s₁ s₂ => s₁.a ≤ s₂.a) :=
    List.pairwise_insertionSort (r := fun s₁ s₂ : ChartSeg => s₁.a ≤ s₂.a) F
  refine ⟨fun s hs => (hvS s hs).1, ?_⟩
  -- Combine `hdS`, `hordS`, and `hvS` into `S.Pairwise ChartSeg.Precedes`
  have combine :
      ∀ (M : List ChartSeg),
        (∀ s ∈ M, s.Valid ∧ segNonempty s = true) →
        M.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) →
        M.Pairwise (fun s₁ s₂ => s₁.a ≤ s₂.a) →
        M.Pairwise ChartSeg.Precedes := by
    intro M
    induction M with
    | nil => intros; exact List.Pairwise.nil
    | cons s ms ih =>
        intro hvm hdm hom
        rcases List.pairwise_cons.mp hdm with ⟨hd_head, hd_tail⟩
        rcases List.pairwise_cons.mp hom with ⟨ho_head, ho_tail⟩
        have hs_ok := hvm s List.mem_cons_self
        have hms_ok : ∀ t ∈ ms, t.Valid ∧ segNonempty t = true :=
          fun t ht => hvm t (List.mem_cons_of_mem _ ht)
        refine List.pairwise_cons.mpr ⟨?_, ih hms_ok hd_tail ho_tail⟩
        intro t ht
        exact precedes_of_le_a_disjoint hs_ok.1 (hms_ok t ht).1 hs_ok.2 (hms_ok t ht).2
          (ho_head t ht) (hd_head t ht)
  exact combine S hvS hdS hordS

/-! ### Segment Conversions Between Modules -/

/-- Convert `MeasuredGap.Seg` to `ChartSeg`. -/
def mgSegToCISeg (s : MeasuredGap.Seg) : ChartSeg := ⟨s.a, s.b, s.rc⟩

/-- Convert `ChartSeg` to `MeasuredGap.Seg`. -/
def ciSegToMGSeg (s : ChartSeg) : MeasuredGap.Seg := ⟨s.a, s.b, s.rc⟩

/-- Convert `MomentRounding.ChartCell` to `MeasuredGap.Seg`. -/
def cellToMGSeg (c : ChartCell) : MeasuredGap.Seg := ⟨c.a, c.b, c.rc⟩

/-- Convert `PriceGrid.Seg` to `MeasuredGap.Seg`. -/
def pgSegToMGSeg (s : PriceGrid.Seg) : MeasuredGap.Seg := ⟨s.a, s.b, s.rc⟩

/-- Convert `MeasuredGap.Seg` to `PriceGrid.Seg`. -/
def mgSegToPGSeg (s : MeasuredGap.Seg) : PriceGrid.Seg := ⟨s.a, s.b, s.rc⟩

/-- Convert `PriceGrid.Seg` to `MomentRounding.ChartCell`. -/
def pgSegToCell (s : PriceGrid.Seg) : ChartCell := ⟨s.a, s.b, s.rc⟩

/-- Convert `MomentRounding.ChartCell` to `PriceGrid.Seg`. -/
def cellToPGSeg (c : ChartCell) : PriceGrid.Seg := ⟨c.a, c.b, c.rc⟩

/-- Convert `PhysicalDivision.Piece` to `ChartSeg`. -/
def pieceToCISeg {Color : Type} (p : PhysicalDivision.Piece Color) : ChartSeg :=
  ⟨p.lo, p.hi, false⟩

/-- Convert `PhysicalDivision.Piece` to `MeasuredGap.Seg`. -/
def pieceToMGSeg {Color : Type} (p : PhysicalDivision.Piece Color) : MeasuredGap.Seg :=
  ⟨p.lo, p.hi, false⟩

@[simp] lemma mgSegToCISeg_toSet (s : MeasuredGap.Seg) :
    (mgSegToCISeg s).toSet = s.toSet := rfl

@[simp] lemma ciSegToMGSeg_toSet (s : ChartSeg) :
    (ciSegToMGSeg s).toSet = s.toSet := rfl

@[simp] lemma cellToMGSeg_toSet (c : ChartCell) :
    (cellToMGSeg c).toSet = c.toSet := rfl

@[simp] lemma pgSegToMGSeg_toSet (s : PriceGrid.Seg) :
    (pgSegToMGSeg s).toSet = s.toSet := rfl

@[simp] lemma mgSegToPGSeg_toSet (s : MeasuredGap.Seg) :
    (mgSegToPGSeg s).toSet = s.toSet := rfl

@[simp] lemma pgSegToCell_toSet (s : PriceGrid.Seg) :
    (pgSegToCell s).toSet = s.toSet := rfl

@[simp] lemma cellToPGSeg_toSet (c : ChartCell) :
    (cellToPGSeg c).toSet = c.toSet := rfl

@[simp] lemma pieceToCISeg_toSet {Color : Type} (p : PhysicalDivision.Piece Color) :
    (pieceToCISeg p).toSet = p.set := by
  simp [pieceToCISeg, ChartSeg.toSet, PhysicalDivision.Piece.set]

@[simp] lemma pieceToMGSeg_toSet {Color : Type} (p : PhysicalDivision.Piece Color) :
    (pieceToMGSeg p).toSet = p.set := by
  simp [pieceToMGSeg, MeasuredGap.Seg.toSet, PhysicalDivision.Piece.set]

/-- Convert a valid `MeasuredGap.Chart` into a canonical `ChartsAndIntervals.Chart`. -/
noncomputable def mgChartToCIChart (C : MeasuredGap.Chart) : Chart :=
  canonicalizeChart (C.map mgSegToCISeg)

lemma mgChartToCIChart_valid {C : MeasuredGap.Chart} (hC : MeasuredGap.ChartValid C) :
    (mgChartToCIChart C).Valid := by
  apply canonicalizeChart_valid
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hC.1 t ht
  · rw [List.pairwise_map]
    exact hC.2

lemma mgChartToCIChart_toSet {C : MeasuredGap.Chart} (hC : MeasuredGap.ChartValid C) :
    (mgChartToCIChart C).toSet = MeasuredGap.chartSet C := by
  unfold mgChartToCIChart
  rw [canonicalizeChart_toSet]
  · ext x
    simp [segListSet, MeasuredGap.chartSet]
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hC.1 t ht

/-! ### Restricted `CakeValuation` and Chart-Interval Simulation in `RWTree` -/

/-- Restrict a `CakeValuation` to any measurable subset `S ⊆ ℝ`: still a finite, nonatomic Borel
measure supported on `Cake = [0, 1]`. -/
noncomputable def restrictCakeVal (v : CakeValuation) (S : Set ℝ) (hS : MeasurableSet S) :
    CakeValuation where
  measure := v.measure.restrict S
  supp := by
    rw [Measure.restrict_apply measurableSet_cake.compl]
    exact measure_mono_null Set.inter_subset_left v.supp
  isFinite := inferInstance
  noAtoms := NoAtoms.mk' fun s hs hpos => by
    rw [Measure.restrict_apply hs] at hpos
    obtain ⟨t, hts, ht_meas, ht_pos, ht_lt⟩ :=
      NoAtoms.exists_measurable_subset_lt (μ := v.measure) (hs.inter hS) hpos
    have htS : t ∩ S = t := Set.inter_eq_left.mpr (hts.trans Set.inter_subset_right)
    refine ⟨t, hts.trans Set.inter_subset_left, ?_, ?_⟩
    · rwa [Measure.restrict_apply ht_meas, htS]
    · rwa [Measure.restrict_apply ht_meas, htS, Measure.restrict_apply hs]

lemma restrictCakeVal_val (v : CakeValuation) {S X : Set ℝ} (hS : MeasurableSet S) :
    (restrictCakeVal v S hS).val X = v.val (X ∩ S) := by
  simp only [CakeValuation.val, restrictCakeVal, Measure.real, Measure.restrict_apply' hS]

lemma restrictCakeVal_setIntegral (v : CakeValuation) {S X : Set ℝ} (hS : MeasurableSet S)
    (hX : MeasurableSet X) (F : ℝ → ℝ) :
    ∫ x in X, F x ∂(restrictCakeVal v S hS).measure = ∫ x in X ∩ S, F x ∂v.measure := by
  simp only [restrictCakeVal, Measure.restrict_restrict hX]

/-- Simulate any `RWTree k α` designed for the restricted valuation profile
`i ↦ restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet` directly on the ambient valuation
profile `V` using the recorded `E`-segment values `evals`, at a factor-of-3 query cost (`≤ 2`
queries per `eval`, `≤ 3` queries per `cut`). -/
noncomputable def simulateTreeOnChart {n k : ℕ} {α : Type}
    (E : Chart) (f : Fin k → Fin n) (evals : Fin k → List ℝ) :
    RWTree k α → RWTree n α
  | .pure x => .pure x
  | .eval i a b next =>
      (evalChartInterval E ⟨a, b, true⟩ (f i) (evals i)).bind fun r =>
        simulateTreeOnChart E f evals (next r)
  | .cut i a t next =>
      (evalChartIntervalWithSegs E ⟨a, 1, true⟩ (f i) (evals i)).bind fun (_, subVals) =>
        (if t ≤ 0 then .pure a
         else findCutPointPos (f i) 1 (E.restrict ⟨a, 1, true⟩).segs subVals t).bind fun x =>
          simulateTreeOnChart E f evals (next x)

private lemma restrict_Icc_val_eq {v : CakeValuation} {E : Chart} (_hE : E.Valid) {a b : ℝ} :
    (restrictCakeVal v E.toSet E.measurableSet_toSet).val (Set.Icc a b) =
      v.val (E.restrict ⟨a, b, true⟩).toSet := by
  rw [restrictCakeVal_val v E.measurableSet_toSet, E.restrict_toSet, Set.inter_comm]
  rfl

private lemma restrict_Ico_eq_Icc_val (v : CakeValuation) (E : Chart) {a x : ℝ} (hax : a ≤ x) :
    v.val (E.toSet ∩ Set.Ico a x) = v.val (E.toSet ∩ Set.Icc a x) := by
  have hdecomp : E.toSet ∩ Set.Icc a x = (E.toSet ∩ Set.Ico a x) ∪ (E.toSet ∩ {x}) := by
    rw [← Set.inter_union_distrib_left, Set.Ico_union_right hax]
  have hdisj : Disjoint (E.toSet ∩ Set.Ico a x) (E.toSet ∩ {x}) :=
    (by simp : Disjoint (Set.Ico a x) ({x} : Set ℝ)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas : MeasurableSet (E.toSet ∩ {x}) :=
    (Chart.measurableSet_toSet E).inter (measurableSet_singleton x)
  have hzero : v.val (E.toSet ∩ {x}) = 0 :=
    le_antisymm ((v.val_mono Set.inter_subset_right).trans_eq (v.val_singleton x))
      (v.val_nonneg _)
  rw [hdecomp, v.val_union_disjoint hdisj hmeas, hzero, add_zero]

/-- Worst-case `RWTree.Spec` preservation under `simulateTreeOnChart` (at most `3 * q` queries). -/
theorem simulateTreeOnChart_spec {n k : ℕ} {α : Type}
    (V : Fin n → CakeValuation) (E : Chart) (hE : E.Valid)
    (f : Fin k → Fin n) (evals : Fin k → List ℝ)
    (hevals : ∀ i : Fin k, evals i = E.segs.map (fun s => (V (f i)).val (Set.Icc s.a s.b)))
    {post : α → Prop} {q : ℕ} {t : RWTree k α}
    (hs : RWTree.Spec (fun i => restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet) post q t) :
    RWTree.Spec V post (3 * q) (simulateTreeOnChart E f evals t) := by
  induction hs with
  | @pure q₀ x hp =>
      dsimp [simulateTreeOnChart]
      exact .pure hp
  | @eval q₀ i a b next ha0 hab hb1 _ ih =>
      dsimp only [simulateTreeOnChart]
      have hbox : (⟨a, b, true⟩ : ChartSeg).Valid := ⟨ha0, hab, hb1⟩
      have _ := hbox
      have hbud : 2 + 3 * q₀ ≤ 3 * (q₀ + 1) := by omega
      refine ((evalChartInterval_spec V E ⟨a, b, true⟩ (f i) (evals i) hE (hevals i)).bind ?_).mono_budget hbud
      intro r hr
      have hr' : r = (restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet).val (Set.Icc a b) := by
        rw [hr, restrict_Icc_val_eq hE]
      rw [hr']
      exact ih
  | @cut q₀ i a target next ha0 ha1 ht0 ht1 _ ih =>
      dsimp only [simulateTreeOnChart]
      have hbox : (⟨a, 1, true⟩ : ChartSeg).Valid := ⟨ha0, ha1, le_rfl⟩
      have hbud : 2 + (1 + 3 * q₀) ≤ 3 * (q₀ + 1) := by omega
      refine ((evalChartIntervalWithSegs_spec V E ⟨a, 1, true⟩ (f i) (evals i) hE (hevals i)).bind ?_).mono_budget hbud
      rintro ⟨_, subVals⟩ ⟨_, hsub⟩
      dsimp only at hsub ⊢
      have ht1' : target ≤ (V (f i)).val (E.restrict ⟨a, 1, true⟩).toSet := by
        rwa [← restrict_Icc_val_eq hE]
      have hcut :
          RWTree.Spec V
            (fun x => a ≤ x ∧ x ≤ 1 ∧
              (restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet).val (Set.Icc a x) = target)
            1
            (if target ≤ 0 then .pure a
             else findCutPointPos (f i) 1 (E.restrict ⟨a, 1, true⟩).segs subVals target) := by
        split_ifs with hle0
        · have ht_eq : target = 0 := le_antisymm hle0 ht0
          refine (.pure ⟨le_rfl, ha1, ?_⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le 1)
          rw [Set.Icc_self, CakeValuation.val_singleton, ht_eq]
        · have ht_pos : 0 < target := lt_of_not_ge hle0
          have hrest_val : (E.restrict ⟨a, 1, true⟩).Valid := E.restrict_valid hE ⟨a, 1, true⟩
          have hsum_eq : subVals.sum = (V (f i)).val (E.restrict ⟨a, 1, true⟩).toSet := by
            rw [hrest_val.val_toSet (V (f i)), hsub]
          have hsub_ab : ∀ s' ∈ (E.restrict ⟨a, 1, true⟩).segs, a ≤ s'.a ∧ s'.b ≤ 1 := by
            intro s' hs'
            rcases List.mem_filterMap.mp hs' with ⟨s, _, hopt⟩
            rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
            exact ⟨le_max_right _ _, min_le_right _ _⟩
          refine (findCutPointPos_spec V (f i) a 1 (E.restrict ⟨a, 1, true⟩).segs subVals target
            hrest_val hsub_ab hsub ht_pos (hsum_eq.symm ▸ ht1')).mono_post ?_
          rintro x ⟨_, hax, hx1, hval_inter⟩
          refine ⟨hax, hx1, ?_⟩
          have hico_sub : Set.Ico a x ⊆ (⟨a, 1, true⟩ : ChartSeg).toSet := by
            intro y hy
            simp only [ChartSeg.toSet, ↓reduceIte, Set.mem_Icc]
            exact ⟨hy.1, hy.2.le.trans hx1⟩
          have hset_eq : (⟨(E.restrict ⟨a, 1, true⟩).segs⟩ : Chart).toSet ∩ Set.Ico a x =
              E.toSet ∩ Set.Ico a x := by
            change (E.restrict ⟨a, 1, true⟩).toSet ∩ Set.Ico a x = E.toSet ∩ Set.Ico a x
            rw [E.restrict_toSet, Set.inter_assoc, Set.inter_eq_right.mpr hico_sub]
          rw [hset_eq, restrict_Ico_eq_Icc_val (V (f i)) E hax] at hval_inter
          rw [restrictCakeVal_val (V (f i)) E.measurableSet_toSet, Set.inter_comm]
          exact hval_inter
      refine hcut.bind ?_
      rintro x ⟨hax, hx1, hxval⟩
      exact ih x hax hx1 hxval

/-- Outcome-dependent `PhysicalDivision.SpecN` preservation under `simulateTreeOnChart`
(multiplying path-dependent query counts by at most `3`). -/
theorem simulateTreeOnChart_specN {n k : ℕ} {α : Type}
    (V : Fin n → CakeValuation) (E : Chart) (hE : E.Valid)
    (f : Fin k → Fin n) (evals : Fin k → List ℝ)
    (hevals : ∀ i : Fin k, evals i = E.segs.map (fun s => (V (f i)).val (Set.Icc s.a s.b)))
    {post : α → ℕ → Prop} {t : RWTree k α}
    (hs : PhysicalDivision.SpecN
      (fun i => restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet) post t) :
    PhysicalDivision.SpecN V
      (fun out m => ∃ m₀, post out m₀ ∧ m ≤ 3 * m₀)
      (simulateTreeOnChart E f evals t) := by
  induction hs with
  | pure hp =>
      dsimp [simulateTreeOnChart]
      exact .pure ⟨0, hp, le_rfl⟩
  | @eval _post i a b next ha0 hab hb1 _ ih =>
      dsimp only [simulateTreeOnChart]
      have hev := PhysicalDivision.SpecN.of_spec
        (evalChartInterval_spec V E ⟨a, b, true⟩ (f i) (evals i) hE (hevals i))
      refine hev.bind fun r m₁ ⟨hr, hm₁⟩ => ?_
      have hr' : r =
          (restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet).val (Set.Icc a b) := by
        rw [hr, restrict_Icc_val_eq hE]
      rw [hr']
      refine ih.mono fun out m₂ ⟨m₀, hpost, hm₂⟩ => ⟨m₀ + 1, hpost, by omega⟩
  | @cut _post i a target next ha0 ha1 ht0 ht1 _ ih =>
      dsimp only [simulateTreeOnChart]
      have hev := PhysicalDivision.SpecN.of_spec
        (evalChartIntervalWithSegs_spec V E ⟨a, 1, true⟩ (f i) (evals i) hE (hevals i))
      refine hev.bind fun ⟨_, subVals⟩ m₁ ⟨⟨_, hsub⟩, hm₁⟩ => ?_
      dsimp only at hsub ⊢
      have ht1' : target ≤ (V (f i)).val (E.restrict ⟨a, 1, true⟩).toSet := by
        rwa [← restrict_Icc_val_eq hE]
      have hcut :
          RWTree.Spec V
            (fun x => a ≤ x ∧ x ≤ 1 ∧
              (restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet).val (Set.Icc a x) = target)
            1
            (if target ≤ 0 then .pure a
             else findCutPointPos (f i) 1 (E.restrict ⟨a, 1, true⟩).segs subVals target) := by
        split_ifs with hle0
        · have ht_eq : target = 0 := le_antisymm hle0 ht0
          refine (.pure ⟨le_rfl, ha1, ?_⟩ : RWTree.Spec V _ 0 _).mono_budget (Nat.zero_le 1)
          rw [Set.Icc_self, CakeValuation.val_singleton, ht_eq]
        · have ht_pos : 0 < target := lt_of_not_ge hle0
          have hrest_val : (E.restrict ⟨a, 1, true⟩).Valid := E.restrict_valid hE ⟨a, 1, true⟩
          have hsum_eq : subVals.sum = (V (f i)).val (E.restrict ⟨a, 1, true⟩).toSet := by
            rw [hrest_val.val_toSet (V (f i)), hsub]
          have hsub_ab : ∀ s' ∈ (E.restrict ⟨a, 1, true⟩).segs, a ≤ s'.a ∧ s'.b ≤ 1 := by
            intro s' hs'
            rcases List.mem_filterMap.mp hs' with ⟨s, _, hopt⟩
            rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
            exact ⟨le_max_right _ _, min_le_right _ _⟩
          refine (findCutPointPos_spec V (f i) a 1 (E.restrict ⟨a, 1, true⟩).segs subVals target
            hrest_val hsub_ab hsub ht_pos (hsum_eq.symm ▸ ht1')).mono_post ?_
          rintro x ⟨_, hax, hx1, hval_inter⟩
          refine ⟨hax, hx1, ?_⟩
          have hico_sub : Set.Ico a x ⊆ (⟨a, 1, true⟩ : ChartSeg).toSet := by
            intro y hy
            simp only [ChartSeg.toSet, ↓reduceIte, Set.mem_Icc]
            exact ⟨hy.1, hy.2.le.trans hx1⟩
          have hset_eq : (⟨(E.restrict ⟨a, 1, true⟩).segs⟩ : Chart).toSet ∩ Set.Ico a x =
              E.toSet ∩ Set.Ico a x := by
            change (E.restrict ⟨a, 1, true⟩).toSet ∩ Set.Ico a x = E.toSet ∩ Set.Ico a x
            rw [E.restrict_toSet, Set.inter_assoc, Set.inter_eq_right.mpr hico_sub]
          rw [hset_eq, restrict_Ico_eq_Icc_val (V (f i)) E hax] at hval_inter
          rw [restrictCakeVal_val (V (f i)) E.measurableSet_toSet, Set.inter_comm]
          exact hval_inter
      refine (PhysicalDivision.SpecN.of_spec hcut).bind fun x m₂ ⟨⟨hax, hx1, hxval⟩, hm₂⟩ => ?_
      refine (ih x hax hx1 hxval).mono fun out m₃ ⟨m₀, hpost, hm₃⟩ =>
        ⟨m₀ + 1, hpost, by omega⟩

end ChartBridges

/-! ## Section 2: Unconditional Section B.3 Measured-Gap Division -/

section UnconditionalB3

/-- `f` is constant across `s.toSet` (`PriceGrid.Seg`). -/
def StepConstOn (f : ℝ → ℝ) (s : PriceGrid.Seg) : Prop :=
  ∀ x ∈ s.toSet, f x = f s.a

lemma stepConstOn_const (c : ℝ) (s : PriceGrid.Seg) : StepConstOn (fun _ => c) s :=
  fun _ _ => rfl

lemma stepConstOn_sub {f : ℝ → ℝ} {s t : PriceGrid.Seg}
    (ht : t.Valid) (hs : StepConstOn f s) (hsub : t.toSet ⊆ s.toSet) :
    StepConstOn f t := by
  intro x hx
  have hta : t.a ∈ t.toSet := by
    unfold PriceGrid.Seg.toSet at hx ⊢
    split_ifs at hx ⊢
    · exact ⟨le_rfl, ht.2.1⟩
    · exact ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩
  rw [hs x (hsub hx), hs t.a (hsub hta)]

lemma setIntegral_seg_of_stepConstOn (v : CakeValuation) {f : ℝ → ℝ} {s : PriceGrid.Seg}
    (hf : StepConstOn f s) :
    (∫ x in s.toSet, f x ∂v.measure) = f s.a * v.val s.toSet ∧
      IntegrableOn f s.toSet v.measure := by
  have hmeas : MeasurableSet s.toSet := s.measurableSet_toSet
  have heq : Set.EqOn (fun _ : ℝ => f s.a) f s.toSet := fun x hx => (hf x hx).symm
  have hint : IntegrableOn f s.toSet v.measure :=
    (integrableOn_const (hs := measure_ne_top v.measure s.toSet)).congr_fun heq hmeas
  refine ⟨?_, hint⟩
  rw [setIntegral_congr_fun hmeas heq.symm, setIntegral_const]
  simp [CakeValuation.val, smul_eq_mul, mul_comm]

lemma setIntegral_rchart_of_stepConstOn {n : ℕ} {Buyer : Type}
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {C : PriceGrid.RChart Buyer} (hC : PriceGrid.RChart.OK V rd C)
    {f : ℝ → ℝ} (hf : ∀ r ∈ C, StepConstOn f r.seg) (i : Buyer) :
    (∫ x in PriceGrid.RChart.toSet C, f x ∂(V (rd i)).measure) =
      (C.map (fun r => f r.seg.a * r.rv i)).sum ∧
    IntegrableOn f (PriceGrid.RChart.toSet C) (V (rd i)).measure := by
  induction C with
  | nil => simp [IntegrableOn]
  | cons s C' ih =>
      obtain ⟨hI_s, hint_s⟩ :=
        setIntegral_seg_of_stepConstOn (V (rd i)) (hf s List.mem_cons_self)
      obtain ⟨hI_C', hint_C'⟩ :=
        ih hC.tail (fun r hr => hf r (List.mem_cons_of_mem _ hr))
      rw [PriceGrid.RChart.toSet_cons]
      refine ⟨?_, hint_s.union hint_C'⟩
      rw [setIntegral_union hC.disjoint_head (PriceGrid.RChart.measurableSet_toSet C')
        hint_s hint_C', hI_s, hI_C', ← hC.recd s List.mem_cons_self i]
      simp

/-- Canonicalize any function `f` that is step-constant on a pairwise-disjoint list of segments `L`
into a globally measurable `MeasuredGap.IsStepFn` function agreeing with `f` on `⋃ s ∈ L, s.toSet`
and vanishing outside. -/
noncomputable def canonStepFn (L : List PriceGrid.Seg) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (L.map (fun s => s.toSet.indicator (fun _ => f s.a) x)).sum

lemma measurable_canonStepFn (L : List PriceGrid.Seg) (f : ℝ → ℝ) :
    Measurable (canonStepFn L f) := by
  induction L with
  | nil =>
      have : canonStepFn [] f = fun _ => 0 := rfl
      rw [this]
      exact measurable_const
  | cons s L' ih =>
      have : canonStepFn (s :: L') f =
          fun x => s.toSet.indicator (fun _ => f s.a) x + canonStepFn L' f x := by
        ext x; simp [canonStepFn]
      rw [this]
      exact (measurable_const.indicator s.measurableSet_toSet).add ih

lemma isStepFn_canonStepFn (L : List PriceGrid.Seg) (f : ℝ → ℝ) :
    MeasuredGap.IsStepFn (canonStepFn L f) := by
  refine ⟨L.flatMap (fun s => [s.a, s.b]), fun x y hxy hbp => ?_⟩
  unfold canonStepFn
  congr 1
  refine List.map_congr_left fun s hs => ?_
  have ha : s.a < x ∨ y < s.a := hbp s.a (List.mem_flatMap.mpr ⟨s, hs, by simp⟩)
  have hb : s.b < x ∨ y < s.b := hbp s.b (List.mem_flatMap.mpr ⟨s, hs, by simp⟩)
  have hx_iff : x ∈ s.toSet ↔ y ∈ s.toSet := by
    constructor
    · intro hx
      have h1 := s.toSet_subset_Icc hx
      have hyb : y < s.b := hb.resolve_left (not_lt.mpr h1.2)
      exact s.Ico_subset_toSet ⟨h1.1.trans hxy, hyb⟩
    · intro hy
      have h1 := s.toSet_subset_Icc hy
      have hax : s.a < x := ha.resolve_right (not_lt.mpr h1.1)
      unfold PriceGrid.Seg.toSet at hy ⊢
      split_ifs at hy ⊢
      · exact ⟨hax.le, hxy.trans hy.2⟩
      · exact ⟨hax.le, lt_of_le_of_lt hxy hy.2⟩
  by_cases hx : x ∈ s.toSet
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_iff.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hy => hx (hx_iff.mpr hy))]

lemma canonStepFn_eq_on {L : List PriceGrid.Seg}
    (hd : L.Pairwise (fun s t => Disjoint s.toSet t.toSet))
    {f : ℝ → ℝ} (hf : ∀ s ∈ L, StepConstOn f s) :
    (∀ s ∈ L, ∀ x ∈ s.toSet, canonStepFn L f x = f x) ∧
      (∀ x, x ∉ (⋃ s ∈ L, s.toSet) → canonStepFn L f x = 0) := by
  induction L with
  | nil => simp [canonStepFn]
  | cons s L' ih =>
      rcases List.pairwise_cons.mp hd with ⟨hd_head, hd_tail⟩
      obtain ⟨ih_in, ih_out⟩ := ih hd_tail (fun t ht => hf t (List.mem_cons_of_mem _ ht))
      refine ⟨?_, ?_⟩
      · intro t ht x hx
        rcases List.mem_cons.mp ht with rfl | ht'
        · have hout : x ∉ (⋃ r ∈ L', r.toSet) := by
            simp only [mem_iUnion, not_exists]
            intro r hr hxr
            exact Set.disjoint_left.mp (hd_head r hr) hx hxr
          change t.toSet.indicator (fun _ => f t.a) x + canonStepFn L' f x = f x
          rw [Set.indicator_of_mem hx, ih_out x hout, add_zero, hf t List.mem_cons_self x hx]
        · have hxs : x ∉ s.toSet :=
            fun hxs => Set.disjoint_left.mp (hd_head t ht') hxs hx
          change s.toSet.indicator (fun _ => f s.a) x + canonStepFn L' f x = f x
          rw [Set.indicator_of_notMem hxs, zero_add]
          exact ih_in t ht' x hx
      · intro x hx
        simp only [List.mem_cons, iUnion_or, iUnion_union_distrib, iUnion_iUnion_eq_left,
          mem_union, not_or] at hx
        change s.toSet.indicator (fun _ => f s.a) x + canonStepFn L' f x = 0
        rw [Set.indicator_of_notMem hx.1, zero_add, ih_out x hx.2]

lemma canonStepFn_stepConstOn {L : List PriceGrid.Seg}
    (hv : ∀ s ∈ L, s.Valid)
    (hd : L.Pairwise (fun s t => Disjoint s.toSet t.toSet))
    {f : ℝ → ℝ} (hf : ∀ s ∈ L, StepConstOn f s) :
    ∀ s ∈ L, StepConstOn (canonStepFn L f) s := by
  have heq := (canonStepFn_eq_on hd hf).1
  intro s hs x hx
  have hsa : s.a ∈ s.toSet := by
    unfold PriceGrid.Seg.toSet at hx ⊢
    split_ifs at hx ⊢
    · exact ⟨le_rfl, (hv s hs).2.1⟩
    · exact ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩
  rw [heq s hs x hx, heq s hs s.a hsa, hf s hs x hx]

/-- Convert a `PriceGrid.RChart (Fin k)` to a `MeasuredGap.Chart`. -/
def rchartToMGChart {k : ℕ} (C : PriceGrid.RChart (Fin k)) : MeasuredGap.Chart :=
  C.map (fun r => pgSegToMGSeg r.seg)

@[simp]
lemma rchartToMGChart_nil {k : ℕ} : rchartToMGChart ([] : PriceGrid.RChart (Fin k)) = [] := rfl

lemma rchartToMGChart_append {k : ℕ} (C D : PriceGrid.RChart (Fin k)) :
    rchartToMGChart (C ++ D) = rchartToMGChart C ++ rchartToMGChart D :=
  List.map_append

lemma rchartToMGChart_flatMap {k : ℕ} {α : Type} (xs : List α)
    (f : α → PriceGrid.RChart (Fin k)) :
    rchartToMGChart (xs.flatMap f) = (xs.map (fun a => rchartToMGChart (f a))).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.flatMap_cons, rchartToMGChart_append, List.map_cons, List.flatten_cons, ih]

lemma rchartToMGChart_chartSet {k : ℕ} (C : PriceGrid.RChart (Fin k)) :
    MeasuredGap.chartSet (rchartToMGChart C) = PriceGrid.RChart.toSet C := by
  induction C with
  | nil => simp [rchartToMGChart]
  | cons s C' ih =>
      simp only [rchartToMGChart, List.map_cons, MeasuredGap.chartSet_cons,
        PriceGrid.RChart.toSet_cons, pgSegToMGSeg_toSet]
      rw [← ih]
      rfl

lemma rchartToMGChart_valid {k : ℕ} {V : Fin k → CakeValuation}
    {C : PriceGrid.RChart (Fin k)} (hC : PriceGrid.RChart.OK V id C) :
    MeasuredGap.ChartValid (rchartToMGChart C) := by
  unfold rchartToMGChart
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    exact hC.valid r hr
  · rw [List.pairwise_map]
    exact hC.disj

lemma rchartToMGChart_segVals {k : ℕ} {V : Fin k → CakeValuation}
    {C : PriceGrid.RChart (Fin k)} (hC : PriceGrid.RChart.OK V id C) (i : Fin k) :
    C.map (fun r => r.rv i) = MeasuredGap.segVals (V i) (rchartToMGChart C) := by
  unfold MeasuredGap.segVals rchartToMGChart
  rw [List.map_map]
  refine List.map_congr_left fun r hr => ?_
  dsimp [Function.comp, pgSegToMGSeg, id]
  rw [hC.recd r hr i]
  simpa [id] using PriceGrid.Seg.val_toSet (V i) r.seg

/-- Extract the recorded `PriceGrid.RChart (Fin k)` assigned to color `c` by a moment-rounding
result `res` (in `0` queries, reusing `res.atomVal`). -/
def rchartOfColor {k M₀ : ℕ} {Color : Type} [DecidableEq Color]
    (res : MomentRoundingResult k M₀ Color) (c : Color) : PriceGrid.RChart (Fin k) :=
  ((List.finRange res.atoms.length).filter
    (fun idx => decide ((res.atoms.get idx).color = c))).map
    (fun idx => ⟨cellToPGSeg (res.atoms.get idx).cell, fun i => res.atomVal idx i⟩)

lemma rchartOfColor_toSet {k M₀ : ℕ} {Color : Type} [DecidableEq Color]
    (res : MomentRoundingResult k M₀ Color) (c : Color) :
    PriceGrid.RChart.toSet (rchartOfColor res c) = res.piece c := by
  ext x
  simp only [rchartOfColor, PriceGrid.RChart.toSet, MomentRoundingResult.piece,
    mem_iUnion, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, exists_prop]
  constructor
  · rintro ⟨_, ⟨idx, hcol, rfl⟩, hx⟩
    exact ⟨res.atoms.get idx, ⟨List.get_mem _ idx, hcol⟩, hx⟩
  · rintro ⟨a, ⟨ha, hcol⟩, hx⟩
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨_, ⟨idx, hcol, rfl⟩, hx⟩

lemma rchartOfColor_ok {k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    {inp : RecordedMomentProblem k k M₀ D Color} (hbuyers : inp.buyers = id)
    {V : Fin k → CakeValuation} {e : ℝ} {res : MomentRoundingResult k M₀ Color}
    (hvalid : inp.ValidResult V e res) (c : Color) :
    PriceGrid.RChart.OK V id (rchartOfColor res c) := by
  have hatoms_val := hvalid.2.2.2.1
  have hatoms_disj := hvalid.2.2.2.2.1
  have hatoms_rec := hvalid.2.2.2.2.2.1
  unfold rchartOfColor
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨idx, _, rfl⟩
    exact (hatoms_val idx).1
  · rw [List.pairwise_map]
    have hnd : ((List.finRange res.atoms.length).filter
        (fun idx => decide ((res.atoms.get idx).color = c))).Nodup :=
      (List.nodup_finRange _).filter _
    exact hnd.pairwise_of_forall_ne fun i₁ _ i₂ _ hne => hatoms_disj hne
  · intro s hs i
    rcases List.mem_map.mp hs with ⟨idx, _, rfl⟩
    have h := hatoms_rec idx i
    rw [hbuyers] at h
    exact h

lemma rchartOfColor_stepConstOn {k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    {recBank : PriceGrid.RChart (Fin k)}
    {inp : RecordedMomentProblem k k M₀ D Color}
    (hM₀ : M₀ = recBank.length)
    (hcells : ∀ A : Fin M₀, inp.cells A = pgSegToCell (recBank.get (A.cast hM₀)).seg)
    {V : Fin k → CakeValuation} {e : ℝ} {res : MomentRoundingResult k M₀ Color}
    (hvalid : inp.ValidResult V e res)
    {f : ℝ → ℝ} (hf : ∀ r ∈ recBank, StepConstOn f r.seg) (c : Color) :
    ∀ s ∈ rchartOfColor res c, StepConstOn f s.seg := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨idx, _, rfl⟩
  obtain ⟨hcv, hsub⟩ := hvalid.2.2.2.1 idx
  let orig := (res.atoms.get idx).origIdx
  have horig_mem : recBank.get (orig.cast hM₀) ∈ recBank := List.get_mem _ _
  have hsub' : (cellToPGSeg (res.atoms.get idx).cell).toSet ⊆
      (recBank.get (orig.cast hM₀)).seg.toSet := by
    have := hsub
    rw [hcells orig] at this
    exact this
  exact stepConstOn_sub hcv (hf _ horig_mem) hsub'

/-! ### 2.1 Concrete Reserve & Refund Rounding (`concreteB3Res`) -/

/-- Color space for Section B.3 reserve/refund rounding: active refund titles plus `T, R, L`. -/
abbrev B3ResColor {k : ℕ} (req : MeasuredGap.ResReq k) :=
  { l : Fin k // l ∈ req.refundTitles } ⊕ Fin 3

/-- Moment index space for Section B.3 reserve/refund rounding: per buyer, every active refund
mass plus mass and `Q`-integral on `T` and `R`. -/
abbrev B3ResMomIdx (k : ℕ) (req : MeasuredGap.ResReq k) :=
  Fin k × ({ l : Fin k // l ∈ req.refundTitles } ⊕ Fin 4)

/-- Uniform query budget for Section B.3 reserve/refund rounding with `H` refund labels. -/
noncomputable def b3CostRes (k : ℕ) (e rstar : ℝ) (H : ℕ) : ℕ :=
  let D := k * (H + 4)
  let e_mom := min (1 / 2) (e * MeasuredGap.lamR rstar / ((H : ℝ) + 1))
  generalMomentConstant * k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊)

private noncomputable def b3ResRate₀ {k : ℕ} (req : MeasuredGap.ResReq k) (c_seg : ChartCell) :
    B3ResColor req → ℝ :=
  if segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩ &&
      decide (∀ l : { l : Fin k // l ∈ req.refundTitles }, 0 ≤ req.refund l.1 c_seg.a) &&
      decide (0 ≤ req.scale * req.αr) && decide (0 ≤ req.scale * req.ρr) &&
      decide ((∑ l : { l : Fin k // l ∈ req.refundTitles }, req.refund l.1 c_seg.a) +
        req.scale * (req.αr + req.ρr) ≤ 1) then
    fun col => match col with
      | .inl l => req.refund l.1 c_seg.a
      | .inr 0 => req.scale * req.αr
      | .inr 1 => req.scale * req.ρr
      | .inr 2 => 1 - ((∑ l : { l : Fin k // l ∈ req.refundTitles }, req.refund l.1 c_seg.a) +
          req.scale * (req.αr + req.ρr))
  else
    fun col => match col with
      | .inr 2 => 1
      | _ => 0

private lemma b3ResRate₀_nonneg {k : ℕ} (req : MeasuredGap.ResReq k) (c_seg : ChartCell)
    (col : B3ResColor req) : 0 ≤ b3ResRate₀ req c_seg col := by
  unfold b3ResRate₀
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, href⟩, hα⟩, hρ⟩, hsum⟩
    rcases col with l | j
    · exact href l
    · fin_cases j
      · exact hα
      · exact hρ
      · change 0 ≤ 1 - ((∑ l : { l : Fin k // l ∈ req.refundTitles }, req.refund l.1 c_seg.a) +
            req.scale * (req.αr + req.ρr))
        linarith
  · rcases col with _ | j
    · exact le_rfl
    · fin_cases j <;> simp

private lemma b3ResRate₀_sum {k : ℕ} (req : MeasuredGap.ResReq k) (c_seg : ChartCell) :
    ∑ col : B3ResColor req, b3ResRate₀ req c_seg col = 1 := by
  unfold b3ResRate₀
  split_ifs with h
  · rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    dsimp
    ring
  · rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp

private def B3ResGuard {k : ℕ} (req : MeasuredGap.ResReq k)
    (recBank : PriceGrid.RChart (Fin k)) : Prop :=
  let M₀ := recBank.length
  let e_mom := min (1 / 2) (req.acc * req.scale / ((req.refundTitles.card : ℝ) + 1))
  1 ≤ k ∧ 0 < e_mom ∧ e_mom < 1 ∧
  (∀ A : Fin M₀, (pgSegToCell (recBank.get A).seg).Valid) ∧
  Pairwise (fun A B : Fin M₀ =>
    Disjoint (pgSegToCell (recBank.get A).seg).toSet
      (pgSegToCell (recBank.get B).seg).toSet) ∧
  (∀ A : Fin M₀, req.Q (recBank.get A).seg.a ∈ Set.Icc (0 : ℝ) 1)

private noncomputable def mkB3ResMomInp {k : ℕ} (req : MeasuredGap.ResReq k)
    (recBank : PriceGrid.RChart (Fin k)) (hguard : B3ResGuard req recBank) :
    RecordedMomentProblem k k recBank.length (Fintype.card (B3ResMomIdx k req))
      (B3ResColor req) :=
  let ev : B3ResMomIdx k req ≃ Fin (Fintype.card (B3ResMomIdx k req)) :=
    Fintype.equivFin (B3ResMomIdx k req)
  let vBank : Fin k → ℝ := fun i => PriceGrid.RChart.rval recBank i
  { buyers := id
    rowScale := fun i => if 0 < vBank i then 1 / vBank i else 0
    hscale_nn := fun i => by
      split_ifs with h
      · exact div_nonneg zero_le_one h.le
      · exact le_rfl
    cells := fun A => pgSegToCell (recBank.get A).seg
    hcells_valid := hguard.2.2.2.1
    hcells_disj := hguard.2.2.2.2.1
    rate₀ := fun A => b3ResRate₀ req (pgSegToCell (recBank.get A).seg)
    hrate_nn := fun A col => b3ResRate₀_nonneg req _ col
    hrate_sum := fun A => b3ResRate₀_sum req _
    hD_pos := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
      have hk1 := hguard.1
      nlinarith
    momentColor := fun r => match (ev.symm r).2 with
      | .inl l => .inl l
      | .inr 0 => .inr 0
      | .inr 1 => .inr 0
      | .inr 2 => .inr 1
      | .inr 3 => .inr 1
    momentReader := fun r => (ev.symm r).1
    weightVal := fun r A => match (ev.symm r).2 with
      | .inl _ => 1
      | .inr 0 => 1
      | .inr 1 => req.Q (recBank.get A).seg.a
      | .inr 2 => 1
      | .inr 3 => req.Q (recBank.get A).seg.a
    hweight_mem := fun r A => by
      rcases (ev.symm r).2 with _ | j
      · exact ⟨zero_le_one, le_rfl⟩
      · fin_cases j
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hguard.2.2.2.2.2 A
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hguard.2.2.2.2.2 A
    initVal := fun i A => (recBank.get A).rv i }

/-- Concrete `RWTree` procedure for Section B.3 reserve/refund rounding via
`MomentRounding.roundMomentsGeneral`, returning `(res, recT, recR, recL)`. -/
noncomputable def concreteB3Res {k : ℕ} (req : MeasuredGap.ResReq k)
    (recBank : PriceGrid.RChart (Fin k)) :
    RWTree k (MeasuredGap.ResOut k × PriceGrid.RChart (Fin k) ×
      PriceGrid.RChart (Fin k) × PriceGrid.RChart (Fin k)) :=
  let e_mom := min (1 / 2) (req.acc * req.scale / ((req.refundTitles.card : ℝ) + 1))
  if hguard : B3ResGuard req recBank then
    (roundMomentsGeneral (mkB3ResMomInp req recBank hguard) e_mom).map fun res =>
      let recF : Fin k → PriceGrid.RChart (Fin k) := fun l =>
        if hl : l ∈ req.refundTitles then rchartOfColor res (.inl ⟨l, hl⟩) else []
      let recT := rchartOfColor res (.inr 0)
      let recR := rchartOfColor res (.inr 1)
      let recL := rchartOfColor res (.inr 2)
      let out : MeasuredGap.ResOut k :=
        { F := fun l => rchartToMGChart (recF l)
          T := rchartToMGChart recT
          R := rchartToMGChart recR
          L := rchartToMGChart recL
          valF := fun i l => PriceGrid.RChart.rval (recF l) i
          valT := fun i => PriceGrid.RChart.rval recT i
          valR := fun i => PriceGrid.RChart.rval recR i
          qT := fun i => (recT.map (fun r => req.Q r.seg.a * r.rv i)).sum
          qR := fun i => (recR.map (fun r => req.Q r.seg.a * r.rv i)).sum
          valRsegs := fun i => recR.map (fun r => r.rv i) }
      (out, recT, recR, recL)
  else
    .pure
      ({ F := fun _ => [], T := [], R := [], L := []
         valF := fun _ _ => 0, valT := fun _ => 0, valR := fun _ => 0
         qT := fun _ => 0, qR := fun _ => 0, valRsegs := fun _ => [] },
       [], [], [])

/-- Distinct endpoint set of a `PriceGrid.RChart`. -/
noncomputable def rchartEnds {k : ℕ} (C : PriceGrid.RChart (Fin k)) : Finset ℝ :=
  (C.map (fun r => r.seg.a)).toFinset ∪ (C.map (fun r => r.seg.b)).toFinset

/-- Distinct endpoint set of a `MeasuredGap.Chart`. -/
noncomputable def mgChartEnds (C : MeasuredGap.Chart) : Finset ℝ :=
  (C.map (fun s => s.a)).toFinset ∪ (C.map (fun s => s.b)).toFinset

@[simp]
lemma mgChartEnds_rchartToMGChart {k : ℕ} (C : PriceGrid.RChart (Fin k)) :
    mgChartEnds (rchartToMGChart C) = rchartEnds C := by
  ext x
  simp [mgChartEnds, rchartEnds, rchartToMGChart, pgSegToMGSeg]

lemma concreteB3Res_spec {k : ℕ} (hk : 1 ≤ k) {V : Fin k → CakeValuation}
    {req : MeasuredGap.ResReq k} (hpre : MeasuredGap.ResPre V req)
    {recBank : PriceGrid.RChart (Fin k)} (hrec : PriceGrid.RChart.OK V id recBank)
    (hbank_eq : rchartToMGChart recBank = req.bank)
    (hQ_step : ∀ r ∈ recBank, StepConstOn req.Q r.seg)
    (href_step : ∀ l ∈ req.refundTitles, ∀ r ∈ recBank, StepConstOn (req.refund l) r.seg)
    {rstar : ℝ} (hrstar : 0 < rstar) (hscale_ge : MeasuredGap.lamR rstar ≤ req.scale) :
    RWTree.Spec V
      (fun (out, recT, recR, recL) =>
        MeasuredGap.ResPost V out.R.length req out ∧
        PriceGrid.RChart.OK V id recT ∧ rchartToMGChart recT = out.T ∧
        PriceGrid.RChart.OK V id recR ∧ rchartToMGChart recR = out.R ∧
        PriceGrid.RChart.OK V id recL ∧ rchartToMGChart recL = out.L ∧
        (∀ r ∈ recT, StepConstOn req.Q r.seg) ∧
        (∀ r ∈ recR, StepConstOn req.Q r.seg) ∧
        (∀ r ∈ recL, StepConstOn req.Q r.seg) ∧
        ∃ nb : Finset ℝ,
          rchartEnds recR ⊆ rchartEnds recBank ∪ nb ∧
          k * nb.card ≤ b3CostRes k req.acc rstar req.refundTitles.card)
      (b3CostRes k req.acc rstar req.refundTitles.card)
      (concreteB3Res req recBank) := by
  rcases hpre with ⟨_hvalidB, hQstat, _hQstep, hacc_pos, _hacc_lt1, hscale_pos,
    hα_nn, hρ_nn, href_ok, href_zero, hsum_le1, _hv_nn⟩
  let M₀ := recBank.length
  let D := Fintype.card (B3ResMomIdx k req)
  let e_mom := min (1 / 2) (req.acc * req.scale / ((req.refundTitles.card : ℝ) + 1))
  have he_pos : 0 < e_mom :=
    lt_min (by norm_num) (div_pos (mul_pos hacc_pos hscale_pos) (by positivity))
  have he_lt : e_mom < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcells_val : ∀ A : Fin M₀, (pgSegToCell (recBank.get A).seg).Valid :=
    fun A => hrec.valid _ (List.get_mem _ A)
  have hcells_disj : Pairwise (fun A B : Fin M₀ =>
      Disjoint (pgSegToCell (recBank.get A).seg).toSet
        (pgSegToCell (recBank.get B).seg).toSet) := by
    intro A B hne
    by_cases hlt : A < B
    · exact (List.pairwise_iff_get.mp hrec.disj) A B hlt
    · exact ((List.pairwise_iff_get.mp hrec.disj) B A
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hQ_mem : ∀ A : Fin M₀, req.Q (recBank.get A).seg.a ∈ Set.Icc (0 : ℝ) 1 :=
    fun A => ⟨hQstat.nonneg _, hQstat.le_one _⟩
  have hguard : B3ResGuard req recBank :=
    ⟨hk, he_pos, he_lt, hcells_val, hcells_disj, hQ_mem⟩
  unfold concreteB3Res
  rw [dite_eq_left hguard]
  set momInp := mkB3ResMomInp req recBank hguard
  set ev : B3ResMomIdx k req ≃ Fin D := Fintype.equivFin (B3ResMomIdx k req)
  have hD_eq : D = k * (req.refundTitles.card + 4) := by
    dsimp [D]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe]
  have hchartSet_eq : momInp.chartSet = MeasuredGap.chartSet req.bank := by
    rw [← hbank_eq, rchartToMGChart_chartSet]
    ext x
    simp only [RecordedMomentProblem.chartSet, PriceGrid.RChart.toSet, mem_iUnion, momInp,
      mkB3ResMomInp]
    constructor
    · rintro ⟨A, hx⟩
      exact ⟨recBank.get A, List.get_mem _ A, hx⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨A, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨A, hx⟩
  have hcompat : momInp.Compatible V := by
    refine ⟨fun i A => hrec.recd _ (List.get_mem _ A) i, fun i => ?_⟩
    change (if 0 < PriceGrid.RChart.rval recBank i then
        1 / PriceGrid.RChart.rval recBank i else 0) *
      (V i).val momInp.chartSet ≤ 1
    rw [hchartSet_eq, ← hbank_eq, rchartToMGChart_chartSet]
    have hval_i : (V i).val (PriceGrid.RChart.toSet recBank) =
        PriceGrid.RChart.rval recBank i := hrec.val_eq i
    rw [hval_i]
    split_ifs with hv
    · rw [one_div_mul_cancel hv.ne']
    · rw [zero_mul]; exact zero_le_one
  have hgen := preserving_finitely_many_moments_general momInp V hcompat he_pos he_lt
  have hlam_pos : 0 < MeasuredGap.lamR rstar := by
    unfold MeasuredGap.lamR; positivity
  have hbud :
      generalMomentConstant * k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊) + 0 ≤
        b3CostRes k req.acc rstar req.refundTitles.card := by
    rw [Nat.add_zero]
    unfold b3CostRes
    dsimp only
    rw [← hD_eq]
    set e_mom0 := min (1 / 2) (req.acc * MeasuredGap.lamR rstar / ((req.refundTitles.card : ℝ) + 1))
    have he0_pos : 0 < e_mom0 :=
      lt_min (by norm_num) (div_pos (mul_pos hacc_pos hlam_pos) (by positivity))
    have he_le : e_mom0 ≤ e_mom :=
      min_le_min_left (1 / 2)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale_ge hacc_pos.le)
          (by positivity))
    have hD_pos : 1 ≤ D := momInp.hD_pos
    have hnum_pos : 0 < 2 * (k : ℝ) * (D : ℝ) := by positivity
    have hdiv_le : 2 * (k : ℝ) * (D : ℝ) / e_mom ≤ 2 * (k : ℝ) * (D : ℝ) / e_mom0 :=
      div_le_div_of_nonneg_left hnum_pos.le he0_pos he_le
    have hlog_le : Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom) ≤
        Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom0) :=
      Real.log_le_log (div_pos hnum_pos he_pos) hdiv_le
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1)
  dsimp only [RWTree.map]
  refine (hgen.bind (q₂ := 0) fun res ⟨hvalid, hnb⟩ => .pure ?_).mono_budget hbud
  -- Unpack extracted recorded subcharts
  set recF : Fin k → PriceGrid.RChart (Fin k) := fun l =>
    if hl : l ∈ req.refundTitles then rchartOfColor res (.inl ⟨l, hl⟩) else []
  set recT := rchartOfColor res (.inr 0)
  set recR := rchartOfColor res (.inr 1)
  set recL := rchartOfColor res (.inr 2)
  have hokT : PriceGrid.RChart.OK V id recT := rchartOfColor_ok rfl hvalid (.inr 0)
  have hokR : PriceGrid.RChart.OK V id recR := rchartOfColor_ok rfl hvalid (.inr 1)
  have hokL : PriceGrid.RChart.OK V id recL := rchartOfColor_ok rfl hvalid (.inr 2)
  have hokF : ∀ l, PriceGrid.RChart.OK V id (recF l) := fun l => by
    dsimp [recF]
    split_ifs with hl
    · exact rchartOfColor_ok rfl hvalid (.inl ⟨l, hl⟩)
    · exact PriceGrid.RChart.ok_nil
  have hstepT : ∀ r ∈ recT, StepConstOn req.Q r.seg :=
    rchartOfColor_stepConstOn rfl (fun _ => rfl) hvalid hQ_step (.inr 0)
  have hstepR : ∀ r ∈ recR, StepConstOn req.Q r.seg :=
    rchartOfColor_stepConstOn rfl (fun _ => rfl) hvalid hQ_step (.inr 1)
  have hstepL : ∀ r ∈ recL, StepConstOn req.Q r.seg :=
    rchartOfColor_stepConstOn rfl (fun _ => rfl) hvalid hQ_step (.inr 2)
  have hnb_sub : rchartEnds recR ⊆ rchartEnds recBank ∪ res.newBoundaries := by
    intro x hx
    have horig_sub : momInp.origEndpoints ⊆ rchartEnds recBank := by
      intro z hz
      simp only [RecordedMomentProblem.origEndpoints, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton] at hz
      obtain ⟨A, hzA⟩ := hz
      have hmem : recBank.get A ∈ recBank := List.get_mem recBank A
      rcases hzA with rfl | rfl
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩))
    simp only [rchartEnds, Finset.mem_union, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · dsimp only [recR, rchartOfColor] at hr
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hr
      have ha := (hvalid.2.2.2.2.2.2.2.1 _ (List.get_mem res.atoms idx)).1
      exact Finset.mem_union.mpr (ha.imp (fun h => horig_sub h) id)
    · dsimp only [recR, rchartOfColor] at hr
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hr
      have hb := (hvalid.2.2.2.2.2.2.2.1 _ (List.get_mem res.atoms idx)).2
      exact Finset.mem_union.mpr (hb.imp (fun h => horig_sub h) id)
  have hnb_cost : k * res.newBoundaries.card ≤ b3CostRes k req.acc rstar req.refundTitles.card := by
    have h1 : k * res.newBoundaries.card ≤
        generalMomentConstant * k * D *
          (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊) + 0 := by
      have hgm : 4 ≤ generalMomentConstant := by unfold generalMomentConstant; norm_num
      calc k * res.newBoundaries.card
          ≤ k * (4 * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊)) :=
            Nat.mul_le_mul_left k hnb
        _ = 4 * (k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊)) := by ring
        _ ≤ generalMomentConstant * (k * D *
              (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊)) :=
            Nat.mul_le_mul_right _ hgm
        _ = generalMomentConstant * k * D *
              (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_mom)⌉₊) + 0 := by ring
    exact h1.trans hbud
  set out : MeasuredGap.ResOut k :=
    { F := fun l => rchartToMGChart (recF l)
      T := rchartToMGChart recT
      R := rchartToMGChart recR
      L := rchartToMGChart recL
      valF := fun i l => PriceGrid.RChart.rval (recF l) i
      valT := fun i => PriceGrid.RChart.rval recT i
      valR := fun i => PriceGrid.RChart.rval recR i
      qT := fun i => (recT.map (fun r => req.Q r.seg.a * r.rv i)).sum
      qR := fun i => (recR.map (fun r => req.Q r.seg.a * r.rv i)).sum
      valRsegs := fun i => recR.map (fun r => r.rv i) }
  refine ⟨?_, hokT, rfl, hokR, rfl, hokL, rfl, hstepT, hstepR, hstepL,
    ⟨res.newBoundaries, hnb_sub, hnb_cost⟩⟩
  -- Prove `MeasuredGap.ResPost`
  have hpiece_sub : ∀ col : B3ResColor req, res.piece col ⊆ momInp.chartSet := fun col => by
    rw [← hvalid.2.2.1]
    exact subset_iUnion _ col
  -- Helper mapping `Fin k ⊕ Fin 3` to `Option (B3ResColor req)`
  let toCol : Fin k ⊕ Fin 3 → Option (B3ResColor req)
    | .inl l => if hl : l ∈ req.refundTitles then some (.inl ⟨l, hl⟩) else none
    | .inr j => some (.inr j)
  have hfam_set : ∀ j : Fin k ⊕ Fin 3,
      MeasuredGap.chartSet (MeasuredGap.resFam out j) =
      match toCol j with
      | some col => res.piece col
      | none => ∅ := by
    intro j
    rcases j with l | m
    · dsimp [MeasuredGap.resFam, toCol, out, recF]
      split_ifs with hl
      · rw [rchartToMGChart_chartSet, rchartOfColor_toSet]
      · simp
    · fin_cases m <;>
        simp [MeasuredGap.resFam, toCol, out, recT, recR, recL,
          rchartToMGChart_chartSet, rchartOfColor_toSet]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_add_left _ _, ?_⟩
  · -- `ChartValid` of each family member
    intro j
    rcases j with l | m
    · exact rchartToMGChart_valid (hokF l)
    · fin_cases m
      · exact rchartToMGChart_valid hokT
      · exact rchartToMGChart_valid hokR
      · exact rchartToMGChart_valid hokL
  · -- Pairwise disjointness
    intro j₁ j₂ hne
    rw [hfam_set j₁, hfam_set j₂]
    rcases h1 : toCol j₁ with _ | c₁ <;> rcases h2 : toCol j₂ with _ | c₂
    · simp
    · simp
    · simp
    · refine hvalid.2.1 ?_
      intro heq
      subst heq
      apply hne
      rcases j₁ with l₁ | m₁ <;> rcases j₂ with l₂ | m₂ <;>
        dsimp [toCol] at h1 h2
      · split_ifs at h1 with hl₁; split_ifs at h2 with hl₂
        injection h1.trans h2.symm with hsub
        injection hsub with hll
        exact congrArg Sum.inl (congrArg Subtype.val hll)
      · split_ifs at h1; injection h1.trans h2.symm with hsum; nomatch hsum
      · split_ifs at h2; injection h1.trans h2.symm with hsum; nomatch hsum
      · injection h1.trans h2.symm with hsum
        injection hsum with hmm
        exact congrArg Sum.inr hmm
  · -- Covering `chartSet req.bank`
    rw [← hchartSet_eq, ← hvalid.2.2.1]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hx⟩
      rw [hfam_set j] at hx
      rcases h : toCol j with _ | col
      · rw [h] at hx; exact hx.elim
      · rw [h] at hx; exact ⟨col, hx⟩
    · rintro ⟨col, hx⟩
      rcases col with ⟨l, hl⟩ | m
      · refine ⟨.inl l, ?_⟩
        rw [hfam_set (.inl l)]
        dsimp [toCol]
        rw [dite_eq_left hl]
        exact hx
      · refine ⟨.inr m, ?_⟩
        rw [hfam_set (.inr m)]
        exact hx
  · -- `l ∉ req.refundTitles → out.F l = []`
    intro l hl
    dsimp [out, recF]
    rw [dite_eq_right hl]
    rfl
  · -- `valF`
    intro i l
    dsimp [out]
    rw [rchartToMGChart_chartSet]
    exact ((hokF l).val_eq i).symm
  · -- `valT`
    intro i
    dsimp [out]
    rw [rchartToMGChart_chartSet]
    exact (hokT.val_eq i).symm
  · -- `valR`
    intro i
    dsimp [out]
    rw [rchartToMGChart_chartSet]
    exact (hokR.val_eq i).symm
  · -- `qT`
    intro i
    dsimp [out, MeasuredGap.qInt]
    rw [rchartToMGChart_chartSet]
    exact (setIntegral_rchart_of_stepConstOn hokT hstepT i).1.symm
  · -- `qR`
    intro i
    dsimp [out, MeasuredGap.qInt]
    rw [rchartToMGChart_chartSet]
    exact (setIntegral_rchart_of_stepConstOn hokR hstepR i).1.symm
  · -- `valRsegs`
    intro i
    exact rchartToMGChart_segVals hokR i
  · -- Row moment error bounds for `0 < (V i).val (chartSet req.bank)`
    intro i hv_pos
    dsimp only [out]
    have hv_rval : PriceGrid.RChart.rval recBank i = (V i).val (MeasuredGap.chartSet req.bank) := by
      have hv_eq : (V i).val (PriceGrid.RChart.toSet recBank) =
          PriceGrid.RChart.rval recBank i := hrec.val_eq i
      rw [← hv_eq, ← rchartToMGChart_chartSet, hbank_eq]
    have hscale_i : momInp.rowScale i = 1 / (V i).val (MeasuredGap.chartSet req.bank) := by
      change (if 0 < PriceGrid.RChart.rval recBank i then
          1 / PriceGrid.RChart.rval recBank i else 0) =
        1 / (V i).val (MeasuredGap.chartSet req.bank)
      have hv_rval_pos : 0 < PriceGrid.RChart.rval recBank i := hv_rval.symm ▸ hv_pos
      rw [ite_eq_left hv_rval_pos, hv_rval]
    -- Pointwise identification of `rateFn` and `weightFn` on `momInp.chartSet`
    have hrate_on : ∀ (A : Fin M₀) {x : ℝ}, x ∈ (momInp.cells A).toSet →
        (∀ l : { l : Fin k // l ∈ req.refundTitles },
          momInp.rateFn (.inl l) x = req.refund l.1 x) ∧
        momInp.rateFn (.inr 0) x = req.scale * req.αr ∧
        momInp.rateFn (.inr 1) x = req.scale * req.ρr := by
      intro A x hx
      rw [momInp.rateFn_eq_on_cell (.inr 0) A hx, momInp.rateFn_eq_on_cell (.inr 1) A hx]
      set c_seg := pgSegToCell (recBank.get A).seg
      have hc_val : (⟨c_seg.a, c_seg.b, c_seg.rc⟩ : ChartSeg).Valid := hcells_val A
      have hne : segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩ = true := by
        cases h : segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩
        · exfalso
          have hemp := toSet_eq_empty_of_segNonempty_false hc_val h
          exact Set.notMem_empty x (hemp ▸ hx)
        · rfl
      have hca_mem_cell : c_seg.a ∈ c_seg.toSet := (segNonempty_true_iff hc_val).mp hne
      have hca_in_bank : c_seg.a ∈ MeasuredGap.chartSet req.bank := by
        rw [← hchartSet_eq]
        exact Set.mem_iUnion.mpr ⟨A, hca_mem_cell⟩
      have hsum_sub :
          (∑ l : { l : Fin k // l ∈ req.refundTitles }, req.refund l.1 c_seg.a) =
            ∑ l : Fin k, req.refund l c_seg.a := by
        rw [Finset.sum_coe_sort req.refundTitles (fun l => req.refund l c_seg.a)]
        exact Finset.sum_subset (Finset.subset_univ _) fun l _ hl => href_zero l hl c_seg.a
      have hcond :
          (segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩ &&
            decide (∀ l : { l : Fin k // l ∈ req.refundTitles }, 0 ≤ req.refund l.1 c_seg.a) &&
            decide (0 ≤ req.scale * req.αr) && decide (0 ≤ req.scale * req.ρr) &&
            decide ((∑ l : { l : Fin k // l ∈ req.refundTitles }, req.refund l.1 c_seg.a) +
              req.scale * (req.αr + req.ρr) ≤ 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hne, fun l => (href_ok l.1).2.2 c_seg.a⟩,
          mul_nonneg hscale_pos.le hα_nn⟩, mul_nonneg hscale_pos.le hρ_nn⟩, ?_⟩
        rw [hsum_sub]
        exact hsum_le1 c_seg.a hca_in_bank
      refine ⟨fun l => ?_, ?_, ?_⟩
      · rw [momInp.rateFn_eq_on_cell (.inl l) A hx]
        change b3ResRate₀ req c_seg (.inl l) = req.refund l.1 x
        unfold b3ResRate₀
        rw [ite_eq_left hcond]
        exact (href_step l.1 l.2 _ (List.get_mem _ A) x hx).symm
      · change b3ResRate₀ req c_seg (.inr 0) = req.scale * req.αr
        unfold b3ResRate₀
        rw [ite_eq_left hcond]
      · change b3ResRate₀ req c_seg (.inr 1) = req.scale * req.ρr
        unfold b3ResRate₀
        rw [ite_eq_left hcond]
    -- Helper converting scaled moment error at `(i, tag)` to unscaled error `≤ e_mom * v_i(bank)`
    have herr_of : ∀ tag : { l : Fin k // l ∈ req.refundTitles } ⊕ Fin 4,
        let r := ev (i, tag)
        |(∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V i).measure) -
         (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
              ∂(V i).measure)| ≤
          e_mom * (V i).val (MeasuredGap.chartSet req.bank) := by
      intro tag
      let r := ev (i, tag)
      have hmr : momInp.momentReader r = i := by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hbuyers : momInp.buyers = id := rfl
      have hraw := hvalid.2.2.2.2.2.2.2.2.2 r
      rw [hbuyers, hmr] at hraw
      dsimp only [id] at hraw
      rw [hscale_i, ← mul_sub, abs_mul,
        abs_of_pos (one_div_pos.mpr hv_pos), one_div_mul_eq_div,
        div_le_iff₀ hv_pos] at hraw
      exact hraw
    have he_bound :
        e_mom * (V i).val (MeasuredGap.chartSet req.bank) ≤
          req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) /
            ((req.refundTitles.card : ℝ) + 1) := by
      have h1 : e_mom ≤ req.acc * req.scale / ((req.refundTitles.card : ℝ) + 1) :=
        min_le_right _ _
      calc e_mom * (V i).val (MeasuredGap.chartSet req.bank)
          ≤ (req.acc * req.scale / ((req.refundTitles.card : ℝ) + 1)) *
              (V i).val (MeasuredGap.chartSet req.bank) :=
            mul_le_mul_of_nonneg_right h1 hv_pos.le
        _ = req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) /
              ((req.refundTitles.card : ℝ) + 1) := by ring
    have he_le_s :
        e_mom * (V i).val (MeasuredGap.chartSet req.bank) ≤
          req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
      refine he_bound.trans ?_
      exact div_le_self (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) req.refundTitles.card])
    -- Weight-1 and weight-Q simplifications on any measurable `Y ⊆ momInp.chartSet`
    have hweight_one : ∀ {r : Fin D}
        (_hw : ∀ A : Fin M₀, momInp.weightVal r A = 1)
        {Y : Set ℝ} (hYm : MeasurableSet Y) (hYsub : Y ⊆ momInp.chartSet),
        (∫ x in Y, momInp.weightFn r x ∂(V i).measure) = (V i).val Y := by
      intro r hw Y hYm hYsub
      have hcongr : Set.EqOn (momInp.weightFn r) (fun _ => (1 : ℝ)) Y := by
        intro x hx
        obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp (hYsub hx)
        rw [momInp.weightFn_eq_on_cell r A hxA, hw A]
      rw [setIntegral_congr_fun hYm hcongr]
      simp [CakeValuation.val, Measure.real]
    have hweight_Q : ∀ {r : Fin D}
        (_hw : ∀ A : Fin M₀, momInp.weightVal r A = req.Q (recBank.get A).seg.a)
        {Y : Set ℝ} (hYm : MeasurableSet Y) (hYsub : Y ⊆ momInp.chartSet),
        (∫ x in Y, momInp.weightFn r x ∂(V i).measure) =
          MeasuredGap.qInt (V i) req.Q Y := by
      intro r hw Y hYm hYsub
      have hcongr : Set.EqOn (momInp.weightFn r) req.Q Y := by
        intro x hx
        obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp (hYsub hx)
        rw [momInp.weightFn_eq_on_cell r A hxA, hw A]
        exact (hQ_step _ (List.get_mem _ A) x hxA).symm
      exact setIntegral_congr_fun hYm hcongr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Sum of refund errors `≤ req.acc * s`
      have hsub_sum :
          (∑ l : Fin k,
            |(V i).val (MeasuredGap.chartSet (rchartToMGChart (recF l))) -
              ∫ x in MeasuredGap.chartSet req.bank, req.refund l x ∂(V i).measure|) =
          ∑ l ∈ req.refundTitles,
            |(V i).val (MeasuredGap.chartSet (rchartToMGChart (recF l))) -
              ∫ x in MeasuredGap.chartSet req.bank, req.refund l x ∂(V i).measure| := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
        dsimp [recF]
        rw [dite_eq_right hl]
        have h0 : ∫ x in MeasuredGap.chartSet req.bank, req.refund l x ∂(V i).measure = 0 := by
          have : Set.EqOn (req.refund l) (fun _ => (0 : ℝ)) (MeasuredGap.chartSet req.bank) :=
            fun x _ => href_zero l hl x
          rw [setIntegral_congr_fun (MeasuredGap.measurableSet_chartSet _) this]
          simp
        simp [h0]
      rw [hsub_sum, ← Finset.sum_coe_sort]
      have hper_l : ∀ l : { l : Fin k // l ∈ req.refundTitles },
          |(V i).val (MeasuredGap.chartSet (rchartToMGChart (recF l.1))) -
            ∫ x in MeasuredGap.chartSet req.bank, req.refund l.1 x ∂(V i).measure| ≤
          req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) /
            ((req.refundTitles.card : ℝ) + 1) := by
        intro l
        have herr := (herr_of (.inl l)).trans he_bound
        let r := ev (i, .inl l)
        have hcol : momInp.momentColor r = .inl l := by
          dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
        have hw1 : ∀ A : Fin M₀, momInp.weightVal r A = 1 := fun A => by
          dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
        have hrecF_eq : MeasuredGap.chartSet (rchartToMGChart (recF l.1)) = res.piece (.inl l) := by
          have hrf : recF l.1 = rchartOfColor res (.inl l) := by
            simp only [recF, l.2, ↓reduceDIte, Subtype.coe_eta]
          rw [hrf, rchartToMGChart_chartSet, rchartOfColor_toSet]
        have hI1 : (∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V i).measure) =
            (V i).val (MeasuredGap.chartSet (rchartToMGChart (recF l.1))) := by
          rw [hcol, hweight_one hw1 (hvalid.1 (.inl l)).measurableSet (hpiece_sub (.inl l)),
            hrecF_eq]
        have hI2 : (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x) ∂(V i).measure) =
            ∫ x in MeasuredGap.chartSet req.bank, req.refund l.1 x ∂(V i).measure := by
          rw [hcol]
          have hcongr : Set.EqOn
              (fun x => momInp.rateFn (.inl l) x * momInp.weightFn r x)
              (req.refund l.1) momInp.chartSet := by
            intro x hx
            dsimp only
            obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
            rw [(hrate_on A hxA).1 l, momInp.weightFn_eq_on_cell r A hxA, hw1 A, mul_one]
          rw [setIntegral_congr_fun momInp.measurableSet_chartSet hcongr, hchartSet_eq]
        rwa [hI1, hI2] at herr
      calc ∑ l : { l : Fin k // l ∈ req.refundTitles },
            |(V i).val (MeasuredGap.chartSet (rchartToMGChart (recF l.1))) -
              ∫ x in MeasuredGap.chartSet req.bank, req.refund l.1 x ∂(V i).measure|
          ≤ ∑ _l : { l : Fin k // l ∈ req.refundTitles },
              (req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) /
                ((req.refundTitles.card : ℝ) + 1)) :=
            Finset.sum_le_sum fun l _ => hper_l l
        _ = (req.refundTitles.card : ℝ) *
              (req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) /
                ((req.refundTitles.card : ℝ) + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            have hnn : 0 ≤ req.acc * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
              positivity
            nlinarith
    · -- 2. `T` mass error
      have herr := (herr_of (.inr 0)).trans he_le_s
      let r := ev (i, .inr 0)
      have hcol : momInp.momentColor r = .inr 0 := by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hw1 : ∀ A : Fin M₀, momInp.weightVal r A = 1 := fun A => by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hI1 : (∫ x in res.piece (momInp.momentColor r),
          momInp.weightFn r x ∂(V i).measure) =
          (V i).val (MeasuredGap.chartSet (rchartToMGChart recT)) := by
        rw [hcol, hweight_one hw1 (hvalid.1 (.inr 0)).measurableSet (hpiece_sub (.inr 0)),
          rchartToMGChart_chartSet, rchartOfColor_toSet]
      have hI2 : (∫ x in momInp.chartSet,
          (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x) ∂(V i).measure) =
          req.αr * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
        rw [hcol]
        have hcongr : Set.EqOn
            (fun x => momInp.rateFn (.inr 0) x * momInp.weightFn r x)
            (fun _ => req.scale * req.αr) momInp.chartSet := by
          intro x hx
          dsimp only
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
          rw [(hrate_on A hxA).2.1, momInp.weightFn_eq_on_cell r A hxA, hw1 A, mul_one]
        rw [setIntegral_congr_fun momInp.measurableSet_chartSet hcongr, hchartSet_eq,
          setIntegral_const]
        simp only [CakeValuation.val, smul_eq_mul]
        ring
      rwa [hI1, hI2] at herr
    · -- 3. `T` `Q`-integral error
      have herr := (herr_of (.inr 1)).trans he_le_s
      let r := ev (i, .inr 1)
      have hcol : momInp.momentColor r = .inr 0 := by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hwQ : ∀ A : Fin M₀, momInp.weightVal r A = req.Q (recBank.get A).seg.a := fun A => by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hI1 : (∫ x in res.piece (momInp.momentColor r),
          momInp.weightFn r x ∂(V i).measure) =
          MeasuredGap.qInt (V i) req.Q (MeasuredGap.chartSet (rchartToMGChart recT)) := by
        rw [hcol, hweight_Q hwQ (hvalid.1 (.inr 0)).measurableSet (hpiece_sub (.inr 0)),
          rchartToMGChart_chartSet, rchartOfColor_toSet]
      have hI2 : (∫ x in momInp.chartSet,
          (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x) ∂(V i).measure) =
          req.αr * MeasuredGap.qMean (V i) req.Q (MeasuredGap.chartSet req.bank) *
            (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
        rw [hcol]
        have hcongr : Set.EqOn
            (fun x => momInp.rateFn (.inr 0) x * momInp.weightFn r x)
            (fun x => (req.scale * req.αr) * req.Q x) momInp.chartSet := by
          intro x hx
          dsimp only
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
          rw [(hrate_on A hxA).2.1, momInp.weightFn_eq_on_cell r A hxA, hwQ A,
            (hQ_step _ (List.get_mem _ A) x hxA).symm]
        rw [setIntegral_congr_fun momInp.measurableSet_chartSet hcongr, hchartSet_eq,
          MeasureTheory.integral_const_mul]
        unfold MeasuredGap.qMean MeasuredGap.qInt
        have hv_ne : (V i).val (MeasuredGap.chartSet req.bank) ≠ 0 := hv_pos.ne'
        field_simp [hv_ne]
      rwa [hI1, hI2] at herr
    · -- 4. `R` mass error
      have herr := (herr_of (.inr 2)).trans he_le_s
      let r := ev (i, .inr 2)
      have hcol : momInp.momentColor r = .inr 1 := by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hw1 : ∀ A : Fin M₀, momInp.weightVal r A = 1 := fun A => by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hI1 : (∫ x in res.piece (momInp.momentColor r),
          momInp.weightFn r x ∂(V i).measure) =
          (V i).val (MeasuredGap.chartSet (rchartToMGChart recR)) := by
        rw [hcol, hweight_one hw1 (hvalid.1 (.inr 1)).measurableSet (hpiece_sub (.inr 1)),
          rchartToMGChart_chartSet, rchartOfColor_toSet]
      have hI2 : (∫ x in momInp.chartSet,
          (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x) ∂(V i).measure) =
          req.ρr * (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
        rw [hcol]
        have hcongr : Set.EqOn
            (fun x => momInp.rateFn (.inr 1) x * momInp.weightFn r x)
            (fun _ => req.scale * req.ρr) momInp.chartSet := by
          intro x hx
          dsimp only
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
          rw [(hrate_on A hxA).2.2, momInp.weightFn_eq_on_cell r A hxA, hw1 A, mul_one]
        rw [setIntegral_congr_fun momInp.measurableSet_chartSet hcongr, hchartSet_eq,
          setIntegral_const]
        simp only [CakeValuation.val, smul_eq_mul]
        ring
      rwa [hI1, hI2] at herr
    · -- 5. `R` `Q`-integral error
      have herr := (herr_of (.inr 3)).trans he_le_s
      let r := ev (i, .inr 3)
      have hcol : momInp.momentColor r = .inr 1 := by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hwQ : ∀ A : Fin M₀, momInp.weightVal r A = req.Q (recBank.get A).seg.a := fun A => by
        dsimp [momInp, mkB3ResMomInp, r]; rw [ev.symm_apply_apply]
      have hI1 : (∫ x in res.piece (momInp.momentColor r),
          momInp.weightFn r x ∂(V i).measure) =
          MeasuredGap.qInt (V i) req.Q (MeasuredGap.chartSet (rchartToMGChart recR)) := by
        rw [hcol, hweight_Q hwQ (hvalid.1 (.inr 1)).measurableSet (hpiece_sub (.inr 1)),
          rchartToMGChart_chartSet, rchartOfColor_toSet]
      have hI2 : (∫ x in momInp.chartSet,
          (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x) ∂(V i).measure) =
          req.ρr * MeasuredGap.qMean (V i) req.Q (MeasuredGap.chartSet req.bank) *
            (req.scale * (V i).val (MeasuredGap.chartSet req.bank)) := by
        rw [hcol]
        have hcongr : Set.EqOn
            (fun x => momInp.rateFn (.inr 1) x * momInp.weightFn r x)
            (fun x => (req.scale * req.ρr) * req.Q x) momInp.chartSet := by
          intro x hx
          dsimp only
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
          rw [(hrate_on A hxA).2.2, momInp.weightFn_eq_on_cell r A hxA, hwQ A,
            (hQ_step _ (List.get_mem _ A) x hxA).symm]
        rw [setIntegral_congr_fun momInp.measurableSet_chartSet hcongr, hchartSet_eq,
          MeasureTheory.integral_const_mul]
        unfold MeasuredGap.qMean MeasuredGap.qInt
        have hv_ne : (V i).val (MeasuredGap.chartSet req.bank) ≠ 0 := hv_pos.ne'
        field_simp [hv_ne]
      rwa [hI1, hI2] at herr

/-! ### 2.2 Concrete Option-Arm Rounding (`concreteB3Opt`) -/

/-- Per-triple query constant `cOpt` for Section B.3 option-arm rounding (`roundMomentsLogFree`
for `k ≥ 4`, `roundMomentsGeneral` for `2 ≤ k < 4`). -/
noncomputable def b3COpt (k : ℕ) (Γ : ℝ) : ℕ :=
  let e := MeasuredGap.hR k Γ / 4
  if 4 ≤ k then
    4 * logFreeQueryConstant (1 / 2) 3 (Real.log (1 / e) / Real.log (k : ℝ))
  else
    4 * generalMomentConstant * (1 + ⌈Real.log (8 * (k : ℝ) ^ 3 / e)⌉₊)

private def B3OptGuard {k : ℕ} (inp : MeasuredGap.B3Input k) (st : MeasuredGap.B3St k)
    (recT : PriceGrid.RChart (Fin k)) : Prop :=
  let req := MeasuredGap.optReqOf inp st
  let e := MeasuredGap.hR k inp.Γ / 4
  1 ≤ k ∧ 1 ≤ req.M ∧ 0 < e ∧ e < 1 ∧
  (∀ i ∈ inp.pos, 0 < st.unit i) ∧
  (∀ r : Fin req.M, 0 ≤ req.mid r ∧ req.mid r ≤ 1) ∧
  (∀ A : Fin recT.length, (pgSegToCell (recT.get A).seg).Valid) ∧
  Pairwise (fun A B : Fin recT.length =>
    Disjoint (pgSegToCell (recT.get A).seg).toSet
      (pgSegToCell (recT.get B).seg).toSet) ∧
  (∀ A : Fin recT.length, inp.Q (recT.get A).seg.a ∈ Set.Icc (0 : ℝ) 1)

private noncomputable def mkB3OptMomInp {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k) (recT : PriceGrid.RChart (Fin k))
    (hguard : B3OptGuard inp st recT) :
    let M := (MeasuredGap.optReqOf inp st).M
    RecordedMomentProblem k k recT.length (Fintype.card (Fin M × Bool × Bool)) (Fin M × Bool) :=
  let req := MeasuredGap.optReqOf inp st
  let M := req.M
  let ev : (Fin M × Bool × Bool) ≃ Fin (Fintype.card (Fin M × Bool × Bool)) :=
    Fintype.equivFin (Fin M × Bool × Bool)
  { buyers := id
    rowScale := fun i => if i ∈ inp.pos then 1 / st.unit i else 0
    hscale_nn := fun i => by
      split_ifs with hi
      · exact div_nonneg zero_le_one (hguard.2.2.2.2.1 i hi).le
      · exact le_rfl
    cells := fun A => pgSegToCell (recT.get A).seg
    hcells_valid := hguard.2.2.2.2.2.2.1
    hcells_disj := hguard.2.2.2.2.2.2.2.1
    rate₀ := fun A col =>
      if col.2 then MeasuredGap.ratePlus M inp.Q (req.mid col.1) (recT.get A).seg.a
      else MeasuredGap.rateMinus M inp.Q (req.mid col.1) (recT.get A).seg.a
    hrate_nn := fun A col => by
      have hQA := hguard.2.2.2.2.2.2.2.2 A
      rcases col with ⟨r, b⟩
      have hmid := hguard.2.2.2.2.2.1 r
      dsimp only [req, List.get_eq_getElem] at hQA hmid ⊢
      cases b
      · dsimp only [MeasuredGap.rateMinus]
        exact div_nonneg (by linarith [hQA.2, hmid.1]) (by positivity)
      · dsimp only [MeasuredGap.ratePlus]
        exact div_nonneg (by linarith [hQA.1, hmid.2]) (by positivity)
    hrate_sum := fun A => by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ r : Fin M,
          (∑ b : Bool,
            if b then MeasuredGap.ratePlus M inp.Q (req.mid r) (recT.get A).seg.a
            else MeasuredGap.rateMinus M inp.Q (req.mid r) (recT.get A).seg.a) =
          MeasuredGap.ratePlus M inp.Q (req.mid r) (recT.get A).seg.a +
            MeasuredGap.rateMinus M inp.Q (req.mid r) (recT.get A).seg.a := by
        intro r
        rw [Fintype.sum_bool]
        simp
      simp_rw [h1]
      exact MeasuredGap.sum_option_rates_eq_one hguard.2.1 req.mid (recT.get A).seg.a
    hD_pos := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have hM1 := hguard.2.1
      omega
    momentColor := fun idx => ((ev.symm idx).1, (ev.symm idx).2.1)
    momentReader := fun idx =>
      if (ev.symm idx).2.2 then req.rdP (ev.symm idx).1 else req.rdM (ev.symm idx).1
    weightVal := fun _ _ => 1
    hweight_mem := fun _ _ => ⟨zero_le_one, le_rfl⟩
    initVal := fun i A => (recT.get A).rv i }

/-- Concrete `RWTree` procedure for Section B.3 option-arm rounding, returning `(oo, recArmP, recArmM)`. -/
noncomputable def concreteB3Opt {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k) (recT : PriceGrid.RChart (Fin k)) :
    RWTree k (MeasuredGap.OptOut k (MeasuredGap.optReqOf inp st).M ×
      (Fin (MeasuredGap.optReqOf inp st).M → PriceGrid.RChart (Fin k)) ×
      (Fin (MeasuredGap.optReqOf inp st).M → PriceGrid.RChart (Fin k))) :=
  let M := (MeasuredGap.optReqOf inp st).M
  if _hM : M = 0 then
    .pure (MeasuredGap.emptyOpt M, fun _ => [], fun _ => [])
  else if hguard : B3OptGuard inp st recT then
    let e_opt := MeasuredGap.hR k inp.Γ / 4
    let momInp := mkB3OptMomInp inp st recT hguard
    let tree :=
      if 4 ≤ k then roundMomentsLogFree momInp (1 / 2) e_opt
      else roundMomentsGeneral momInp e_opt
    tree.map fun res =>
      let recArmP : Fin M → PriceGrid.RChart (Fin k) := fun r => rchartOfColor res (r, true)
      let recArmM : Fin M → PriceGrid.RChart (Fin k) := fun r => rchartOfColor res (r, false)
      let oo : MeasuredGap.OptOut k M :=
        { armP := fun r => rchartToMGChart (recArmP r)
          armM := fun r => rchartToMGChart (recArmM r)
          valP := fun r i => PriceGrid.RChart.rval (recArmP r) i
          valM := fun r i => PriceGrid.RChart.rval (recArmM r) i }
      (oo, recArmP, recArmM)
  else
    .pure (MeasuredGap.emptyOpt M, fun _ => [], fun _ => [])

lemma concreteB3Opt_spec {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {st : MeasuredGap.B3St k} (hB : MeasuredGap.InvB V inp st)
    {recT : PriceGrid.RChart (Fin k)} (hrecT : PriceGrid.RChart.OK V id recT)
    (hT_eq : rchartToMGChart recT = st.T)
    (hQ_step : ∀ r ∈ recT, StepConstOn inp.Q r.seg) :
    RWTree.Spec V
      (fun (oo, recArmP, recArmM) =>
        MeasuredGap.OptOK V inp st oo ∧
        (∀ r, PriceGrid.RChart.OK V id (recArmP r) ∧ rchartToMGChart (recArmP r) = oo.armP r) ∧
        (∀ r, PriceGrid.RChart.OK V id (recArmM r) ∧ rchartToMGChart (recArmM r) = oo.armM r))
      (b3COpt k inp.Γ * k * ((MeasuredGap.optReqOf inp st).M + 1))
      (concreteB3Opt inp st recT) := by
  unfold concreteB3Opt
  dsimp only
  by_cases hM : (MeasuredGap.optReqOf inp st).M = 0
  · -- `M = 0`: no mixed titles, `0` queries
    rw [dite_eq_left hM]
    refine RWTree.Spec.mono_budget ?_ (Nat.zero_le _)
    exact RWTree.Spec.pure ⟨⟨fun _ => rfl, fun h => absurd hM h⟩,
      fun r => absurd r.isLt (by omega), fun r => absurd r.isLt (by omega)⟩
  · -- `M ≠ 0`: establish `B3OptGuard` first, then rewrite via `dite_eq_left hguard`
    rw [dite_eq_right hM]
    set req := MeasuredGap.optReqOf inp st
    set M := req.M
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have he_pos : 0 < MeasuredGap.hR k inp.Γ / 4 :=
      div_pos (MeasuredGap.hR_pos hyp.k_pos hyp.adm.Γ_pos) (by norm_num)
    have he_lt : MeasuredGap.hR k inp.Γ / 4 < 1 := by
      have h1 := MeasuredGap.hR_le_alpha hyp.k_pos hyp.adm.Γ_pos hyp.adm.Γ_le_one
      have h2 := MeasuredGap.alphaR_le_one hyp.k_pos
      linarith
    have hcells_val : ∀ A : Fin recT.length, (pgSegToCell (recT.get A).seg).Valid :=
      fun A => hrecT.valid _ (List.get_mem _ A)
    have hcells_disj : Pairwise (fun A B : Fin recT.length =>
        Disjoint (pgSegToCell (recT.get A).seg).toSet
          (pgSegToCell (recT.get B).seg).toSet) := by
      intro A B hne
      by_cases hlt : A < B
      · exact (List.pairwise_iff_get.mp hrecT.disj) A B hlt
      · exact ((List.pairwise_iff_get.mp hrecT.disj) B A
          (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have hmid : ∀ r : Fin M, 0 ≤ req.mid r ∧ req.mid r ≤ 1 := by
      intro r
      change 0 ≤ (st.qT ((MeasuredGap.trsOf inp st).get r).2.1 /
            st.valT ((MeasuredGap.trsOf inp st).get r).2.1 +
          st.qT ((MeasuredGap.trsOf inp st).get r).2.2 /
            st.valT ((MeasuredGap.trsOf inp st).get r).2.2) / 2 ∧
        (st.qT ((MeasuredGap.trsOf inp st).get r).2.1 /
            st.valT ((MeasuredGap.trsOf inp st).get r).2.1 +
          st.qT ((MeasuredGap.trsOf inp st).get r).2.2 /
            st.valT ((MeasuredGap.trsOf inp st).get r).2.2) / 2 ≤ 1
      rw [hB.common.qT, hB.common.valT, hB.common.qT, hB.common.valT]
      have h1 := MeasuredGap.qMean_nonneg hyp.Q_stat (V ((MeasuredGap.trsOf inp st).get r).2.1)
        (MeasuredGap.chartSet st.T)
      have h2 := MeasuredGap.qMean_le_one hyp.Q_stat (V ((MeasuredGap.trsOf inp st).get r).2.1)
        (MeasuredGap.chartSet st.T)
      have h3 := MeasuredGap.qMean_nonneg hyp.Q_stat (V ((MeasuredGap.trsOf inp st).get r).2.2)
        (MeasuredGap.chartSet st.T)
      have h4 := MeasuredGap.qMean_le_one hyp.Q_stat (V ((MeasuredGap.trsOf inp st).get r).2.2)
        (MeasuredGap.chartSet st.T)
      unfold MeasuredGap.qMean at h1 h2 h3 h4
      exact ⟨by linarith, by linarith⟩
    have hguard : B3OptGuard inp st recT :=
      ⟨hyp.k_pos, hM1, he_pos, he_lt, fun i hi => (hB.rows i hi).unit_pos, hmid,
        hcells_val, hcells_disj, fun A => ⟨hyp.Q_stat.nonneg _, hyp.Q_stat.le_one _⟩⟩
    rw [dite_eq_left hguard]
    set e_opt := MeasuredGap.hR k inp.Γ / 4
    set momInp := mkB3OptMomInp inp st recT hguard
    let D := Fintype.card (Fin M × Bool × Bool)
    have hD_eq : D = 4 * M := by
      dsimp [D]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    have hM_le : M ≤ k ^ 2 := MeasuredGap.length_allTriples_le _ _ _ _ _
    have hchartSet_eq : momInp.chartSet = MeasuredGap.chartSet st.T := by
      rw [← hT_eq, rchartToMGChart_chartSet]
      ext x
      simp only [RecordedMomentProblem.chartSet, PriceGrid.RChart.toSet, mem_iUnion,
        momInp, mkB3OptMomInp]
      exact ⟨fun ⟨A, hx⟩ => ⟨recT.get A, List.get_mem _ A, hx⟩,
        fun ⟨s, hs, hx⟩ => by obtain ⟨A, rfl⟩ := List.mem_iff_get.mp hs; exact ⟨A, hx⟩⟩
    have hcompat : momInp.Compatible V := by
      refine ⟨fun i A => hrecT.recd _ (List.get_mem _ A) i, fun i => ?_⟩
      change (if i ∈ inp.pos then 1 / st.unit i else 0) * (V i).val momInp.chartSet ≤ 1
      split_ifs with hi
      · have hrow := hB.rows i hi
        have hsm := hyp.small_rates
        have hα_pos := MeasuredGap.alphaR_pos hyp.k_pos
        have hρ_pos := MeasuredGap.rhoR_pos hyp.k_pos hyp.adm.Γ_pos
        have he_pos0 := hyp.adm.e_pos
        have hT_le : (V i).val (MeasuredGap.chartSet st.T) ≤ st.unit i := by
          have h1 : MeasuredGap.alphaR k + inp.e ≤ 1 := by linarith
          calc (V i).val (MeasuredGap.chartSet st.T)
              ≤ (MeasuredGap.alphaR k + inp.e) * st.unit i := hrow.T_hi
            _ ≤ 1 * st.unit i := mul_le_mul_of_nonneg_right h1 hrow.unit_pos.le
            _ = st.unit i := one_mul _
        rw [hchartSet_eq, one_div_mul_eq_div, div_le_one hrow.unit_pos]
        exact hT_le
      · rw [zero_mul]; exact zero_le_one
    -- Both branches (`4 ≤ k` and `k < 4`) achieve `momInp.ValidResult V e_opt` within budget
    have htree :
        RWTree.Spec V (fun res => momInp.ValidResult V e_opt res)
          (b3COpt k inp.Γ * k * (M + 1))
          (if 4 ≤ k then roundMomentsLogFree momInp (1 / 2) e_opt
           else roundMomentsGeneral momInp e_opt) := by
      split_ifs with hk4
      · have hR_card : ∀ c : Fin M × Bool, (momInp.readersOfColor c).card ≤ 2 := by
          rintro ⟨r₀, b₀⟩
          have hsub : momInp.readersOfColor (r₀, b₀) ⊆ {req.rdP r₀, req.rdM r₀} := by
            intro i hi
            simp only [RecordedMomentProblem.readersOfColor, Finset.mem_filter,
              Finset.mem_univ, true_and] at hi
            rcases hi with ⟨idx, rfl, hcol⟩
            dsimp [momInp, mkB3OptMomInp] at hcol ⊢
            injection hcol with hr_eq _
            rw [hr_eq]
            change (if _ then req.rdP r₀ else req.rdM r₀) ∈ ({req.rdP r₀, req.rdM r₀} : Finset (Fin k))
            split_ifs <;> simp
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have hR_pow : (2 : ℝ) ≤ (k : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
          have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          have h2_eq : (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := h2_eq
            _ ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hk4R (by norm_num)
            _ = (k : ℝ) ^ (1 - (1 / 2 : ℝ)) := by norm_num
        have hD_poly : (D : ℝ) ≤ (k : ℝ) ^ (3 : ℝ) := by
          have h1 : D ≤ k ^ 3 := by
            calc D = 4 * M := hD_eq
              _ ≤ k * k ^ 2 := Nat.mul_le_mul hk4 hM_le
              _ = k ^ 3 := by ring
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact_mod_cast h1
        set B_err := Real.log (1 / e_opt) / Real.log (k : ℝ)
        have he_poly : 1 / e_opt ≤ (k : ℝ) ^ B_err := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hlogk_pos : 0 < Real.log (k : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < k by omega))
          rw [Real.rpow_def_of_pos hk_pos, mul_div_cancel₀ _ hlogk_pos.ne',
            Real.exp_log (one_div_pos.mpr he_pos)]
        have hlf := preserving_finitely_many_moments_log_free momInp V hcompat hR_card
          (by norm_num : (0 : ℝ) < 1 / 2) hR_pow hD_poly he_pos he_lt he_poly
        have hbud :
            logFreeQueryConstant (1 / 2) 3 B_err * k * D ≤ b3COpt k inp.Γ * k * (M + 1) := by
          unfold b3COpt
          dsimp only
          rw [ite_eq_left hk4, hD_eq]
          set C := logFreeQueryConstant (1 / 2) 3 B_err
          calc C * k * (4 * M) = (4 * C) * k * M := by ring
            _ ≤ (4 * C) * k * (M + 1) := Nat.mul_le_mul_left _ (Nat.le_succ M)
        exact (hlf.mono_post (fun _ h => h.1)).mono_budget hbud
      · have hgen := preserving_finitely_many_moments_general momInp V hcompat he_pos he_lt
        have hbud :
            generalMomentConstant * k * D *
              (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_opt)⌉₊) ≤
            b3COpt k inp.Γ * k * (M + 1) := by
          unfold b3COpt
          dsimp only
          rw [ite_eq_right hk4]
          have h2kD_le : 2 * (k : ℝ) * (D : ℝ) ≤ 8 * (k : ℝ) ^ 3 := by
            have : 2 * k * D ≤ 8 * k ^ 3 := by
              calc 2 * k * D = 8 * k * M := by rw [hD_eq]; ring
                _ ≤ 8 * k * k ^ 2 := Nat.mul_le_mul_left _ hM_le
                _ = 8 * k ^ 3 := by ring
            exact_mod_cast this
          have hD_pos : 1 ≤ D := momInp.hD_pos
          have hk1 : 1 ≤ k := hguard.1
          have hnum_pos : 0 < 2 * (k : ℝ) * (D : ℝ) := by positivity
          have hlog_le : Real.log (2 * (k : ℝ) * (D : ℝ) / e_opt) ≤
              Real.log (8 * (k : ℝ) ^ 3 / e_opt) :=
            Real.log_le_log (div_pos hnum_pos he_pos)
              (div_le_div_of_nonneg_right h2kD_le he_pos.le)
          have hceil_le : 1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_opt)⌉₊ ≤
              1 + ⌈Real.log (8 * (k : ℝ) ^ 3 / e_opt)⌉₊ :=
            Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1
          set L1 := 1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e_opt)⌉₊
          set L2 := 1 + ⌈Real.log (8 * (k : ℝ) ^ 3 / e_opt)⌉₊
          calc generalMomentConstant * k * D * L1
              ≤ generalMomentConstant * k * D * L2 := Nat.mul_le_mul_left _ hceil_le
            _ = (4 * generalMomentConstant * L2) * k * M := by rw [hD_eq]; ring
            _ ≤ (4 * generalMomentConstant * L2) * k * (M + 1) :=
                Nat.mul_le_mul_left _ (Nat.le_succ M)
        exact (hgen.mono_post (fun _ h => h.1)).mono_budget hbud
    dsimp only [RWTree.map]
    refine (htree.bind (q₂ := 0) fun res hvalid => .pure ?_).mono_budget (Nat.add_zero _).le
    set recArmP : Fin M → PriceGrid.RChart (Fin k) := fun r => rchartOfColor res (r, true)
    set recArmM : Fin M → PriceGrid.RChart (Fin k) := fun r => rchartOfColor res (r, false)
    have hokP : ∀ r, PriceGrid.RChart.OK V id (recArmP r) :=
      fun r => rchartOfColor_ok rfl hvalid (r, true)
    have hokM : ∀ r, PriceGrid.RChart.OK V id (recArmM r) :=
      fun r => rchartOfColor_ok rfl hvalid (r, false)
    refine ⟨⟨fun h' => absurd h' hM, fun _ => ?_⟩,
      fun r => ⟨hokP r, rfl⟩, fun r => ⟨hokM r, rfl⟩⟩
    -- Prove `MeasuredGap.OptPost`
    set oo : MeasuredGap.OptOut k M :=
      { armP := fun r => rchartToMGChart (recArmP r)
        armM := fun r => rchartToMGChart (recArmM r)
        valP := fun r i => PriceGrid.RChart.rval (recArmP r) i
        valM := fun r i => PriceGrid.RChart.rval (recArmM r) i }
    have harm_set : ∀ j : Fin M × Bool,
        MeasuredGap.chartSet (MeasuredGap.armFam oo j) = res.piece j := by
      rintro ⟨r, b⟩
      cases b <;>
        simp [MeasuredGap.armFam, oo, recArmP, recArmM,
          rchartToMGChart_chartSet, rchartOfColor_toSet]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨r, b⟩
      cases b
      · exact rchartToMGChart_valid (hokM r)
      · exact rchartToMGChart_valid (hokP r)
    · intro j₁ j₂ hne
      rw [harm_set j₁, harm_set j₂]
      exact hvalid.2.1 hne
    · simp_rw [harm_set]
      rw [hvalid.2.2.1, hchartSet_eq]
      rfl
    · intro r i
      dsimp [oo]
      rw [rchartToMGChart_chartSet]
      exact ((hokP r).val_eq i).symm
    · intro r i
      dsimp [oo]
      rw [rchartToMGChart_chartSet]
      exact ((hokM r).val_eq i).symm
    · intro r j hj
      have hrd := MeasuredGap.allTriples_readers (List.get_mem (MeasuredGap.trsOf inp st) r)
      simp only [MeasuredGap.readersOn, Finset.mem_filter] at hrd
      set ev : (Fin M × Bool × Bool) ≃ Fin D := Fintype.equivFin (Fin M × Bool × Bool)
      have hpiece_sub : ∀ c : Fin M × Bool, res.piece c ⊆ momInp.chartSet := fun c => by
        rw [← hvalid.2.2.1]; exact subset_iUnion _ c
      -- Helper for a single `(b_arm, b_rd)`
      have harm_err : ∀ (b_arm b_rd : Bool),
          let j_rd := if b_rd then req.rdP r else req.rdM r
          |(V j_rd).val (res.piece (r, b_arm)) -
            ∫ x in MeasuredGap.chartSet st.T,
              (if b_arm then MeasuredGap.ratePlus M inp.Q (req.mid r) x
               else MeasuredGap.rateMinus M inp.Q (req.mid r) x) ∂(V j_rd).measure| ≤
            req.acc j_rd := by
        intro b_arm b_rd
        let j_rd := if b_rd then req.rdP r else req.rdM r
        have hj_pos : j_rd ∈ inp.pos := by
          dsimp [j_rd]; cases b_rd
          · exact hrd.1.1
          · exact hrd.2.1
        have hu_pos : 0 < st.unit j_rd := (hB.rows j_rd hj_pos).unit_pos
        let idx := ev (r, b_arm, b_rd)
        have hbuyers : momInp.buyers = id := rfl
        have hraw := hvalid.2.2.2.2.2.2.2.2.2 idx
        have hmr : momInp.momentReader idx = j_rd := by
          dsimp [momInp, mkB3OptMomInp, idx, j_rd]; rw [ev.symm_apply_apply]
        have hmc : momInp.momentColor idx = (r, b_arm) := by
          dsimp [momInp, mkB3OptMomInp, idx]; rw [ev.symm_apply_apply]
        have hsc : momInp.rowScale j_rd = 1 / st.unit j_rd := by
          change (if j_rd ∈ inp.pos then 1 / st.unit j_rd else 0) = 1 / st.unit j_rd
          rw [ite_eq_left hj_pos]
        rw [hbuyers, hmr, hmc] at hraw
        dsimp only [id] at hraw
        rw [hsc, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hu_pos),
          one_div_mul_eq_div, div_le_iff₀ hu_pos] at hraw
        have hI1 : (∫ x in res.piece (r, b_arm),
            momInp.weightFn idx x ∂(V j_rd).measure) =
            (V j_rd).val (res.piece (r, b_arm)) := by
          have hcongr : Set.EqOn (momInp.weightFn idx) (fun _ => (1 : ℝ))
              (res.piece (r, b_arm)) := by
            intro x hx
            obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp (hpiece_sub (r, b_arm) hx)
            rw [momInp.weightFn_eq_on_cell idx A hxA]
            rfl
          rw [setIntegral_congr_fun (hvalid.1 (r, b_arm)).measurableSet hcongr]
          simp [CakeValuation.val, Measure.real]
        have hI2 : (∫ x in momInp.chartSet,
            (momInp.rateFn (r, b_arm) x * momInp.weightFn idx x) ∂(V j_rd).measure) =
            ∫ x in MeasuredGap.chartSet st.T,
              (if b_arm then MeasuredGap.ratePlus M inp.Q (req.mid r) x
               else MeasuredGap.rateMinus M inp.Q (req.mid r) x) ∂(V j_rd).measure := by
          have hcongr : Set.EqOn
              (fun x => momInp.rateFn (r, b_arm) x * momInp.weightFn idx x)
              (fun x => if b_arm then MeasuredGap.ratePlus M inp.Q (req.mid r) x
                        else MeasuredGap.rateMinus M inp.Q (req.mid r) x)
              momInp.chartSet := by
            intro x hx
            dsimp only
            obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
            rw [momInp.rateFn_eq_on_cell (r, b_arm) A hxA,
              momInp.weightFn_eq_on_cell idx A hxA]
            change (if b_arm then MeasuredGap.ratePlus M inp.Q (req.mid r) (recT.get A).seg.a
              else MeasuredGap.rateMinus M inp.Q (req.mid r) (recT.get A).seg.a) * 1 = _
            rw [mul_one]
            have hQx := (hQ_step _ (List.get_mem _ A) x hxA).symm
            simp only [List.get_eq_getElem] at hQx ⊢
            cases b_arm <;>
              simp only [Bool.false_eq_true, ↓reduceIte, MeasuredGap.ratePlus,
                MeasuredGap.rateMinus, hQx]
          rw [setIntegral_congr_fun momInp.measurableSet_chartSet hcongr, hchartSet_eq]
        rw [hI1, hI2] at hraw
        have hacc_eq : e_opt * st.unit j_rd = req.acc j_rd := by
          dsimp [e_opt, req, MeasuredGap.optReqOf]; ring
        rwa [hacc_eq] at hraw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have hT_req : (MeasuredGap.optReqOf inp st).T = st.T := rfl
      have hQ_req : (MeasuredGap.optReqOf inp st).Q = inp.Q := rfl
      rw [hT_req, hQ_req]
      rcases hj with rfl | rfl
      · refine ⟨?_, ?_⟩
        · simpa [oo, req, M, recArmP, rchartToMGChart_chartSet, rchartOfColor_toSet] using
            harm_err true false
        · simpa [oo, req, M, recArmM, rchartToMGChart_chartSet, rchartOfColor_toSet] using
            harm_err false false
      · refine ⟨?_, ?_⟩
        · simpa [oo, req, M, recArmP, rchartToMGChart_chartSet, rchartOfColor_toSet] using
            harm_err true true
        · simpa [oo, req, M, recArmM, rchartToMGChart_chartSet, rchartOfColor_toSet] using
            harm_err false true

/-! ### 2.3 Concrete Fixed-Holding Allocation (`concreteB3Alloc`) -/

/-- Extend a permutation on active buyers/titles by `M` outside `act`. -/
private noncomputable def extendActMatching {k : ℕ} (act : Finset (Fin k)) (M : Fin k ≃ Fin k)
    (M'Act : { i : Fin k // i ∈ act } ≃ { l : Fin k // M.symm l ∈ act }) : Fin k ≃ Fin k where
  toFun i := if hi : i ∈ act then (M'Act ⟨i, hi⟩).1 else M i
  invFun l := if hl : M.symm l ∈ act then (M'Act.symm ⟨l, hl⟩).1 else M.symm l
  left_inv i := by
    dsimp only
    by_cases hi : i ∈ act
    · simp only [hi, ↓reduceDIte, (M'Act ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
  right_inv l := by
    dsimp only
    by_cases hl : M.symm l ∈ act
    · simp only [hl, ↓reduceDIte, (M'Act.symm ⟨l, hl⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hl, ↓reduceDIte, Equiv.apply_symm_apply]

/-- Concrete `RWTree` procedure for Section B.3 fixed-holding allocation via
`PriceGrid.accurateAllocation` restricted to `req.act`. -/
noncomputable def concreteB3Alloc {k : ℕ} (req : MeasuredGap.B1Req k)
    (recBank : PriceGrid.RChart (Fin k)) : RWTree k (MeasuredGap.B1Out k) :=
  let ActBuyer := { i : Fin k // i ∈ req.act }
  let ActTitle := { l : Fin k // req.M.symm l ∈ req.act }
  let rd : ActBuyer → Fin k := Subtype.val
  let GAct : BipOpenGraph ActBuyer ActTitle :=
    ⟨Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ req.G.edges)⟩
  let MAct : ActBuyer ≃ ActTitle :=
    { toFun := fun i => ⟨req.M i.1, by simp [i.2]⟩
      invFun := fun l => ⟨req.M.symm l.1, l.2⟩
      left_inv := fun i => Subtype.ext (req.M.symm_apply_apply i.1)
      right_inv := fun l => Subtype.ext (req.M.apply_symm_apply l.1) }
  let AAct : ActBuyer → ActTitle → ℝ := fun i l => req.A i.1 l.1
  let bankAct : PriceGrid.RChart ActBuyer :=
    recBank.map (fun s => ⟨s.seg, fun i => s.rv i.1⟩)
  (PriceGrid.accurateAllocation rd GAct AAct k req.b bankAct MAct).map fun pOut =>
    { grant := fun l =>
        if hl : req.M.symm l ∈ req.act then
          (pOut.1 ⟨l, hl⟩).map (fun s => pgSegToMGSeg s.seg)
        else []
      M' := extendActMatching req.act req.M pOut.2
      val := fun i l =>
        if hi : i ∈ req.act then
          if hl : req.M.symm l ∈ req.act then
            PriceGrid.RChart.rval (pOut.1 ⟨l, hl⟩) ⟨i, hi⟩
          else 0
        else 0 }

lemma concreteB3Alloc_spec {k : ℕ} {V : Fin k → CakeValuation}
    {req : MeasuredGap.B1Req k} (hpre : MeasuredGap.B1Pre V req)
    (hnull_out : ∀ i, i ∉ req.act → (V i).val (MeasuredGap.chartSet req.bank) = 0)
    {recBank : PriceGrid.RChart (Fin k)} (hrec : PriceGrid.RChart.OK V id recBank)
    (hbank_eq : rchartToMGChart recBank = req.bank) :
    RWTree.Spec V (MeasuredGap.B1Post V req) (PriceGrid.b1Budget k req.b)
      (concreteB3Alloc req recBank) := by
  rcases hpre with ⟨_hk2, hb_pos, _hvalidB, hact_ne, hpos_act, hM_open, hedge_act, hshort⟩
  let ActBuyer := { i : Fin k // i ∈ req.act }
  let ActTitle := { l : Fin k // req.M.symm l ∈ req.act }
  let rd : ActBuyer → Fin k := Subtype.val
  let GAct : BipOpenGraph ActBuyer ActTitle :=
    ⟨Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ req.G.edges)⟩
  let MAct : ActBuyer ≃ ActTitle :=
    { toFun := fun i => ⟨req.M i.1, by simp [i.2]⟩
      invFun := fun l => ⟨req.M.symm l.1, l.2⟩
      left_inv := fun i => Subtype.ext (req.M.symm_apply_apply i.1)
      right_inv := fun l => Subtype.ext (req.M.apply_symm_apply l.1) }
  let AAct : ActBuyer → ActTitle → ℝ := fun i l => req.A i.1 l.1
  let bankAct : PriceGrid.RChart ActBuyer :=
    recBank.map (fun s => ⟨s.seg, fun i => s.rv i.1⟩)
  have hbank_set : PriceGrid.RChart.toSet bankAct = MeasuredGap.chartSet req.bank := by
    rw [← hbank_eq, rchartToMGChart_chartSet]
    ext x
    simp [bankAct, PriceGrid.RChart.toSet]
  have hcard : Fintype.card ActBuyer ≤ k := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (by simp)
  have hbank_ok : PriceGrid.RChart.OK V rd bankAct := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      exact hrec.valid t ht
    · rw [List.pairwise_map]
      exact hrec.disj
    · intro s hs i
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      exact hrec.recd t ht i.1
  have hpos' : ∀ i : ActBuyer, 0 < (V (rd i)).val (PriceGrid.RChart.toSet bankAct) := by
    intro i
    rw [hbank_set]
    exact hpos_act i.1 i.2
  have hM' : GAct.IsPerfectMatching MAct := by
    intro i
    simp only [GAct, Finset.mem_filter, Finset.mem_univ, true_and, MAct]
    exact hM_open i.1 i.2
  have hshort' : ∀ i : ActBuyer,
      GAct.rowShortfall AAct MAct i ≤
        3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * (V (rd i)).val (PriceGrid.RChart.toSet bankAct) := by
    intro i
    rw [hbank_set, inv_pow]
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun l hl => ?_
      have hedge : (i.1, l.1) ∈ req.G.edges := by
        have := GAct.mem_neighbors.mp hl
        simpa [GAct] using this
      exact (req.G.sub_le_rowShortfall req.A req.M hedge).trans (hshort i.1 i.2)
    · have h1 : 0 ≤ ((1000 * (k : ℝ)) ^ 8)⁻¹ := by positivity
      have h2 : 0 ≤ (V (rd i)).val (MeasuredGap.chartSet req.bank) := (V (rd i)).val_nonneg _
      positivity
  have hb1 := PriceGrid.lemma_B_1_spec rd GAct AAct k req.b bankAct MAct
    hb_pos hcard hbank_ok hpos' hM' hshort'
  unfold concreteB3Alloc
  dsimp only [RWTree.map]
  refine (hb1.bind (q₂ := 0) fun pOut hpost => .pure ?_).mono_budget
    (Nat.add_zero _).le
  let grantAct := pOut.1
  let M'Act := pOut.2
  rcases hpost with ⟨⟨hgr_ok, hgr_disj, hgr_cov, hM'_pm, hgr_short⟩, hgr_gain⟩
  have hact_type_ne : Nonempty ActBuyer := ⟨⟨hact_ne.choose, hact_ne.choose_spec⟩⟩
  have hcov_act := hgr_cov hact_type_ne
  have hgrant_set : ∀ l : Fin k,
      MeasuredGap.chartSet
        (if hl : req.M.symm l ∈ req.act then
          (grantAct ⟨l, hl⟩).map (fun s => pgSegToMGSeg s.seg)
         else []) =
      if hl : req.M.symm l ∈ req.act then PriceGrid.RChart.toSet (grantAct ⟨l, hl⟩) else ∅ := by
    intro l
    split_ifs with hl
    · induction (grantAct ⟨l, hl⟩) with
      | nil => simp
      | cons s C ih => simp [ih]
    · simp
  have hgrant_sub_bank : ∀ l : Fin k,
      (if hl : req.M.symm l ∈ req.act then PriceGrid.RChart.toSet (grantAct ⟨l, hl⟩) else ∅) ⊆
        MeasuredGap.chartSet req.bank := by
    intro l
    split_ifs with hl
    · rw [← hbank_set, ← hcov_act]
      exact subset_iUnion (fun t : ActTitle => PriceGrid.RChart.toSet (grantAct t)) ⟨l, hl⟩
    · exact Set.empty_subset _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ChartValid`
    intro l
    dsimp only
    split_ifs with hl
    · refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        exact (hgr_ok ⟨l, hl⟩).1.valid t ht
      · rw [List.pairwise_map]
        exact (hgr_ok ⟨l, hl⟩).1.disj
    · exact MeasuredGap.chartValid_nil
  · -- Disjointness
    intro l₁ l₂ hne
    dsimp only
    rw [hgrant_set l₁, hgrant_set l₂]
    split_ifs with h1 h2
    · exact hgr_disj (fun heq => hne (congrArg Subtype.val heq))
    · simp
    · simp
    · simp
  · -- Covering `chartSet req.bank`
    rw [← hbank_set, ← hcov_act]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨l, hx⟩
      rw [hgrant_set l] at hx
      split_ifs at hx with hl
      · exact ⟨⟨l, hl⟩, hx⟩
      · exact hx.elim
    · rintro ⟨⟨l, hl⟩, hx⟩
      refine ⟨l, ?_⟩
      rw [hgrant_set l, dite_eq_left hl]
      exact hx
  · -- Inactive titles get `[]`
    intro l hl
    dsimp only
    rw [dite_eq_right hl]
  · -- Inactive buyers fixed by `M'`
    intro i hi
    dsimp [extendActMatching]
    rw [dite_eq_right hi]
  · -- Active buyers stay on open edges
    intro i hi
    dsimp [extendActMatching]
    rw [dite_eq_left hi]
    have hpm_i := hM'_pm ⟨i, hi⟩
    simpa [GAct] using hpm_i
  · -- Exact `val i l` for all `i, l` (using `hnull_out` for `i ∉ req.act`)
    intro i l
    dsimp only
    rw [hgrant_set l]
    by_cases hi : i ∈ req.act
    · rw [dite_eq_left hi]
      split_ifs with hl
      · exact ((hgr_ok ⟨l, hl⟩).1.val_eq ⟨i, hi⟩).symm
      · simp
    · rw [dite_eq_right hi]
      have hsub := hgrant_sub_bank l
      have hle := ((V i).val_mono hsub).trans_eq (hnull_out i hi)
      exact (le_antisymm hle ((V i).val_nonneg _)).symm
  · -- Open row shortfall bound for `i ∈ req.act`
    intro i hi
    dsimp only
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun l hl => ?_
      have hedge : (i, l) ∈ req.G.edges := req.G.mem_neighbors.mp hl
      have hl_act : req.M.symm l ∈ req.act := hedge_act i hi l hedge
      have hedge_act' : ((⟨i, hi⟩ : ActBuyer), (⟨l, hl_act⟩ : ActTitle)) ∈ GAct.edges := by
        simpa [GAct] using hedge
      have hsh := hgr_short ⟨i, hi⟩ ⟨l, hl_act⟩ hedge_act'
      dsimp [AAct, rd] at hsh
      rw [hbank_set] at hsh
      have hM'_eq : extendActMatching req.act req.M pOut.2 i = (pOut.2 ⟨i, hi⟩).1 := by
        dsimp [extendActMatching]; rw [dite_eq_left hi]
      have hM'_act : req.M.symm (extendActMatching req.act req.M pOut.2 i) ∈ req.act := by
        rw [hM'_eq]; exact (pOut.2 ⟨i, hi⟩).2
      have hval_l :
          (if hi' : i ∈ req.act then
            if hl' : req.M.symm l ∈ req.act then
              PriceGrid.RChart.rval (pOut.1 ⟨l, hl'⟩) ⟨i, hi'⟩
            else 0
           else 0) =
          (V i).val (PriceGrid.RChart.toSet (pOut.1 ⟨l, hl_act⟩)) := by
        rw [dite_eq_left hi, dite_eq_left hl_act, ((hgr_ok ⟨l, hl_act⟩).1.val_eq ⟨i, hi⟩)]
      have hval_Mi :
          (if hi' : i ∈ req.act then
            if hl' : req.M.symm (extendActMatching req.act req.M pOut.2 i) ∈ req.act then
              PriceGrid.RChart.rval
                (pOut.1 ⟨extendActMatching req.act req.M pOut.2 i, hl'⟩) ⟨i, hi'⟩
            else 0
           else 0) =
          (V i).val (PriceGrid.RChart.toSet (pOut.1 (pOut.2 ⟨i, hi⟩))) := by
        rw [dite_eq_left hi, dite_eq_left hM'_act]
        have hsub_eq :
            (⟨extendActMatching req.act req.M pOut.2 i, hM'_act⟩ : ActTitle) = pOut.2 ⟨i, hi⟩ :=
          Subtype.ext hM'_eq
        rw [hsub_eq, ((hgr_ok (pOut.2 ⟨i, hi⟩)).1.val_eq ⟨i, hi⟩)]
      dsimp only
      rw [hval_l, hval_Mi, hM'_eq]
      linarith
    · have h1 : 0 ≤ (k : ℝ) ^ (-req.b) :=
        Real.rpow_nonneg (Nat.cast_nonneg k) _
      exact mul_nonneg h1 ((V i).val_nonneg _)
  · -- Holder gain bound for `i ∈ req.act`
    intro i hi
    dsimp only
    have hg := hgr_gain ⟨i, hi⟩
    dsimp [AAct, MAct, rd] at hg
    rw [hbank_set] at hg
    have hM'_eq : extendActMatching req.act req.M pOut.2 i = (pOut.2 ⟨i, hi⟩).1 := by
      dsimp [extendActMatching]; rw [dite_eq_left hi]
    have hM'_act : req.M.symm (extendActMatching req.act req.M pOut.2 i) ∈ req.act := by
      rw [hM'_eq]; exact (pOut.2 ⟨i, hi⟩).2
    rw [dite_eq_left hi, dite_eq_left hM'_act]
    have hsub_eq :
        (⟨extendActMatching req.act req.M pOut.2 i, hM'_act⟩ : ActTitle) = pOut.2 ⟨i, hi⟩ :=
      Subtype.ext hM'_eq
    rw [hsub_eq, ← (hgr_ok (pOut.2 ⟨i, hi⟩)).1.val_eq ⟨i, hi⟩, hM'_eq]
    exact hg

/-! ### 2.4 Composed Unconditional Section B.3 Tree (`concreteB3Tree`) -/

/-- One round of unconditional Section B.3 on recorded reserves `(recZ, recT, recR, recL)`. -/
noncomputable def concreteB3Round {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k)
    (recZ recT recR recL : PriceGrid.RChart (Fin k)) :
    RWTree k (MeasuredGap.B3St k × PriceGrid.RChart (Fin k) × PriceGrid.RChart (Fin k)) :=
  (concreteB3Opt inp st recT).bind fun (oo, recArmP, recArmM) =>
    let recBank := if (MeasuredGap.optReqOf inp st).M = 0 then recL ++ recT else recL
    (concreteB3Alloc (MeasuredGap.b1ReqOf inp st oo) recBank).map fun out =>
      let recUnchosen : Fin (MeasuredGap.optReqOf inp st).M → PriceGrid.RChart (Fin k) := fun r =>
        if MeasuredGap.choosesPlus out.M' (MeasuredGap.ttlOf inp st) oo.valP oo.valM r then
          recArmM r
        else recArmP r
      let recZ' := recZ ++ (List.finRange (MeasuredGap.optReqOf inp st).M).flatMap recUnchosen
      (MeasuredGap.afterRound inp st oo out, recZ', recR)

/-- Allocate `Z` using `concreteB3Alloc` on `recZ`. -/
noncomputable def concreteB3ZStep {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k) (recZ : PriceGrid.RChart (Fin k)) :
    RWTree k (Fin k → MeasuredGap.Chart) :=
  let PZ := inp.pos.filter (fun i => 0 < st.valZ i)
  if PZ.Nonempty then
    (concreteB3Alloc (MeasuredGap.zReq inp st PZ) recZ).map fun out =>
      fun l => out.grant (out.M' (st.M.symm l))
  else
    .pure (fun l => if MeasuredGap.zDefault inp st = some l then st.Z else [])

/-- Finish unconditional Section B.3: allocate `Z` and divide `S = R` proportionally. -/
noncomputable def concreteB3Finish {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k) (recZ : PriceGrid.RChart (Fin k)) :
    RWTree k (MeasuredGap.B3Out k) :=
  (concreteB3ZStep inp st recZ).bind fun zg =>
    (MeasuredGap.propDivAux (MeasuredGap.srt inp.pos).length (MeasuredGap.srt inp.pos)
      st.R st.valRsegs).map fun shares =>
      MeasuredGap.finalOut inp st zg shares

/-- Later rounds of unconditional Section B.3 while some title remains mixed. -/
noncomputable def concreteB3Loop {k : ℕ} (inp : MeasuredGap.B3Input k) :
    ℕ → MeasuredGap.B3St k → PriceGrid.RChart (Fin k) → PriceGrid.RChart (Fin k) →
      RWTree k (MeasuredGap.B3Out k)
  | 0, st, recZ, _ => concreteB3Finish inp st recZ
  | fuel + 1, st, recZ, recR =>
      if MeasuredGap.AnyMixed inp st then
        (concreteB3Res (MeasuredGap.laterReq inp st) recR).bind fun (res, recT', recR', recL') =>
          (concreteB3Round inp (MeasuredGap.withReserves st res st.valR)
            recZ recT' recR' recL').bind fun (st', recZ', recR'') =>
            concreteB3Loop inp fuel st' recZ' recR''
      else
        concreteB3Finish inp st recZ

/-- Full concrete, unconditional `RWTree` procedure executing Section B.3 on recorded `recU`. -/
noncomputable def concreteB3Tree {k : ℕ} (inp : MeasuredGap.B3Input k)
    (recU : PriceGrid.RChart (Fin k)) : RWTree k (MeasuredGap.B3Out k) :=
  (concreteB3Res (MeasuredGap.prepReq inp) recU).bind fun (res, recT, recR, recL) =>
    (concreteB3Round inp
      (MeasuredGap.withReserves (MeasuredGap.initSt inp) res
        (fun i => MeasuredGap.lamR inp.rstar * inp.valU i))
      [] recT recR recL).bind fun (st1, recZ1, recR1) =>
      concreteB3Loop inp (4 * Nat.log 2 k + 4) st1 recZ1 recR1

lemma concreteB3Round_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {st : MeasuredGap.B3St k} (hB : MeasuredGap.InvB V inp st)
    {recZ recT recR recL : PriceGrid.RChart (Fin k)}
    (hokZ : PriceGrid.RChart.OK V id recZ) (hZ_eq : rchartToMGChart recZ = st.Z)
    (hokT : PriceGrid.RChart.OK V id recT) (hT_eq : rchartToMGChart recT = st.T)
    (_hokR : PriceGrid.RChart.OK V id recR) (hR_eq : rchartToMGChart recR = st.R)
    (hokL : PriceGrid.RChart.OK V id recL) (hL_eq : rchartToMGChart recL = st.L)
    (hQ_T : ∀ r ∈ recT, StepConstOn inp.Q r.seg)
    (u : ℕ) :
    MeasuredGap.SpecQ V
      (fun (st', recZ', recR') u' =>
        MeasuredGap.InvA V inp st' ∧
        st'.rounds = st.rounds + 1 ∧
        st'.trip = st.trip + (MeasuredGap.optReqOf inp st).M ∧
        PriceGrid.RChart.OK V id recZ' ∧ rchartToMGChart recZ' = st'.Z ∧
        recR' = recR ∧ rchartToMGChart recR' = st'.R ∧
        u' ≤ u + b3COpt k inp.Γ * k * ((MeasuredGap.optReqOf inp st).M + 1) +
          PriceGrid.b1Budget k (MeasuredGap.bL inp))
      u (concreteB3Round inp st recZ recT recR recL) := by
  unfold concreteB3Round
  refine (MeasuredGap.SpecQ.of_spec (concreteB3Opt_spec hyp hB hokT hT_eq hQ_T) u).bind
    fun ⟨oo, recArmP, recArmM⟩ u1 ⟨⟨hopt, hokP, hokM⟩, hu1⟩ => ?_
  set recBank := if (MeasuredGap.optReqOf inp st).M = 0 then recL ++ recT else recL
  have hdisjLT : Disjoint (PriceGrid.RChart.toSet recL) (PriceGrid.RChart.toSet recT) := by
    rw [← rchartToMGChart_chartSet, ← rchartToMGChart_chartSet, hL_eq, hT_eq]
    exact hB.common.phys.2.1 (.inr 3) (.inr 1) (by simp)
  have hokBank : PriceGrid.RChart.OK V id recBank := by
    dsimp [recBank]
    split_ifs
    · exact hokL.append hokT hdisjLT
    · exact hokL
  have hBank_eq : rchartToMGChart recBank = (MeasuredGap.b1ReqOf inp st oo).bank := by
    dsimp [recBank, MeasuredGap.b1ReqOf]
    split_ifs
    · rw [rchartToMGChart_append, hL_eq, hT_eq]
    · exact hL_eq
  have hnull_bank : ∀ i, i ∉ (MeasuredGap.b1ReqOf inp st oo).act →
      (V i).val (MeasuredGap.chartSet (MeasuredGap.b1ReqOf inp st oo).bank) = 0 := by
    intro i hi
    dsimp [MeasuredGap.b1ReqOf] at hi
    have hU0 : (V i).val (MeasuredGap.chartSet inp.U) = 0 :=
      le_antisymm (not_lt.mp (fun h => hi ((hyp.pos_iff i).mpr h))) ((V i).val_nonneg _)
    have hsub : MeasuredGap.chartSet (MeasuredGap.b1ReqOf inp st oo).bank ⊆
        MeasuredGap.chartSet inp.U := by
      have h1 : MeasuredGap.chartSet (MeasuredGap.b1ReqOf inp st oo).bank ⊆
          MeasuredGap.chartSet st.T ∪ MeasuredGap.chartSet st.L := by
        rw [← MeasuredGap.topt_union_bank oo]; exact subset_union_right
      exact h1.trans (union_subset (hB.common.phys.isPart.subset (.inr 1))
        (hB.common.phys.isPart.subset (.inr 3)))
    exact le_antisymm (((V i).val_mono hsub).trans_eq hU0) ((V i).val_nonneg _)
  have hb1_spec := concreteB3Alloc_spec (MeasuredGap.b1_pre hyp hB hopt)
    hnull_bank hokBank hBank_eq
  dsimp only [RWTree.map]
  refine (MeasuredGap.SpecQ.of_spec hb1_spec u1).bind fun out u2 ⟨hb1, hu2⟩ => .pure ?_
  set recUnchosen : Fin (MeasuredGap.optReqOf inp st).M → PriceGrid.RChart (Fin k) := fun r =>
    if MeasuredGap.choosesPlus out.M' (MeasuredGap.ttlOf inp st) oo.valP oo.valM r then
      recArmM r
    else recArmP r
  have hok_unch : ∀ r, PriceGrid.RChart.OK V id (recUnchosen r) ∧
      rchartToMGChart (recUnchosen r) = MeasuredGap.unchosenChart inp st oo out r := by
    intro r
    dsimp [recUnchosen, MeasuredGap.unchosenChart]
    split_ifs
    · exact hokM r
    · exact hokP r
  have hpo := MeasuredGap.opt_part hopt
  -- Prove `OK` of `(List.finRange M).flatMap recUnchosen`
  have hok_flat : ∀ (xs : List (Fin (MeasuredGap.optReqOf inp st).M)), xs.Nodup →
      PriceGrid.RChart.OK V id (xs.flatMap recUnchosen) ∧
      rchartToMGChart (xs.flatMap recUnchosen) =
        xs.flatMap (MeasuredGap.unchosenChart inp st oo out) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨PriceGrid.RChart.ok_nil, rfl⟩
    | cons r rs ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd_rs⟩
        obtain ⟨hok_rs, heq_rs⟩ := ih hnd_rs
        rw [List.flatMap_cons, List.flatMap_cons]
        refine ⟨(hok_unch r).1.append hok_rs ?_, ?_⟩
        · rw [← rchartToMGChart_chartSet, ← rchartToMGChart_chartSet,
            (hok_unch r).2, heq_rs, MeasuredGap.chartSet_flatMap,
            Set.disjoint_iUnion₂_right]
          intro r' hr'
          have hne : r ≠ r' := fun h => hr_not (h ▸ hr')
          rw [← MeasuredGap.armFam_unchosen, ← MeasuredGap.armFam_unchosen]
          exact hpo.2.1 _ _ (fun he => hne (congrArg Prod.fst he))
        · rw [rchartToMGChart_append, (hok_unch r).2, heq_rs]
  obtain ⟨hok_fl, heq_fl⟩ := hok_flat _ (List.nodup_finRange _)
  have hdisj_Z_fl : Disjoint (PriceGrid.RChart.toSet recZ)
      (PriceGrid.RChart.toSet ((List.finRange _).flatMap recUnchosen)) := by
    rw [← rchartToMGChart_chartSet, ← rchartToMGChart_chartSet, hZ_eq, heq_fl]
    have hsubT : MeasuredGap.chartSet
        ((List.finRange (MeasuredGap.optReqOf inp st).M).flatMap
          (MeasuredGap.unchosenChart inp st oo out)) ⊆
        MeasuredGap.chartSet st.T := by
      rw [MeasuredGap.chartSet_flatMap]
      refine iUnion₂_subset fun r _ => ?_
      rw [← MeasuredGap.armFam_unchosen]
      have h1 := hpo.isPart.subset (r, !decide (MeasuredGap.choosesPlus out.M'
        (MeasuredGap.ttlOf inp st) oo.valP oo.valM r))
      refine h1.trans ?_
      unfold MeasuredGap.Topt; split_ifs <;> simp
    exact (hB.common.phys.2.1 (.inr 0) (.inr 1) (by simp)).mono_right hsubT
  refine ⟨MeasuredGap.afterRound_invA hyp hB hopt hb1, rfl, rfl,
    hokZ.append hok_fl hdisj_Z_fl, ?_, rfl, hR_eq, ?_⟩
  · dsimp [MeasuredGap.afterRound]
    rw [rchartToMGChart_append, hZ_eq, heq_fl]
  · dsimp [MeasuredGap.b1ReqOf] at hu2
    omega

lemma concreteB3ZStep_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {st : MeasuredGap.B3St k} (hA : MeasuredGap.InvA V inp st)
    {recZ : PriceGrid.RChart (Fin k)} (hokZ : PriceGrid.RChart.OK V id recZ)
    (hZ_eq : rchartToMGChart recZ = st.Z) (u : ℕ) :
    MeasuredGap.SpecQ V
      (fun zg u' =>
        MeasuredGap.ZFacts V inp st zg ∧
        u' ≤ u + PriceGrid.b1Budget k (MeasuredGap.bZ inp st.rounds))
      u (concreteB3ZStep inp st recZ) := by
  have hC := hA.common
  unfold concreteB3ZStep
  dsimp only
  split_ifs with hPZ
  · have hnull_Z : ∀ i, i ∉ inp.pos.filter (fun i => 0 < st.valZ i) →
        (V i).val (MeasuredGap.chartSet (MeasuredGap.zReq inp st
          (inp.pos.filter (fun i => 0 < st.valZ i))).bank) = 0 := by
      intro i hi
      dsimp [MeasuredGap.zReq]
      by_cases hipos : i ∈ inp.pos
      · have hnot : ¬ 0 < st.valZ i := fun h => hi (Finset.mem_filter.mpr ⟨hipos, h⟩)
        rw [hC.valZ] at hnot
        exact le_antisymm (not_lt.mp hnot) ((V i).val_nonneg _)
      · have hU0 : (V i).val (MeasuredGap.chartSet inp.U) = 0 :=
          le_antisymm (not_lt.mp (fun h => hipos ((hyp.pos_iff i).mpr h))) ((V i).val_nonneg _)
        exact le_antisymm (((V i).val_mono (hC.phys.isPart.subset (.inr 0))).trans_eq hU0)
          ((V i).val_nonneg _)
    have hz_spec := concreteB3Alloc_spec (MeasuredGap.z_pre hyp hA hPZ) hnull_Z hokZ hZ_eq
    dsimp only [RWTree.map]
    refine (MeasuredGap.SpecQ.of_spec hz_spec u).bind fun out u' ⟨hb, hu'⟩ => .pure ⟨⟨?_, ?_, ?_⟩, hu'⟩
    · have hpart := hb.1
      simp only [MeasuredGap.zReq] at hpart
      let σ : Fin k ≃ Fin k := st.M.symm.trans out.M'
      refine ⟨fun l => hpart.1 _, fun l l' hne => hpart.2.1 _ _ (fun h => hne (σ.injective h)), ?_⟩
      rw [← hpart.2.2]
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨_, hx⟩ => ⟨_, hx⟩, fun ⟨l', hx⟩ =>
        ⟨σ.symm l', by show x ∈ MeasuredGap.chartSet (out.grant (σ (σ.symm l')));
                       rw [Equiv.apply_symm_apply]; exact hx⟩⟩
    · intro f hf
      have hj : st.M.symm f ∉ inp.pos.filter (fun i => 0 < st.valZ i) := fun h =>
        hf ((MeasuredGap.symm_mem_pos_iff hC f).mp (Finset.mem_filter.mp h).1)
      have hM' : out.M' (st.M.symm f) = f := by
        rw [hb.2.2.1 _ hj]; simp [MeasuredGap.zReq]
      show out.grant (out.M' (st.M.symm f)) = []
      rw [hM']
      exact hb.2.1 f (by simpa [MeasuredGap.zReq] using hj)
    · intro i hi l
      by_cases hiZ : i ∈ inp.pos.filter (fun i => 0 < st.valZ i)
      · have hacc := MeasuredGap.z_accuracy_units hyp hA hi
        have hsf := hb.2.2.2.2.2.1 i hiZ
        simp only [MeasuredGap.zReq] at hsf
        show (V i).val (MeasuredGap.chartSet (out.grant (out.M' (st.M.symm l)))) ≤
          (V i).val (MeasuredGap.chartSet (out.grant (out.M' (st.M.symm (st.M i))))) + _
        rw [Equiv.symm_apply_apply]
        by_cases hjZ : st.M.symm l ∈ inp.pos.filter (fun i => 0 < st.valZ i)
        · have hedge := hb.2.2.2.1 _ hjZ
          simp only [MeasuredGap.zReq, MeasuredGap.zGraph] at hedge
          obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hedge
          have hp2 := (Finset.mem_product.mp hp).2
          have hopen : (i, out.M' (st.M.symm l)) ∈ (MeasuredGap.zGraph st (inp.pos.filter
              (fun i => 0 < st.valZ i))).edges := by
            refine Finset.mem_image.mpr ⟨(i, p.2), Finset.mem_product.mpr ⟨hiZ, hp2⟩, ?_⟩
            show (i, st.M p.2) = (i, out.M' (st.M.symm l))
            rw [show st.M p.2 = out.M' (st.M.symm l) from congrArg Prod.snd hpe]
          have h1 := BipOpenGraph.sub_le_rowShortfall
            (fun i' l' => (0 : ℝ) + out.val i' l') out.M' hopen
          simp only [zero_add] at h1 hsf
          rw [hb.2.2.2.2.1, hb.2.2.2.2.1] at h1
          linarith
        · have hM' : out.M' (st.M.symm l) = l := by
            rw [hb.2.2.1 _ hjZ]; simp [MeasuredGap.zReq]
          rw [hM', hb.2.1 l (by simpa [MeasuredGap.zReq] using hjZ)]
          simp only [MeasuredGap.chartSet_nil, CakeValuation.val_empty]
          have := (V i).val_nonneg (MeasuredGap.chartSet (out.grant (out.M' i)))
          have := (V i).val_nonneg (MeasuredGap.chartSet st.R)
          have := hyp.adm.e_pos
          positivity
      · have hZ0 : (V i).val (MeasuredGap.chartSet st.Z) = 0 := by
          have h1 : ¬ 0 < st.valZ i := fun h => hiZ (Finset.mem_filter.mpr ⟨hi, h⟩)
          rw [hC.valZ] at h1
          exact le_antisymm (not_lt.mp h1) ((V i).val_nonneg _)
        have hsub : ∀ l', MeasuredGap.chartSet (out.grant l') ⊆ MeasuredGap.chartSet st.Z :=
          fun l' => by have := hb.1.isPart.subset l'; simpa [MeasuredGap.zReq] using this
        have h1 := (V i).val_mono (hsub (out.M' (st.M.symm l)))
        have h2 := (V i).val_nonneg
          (MeasuredGap.chartSet (out.grant (out.M' (st.M.symm (st.M i)))))
        have h3 := mul_nonneg hyp.adm.e_pos.le ((V i).val_nonneg (MeasuredGap.chartSet st.R))
        linarith
  · have hnull : ∀ i ∈ inp.pos, (V i).val (MeasuredGap.chartSet st.Z) = 0 := by
      intro i hi
      have h1 : ¬ 0 < st.valZ i := fun h => hPZ ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      rw [hC.valZ] at h1
      exact le_antisymm (not_lt.mp h1) ((V i).val_nonneg _)
    have hdef : MeasuredGap.zDefault inp st = some (st.M (inp.pos.min' hyp.pos_ne)) := by
      simp [MeasuredGap.zDefault, hyp.pos_ne]
    refine .pure ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, Nat.le_add_right _ _⟩
    · intro l; dsimp only; split_ifs
      · exact hC.phys.1 (.inr 0)
      · exact MeasuredGap.chartValid_nil
    · intro l l' hne
      dsimp only
      split_ifs with h1 h2
      · rw [h1] at h2; exact absurd (Option.some.inj h2) hne
      · simp
      · simp
      · simp
    · ext x; simp only [mem_iUnion]
      constructor
      · rintro ⟨l, hx⟩
        split_ifs at hx
        · exact hx
        · simp at hx
      · intro hx
        refine ⟨st.M (inp.pos.min' hyp.pos_ne), ?_⟩
        simp only [hdef, ite_true]; exact hx
    · intro f hf
      dsimp only
      rw [hdef]
      have hne : st.M (inp.pos.min' hyp.pos_ne) ≠ f := by
        intro h
        apply hf
        rw [← MeasuredGap.symm_mem_pos_iff hC f, ← h, Equiv.symm_apply_apply]
        exact Finset.min'_mem _ _
      simp [hne]
    · intro i hi l
      have hsub : ∀ l', MeasuredGap.chartSet
          (if MeasuredGap.zDefault inp st = some l' then st.Z else []) ⊆
          MeasuredGap.chartSet st.Z := fun l' => by split_ifs <;> simp
      have h1 := (V i).val_mono (hsub l)
      have h2 := (V i).val_nonneg
        (MeasuredGap.chartSet (if MeasuredGap.zDefault inp st = some (st.M i) then st.Z else []))
      have h3 := mul_nonneg hyp.adm.e_pos.le ((V i).val_nonneg (MeasuredGap.chartSet st.R))
      rw [hnull i hi] at h1
      linarith

lemma concreteB3Finish_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {st : MeasuredGap.B3St k} (hA : MeasuredGap.InvA V inp st)
    (hnm : ¬ MeasuredGap.AnyMixed inp st)
    {recZ : PriceGrid.RChart (Fin k)} (hokZ : PriceGrid.RChart.OK V id recZ)
    (hZ_eq : rchartToMGChart recZ = st.Z) (u : ℕ)
    (hu : u ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
      (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0 +
      st.rounds * PriceGrid.b1Budget k (MeasuredGap.bL inp) +
      b3COpt k inp.Γ * k * (st.trip + st.rounds)) :
    MeasuredGap.SpecQ V
      (MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
        (PriceGrid.b1Budget k))
      u (concreteB3Finish inp st recZ) := by
  unfold concreteB3Finish
  refine (concreteB3ZStep_specQ hyp hA hokZ hZ_eq u).bind fun zg u1 h1 => ?_
  have hR : MeasuredGap.ChartValid st.R := hA.common.phys.1 (.inr 2)
  have hne : MeasuredGap.srt inp.pos ≠ [] := by
    intro h
    have h1' := MeasuredGap.length_srt inp.pos
    rw [h, List.length_nil] at h1'
    have h2' := Finset.card_pos.mpr hyp.pos_ne
    omega
  have hspec := MeasuredGap.propDivAux_spec V (MeasuredGap.srt inp.pos).length
    (MeasuredGap.srt inp.pos) st.R st.valRsegs
    (fun i => (V i).val (MeasuredGap.chartSet st.R) / (MeasuredGap.srt inp.pos).length)
    le_rfl (MeasuredGap.srt_nodup _) hne hR
    (fun i _ => hA.valRsegs i)
    (fun i _ => by
      have hpos : (0 : ℝ) < (MeasuredGap.srt inp.pos).length := by
        have := List.length_pos_of_ne_nil hne; exact_mod_cast this
      rw [mul_div_cancel₀ _ hpos.ne'])
  dsimp only [RWTree.map]
  refine (MeasuredGap.SpecQ.of_spec hspec u1).bind fun shares u2 h2 =>
    .pure (MeasuredGap.finish_post hyp hA hnm h1.1 h2.1 ?_)
  have hlen : (MeasuredGap.srt inp.pos).length ≤ k := by
    rw [MeasuredGap.length_srt]; exact (Finset.card_le_univ _).trans (by simp)
  have : (MeasuredGap.srt inp.pos).length * (MeasuredGap.srt inp.pos).length ≤ k * k :=
    Nat.mul_le_mul hlen hlen
  have := h1.2; have := h2.2
  omega

lemma concreteB3Loop_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp) :
    ∀ (fuel : ℕ) (st : MeasuredGap.B3St k) (recZ recR : PriceGrid.RChart (Fin k)) (u : ℕ),
      MeasuredGap.InvA V inp st →
      PriceGrid.RChart.OK V id recZ → rchartToMGChart recZ = st.Z →
      PriceGrid.RChart.OK V id recR → rchartToMGChart recR = st.R →
      (∀ r ∈ recR, StepConstOn inp.Q r.seg) →
      st.rounds + fuel = 4 * Nat.log 2 k + 5 →
      u ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
        (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0 +
        st.rounds * PriceGrid.b1Budget k (MeasuredGap.bL inp) +
        b3COpt k inp.Γ * k * (st.trip + st.rounds) →
      MeasuredGap.SpecQ V
        (MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
          (PriceGrid.b1Budget k))
        u (concreteB3Loop inp fuel st recZ recR)
  | 0, st, _recZ, _recR, _u, hA, _, _, _, _, _, hr, _ => by
      have := hA.common.rounds_log
      omega
  | fuel + 1, st, recZ, recR, u, hA, hokZ, hZ_eq, hokR, hR_eq, hQ_R, hr, hu => by
      unfold concreteB3Loop
      split_ifs with hmix
      · have hlam1 : MeasuredGap.lamR inp.rstar ≤ (MeasuredGap.laterReq inp st).scale := by
          dsimp [MeasuredGap.laterReq]
          exact hyp.lam_le.trans (by norm_num)
        have hres_spec := concreteB3Res_spec hyp.k_pos (MeasuredGap.later_pre hyp hA.common)
          hokR hR_eq hQ_R (fun _ hl => by simp [MeasuredGap.laterReq] at hl) hyp.rstar_pos hlam1
        refine (MeasuredGap.SpecQ.of_spec hres_spec u).bind
          fun ⟨res, recT', recR', recL'⟩ u1 ⟨⟨hres, hokT', hT'_eq, hokR', hR'_eq, hokL', hL'_eq,
            hQ_T', hQ_R', _, _⟩, hu1⟩ => ?_
        have hB := MeasuredGap.later_invB hyp hA hmix hres
        refine (concreteB3Round_specQ hyp hB hokZ hZ_eq hokT' hT'_eq hokR' hR'_eq
          hokL' hL'_eq hQ_T' u1).bind
          fun ⟨st', recZ', recR''⟩ u2 ⟨hA', hr', ht', hokZ', hZ'_eq, hrecR_eq, hR''_eq, hu2⟩ => ?_
        have hr'' : st'.rounds = st.rounds + 1 := hr'
        have ht'' : st'.trip = st.trip +
            (MeasuredGap.optReqOf inp (MeasuredGap.withReserves st res st.valR)).M := ht'
        refine concreteB3Loop_specQ hyp fuel st' recZ' recR'' u2 hA' hokZ' hZ'_eq
          (hrecR_eq ▸ hokR') hR''_eq (hrecR_eq ▸ hQ_R') (by omega) ?_
        have hu1' : u1 ≤ u + b3CostRes k inp.e inp.rstar 0 := by
          simpa [MeasuredGap.laterReq] using hu1
        have hpos := hA.rounds_pos
        rw [hr'', ht'']
        have e1 : (st.rounds + 1 - 1) * b3CostRes k inp.e inp.rstar 0 =
            (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0 +
              b3CostRes k inp.e inp.rstar 0 := by
          rw [Nat.add_sub_cancel, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        have e2 : (st.rounds + 1) * PriceGrid.b1Budget k (MeasuredGap.bL inp) =
            st.rounds * PriceGrid.b1Budget k (MeasuredGap.bL inp) +
              PriceGrid.b1Budget k (MeasuredGap.bL inp) := by ring
        have e3 : b3COpt k inp.Γ * k *
            (st.trip + (MeasuredGap.optReqOf inp (MeasuredGap.withReserves st res st.valR)).M +
              (st.rounds + 1)) =
            b3COpt k inp.Γ * k * (st.trip + st.rounds) +
              b3COpt k inp.Γ * k *
                ((MeasuredGap.optReqOf inp (MeasuredGap.withReserves st res st.valR)).M + 1) := by
          ring
        omega
      · exact concreteB3Finish_specQ hyp hA hmix hokZ hZ_eq u hu

/-- **Unconditional Section B.3 Path-Counted Specification (`concreteB3Tree_specQ`)**:
Executes Section B.3 on recorded chart `recU` using `roundMomentsGeneral`, `roundMomentsLogFree`,
and `PriceGrid.accurateAllocation` with zero unproved oracle assumptions, establishing
`MeasuredGap.B3Post`. -/
theorem concreteB3Tree_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {recU : PriceGrid.RChart (Fin k)} (hokU : PriceGrid.RChart.OK V id recU)
    (hU_eq : rchartToMGChart recU = inp.U)
    (hQ_U : ∀ r ∈ recU, StepConstOn inp.Q r.seg)
    (href_U : ∀ l ∈ inp.refundTitles, ∀ r ∈ recU, StepConstOn (inp.refund l) r.seg) :
    MeasuredGap.SpecQ V
      (MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
        (PriceGrid.b1Budget k))
      0 (concreteB3Tree inp recU) := by
  unfold concreteB3Tree
  have hres_spec := concreteB3Res_spec hyp.k_pos (MeasuredGap.prep_pre hyp)
    hokU hU_eq hQ_U href_U hyp.rstar_pos (by dsimp [MeasuredGap.prepReq]; exact le_rfl)
  refine (MeasuredGap.SpecQ.of_spec hres_spec 0).bind
    fun ⟨res, recT, recR, recL⟩ u1 ⟨⟨hres, hokT, hT_eq, hokR, hR_eq, hokL, hL_eq,
      hQ_T, hQ_R, _, _⟩, hu1⟩ => ?_
  have hB := MeasuredGap.prep_invB hyp hres
  refine (concreteB3Round_specQ hyp hB PriceGrid.RChart.ok_nil rfl
    hokT hT_eq hokR hR_eq hokL hL_eq hQ_T u1).bind
    fun ⟨st1, recZ1, recR1⟩ u2 ⟨hA1, hr1, ht1, hokZ1, hZ1_eq, hrecR_eq, hR1_eq, hu2⟩ => ?_
  have hr1' : st1.rounds = 1 := by rw [hr1]; rfl
  have ht1' : st1.trip = (MeasuredGap.optReqOf inp
      (MeasuredGap.withReserves (MeasuredGap.initSt inp) res
        (fun i => MeasuredGap.lamR inp.rstar * inp.valU i))).M := by
    rw [ht1]; simp [MeasuredGap.withReserves, MeasuredGap.initSt]
  refine concreteB3Loop_specQ hyp (4 * Nat.log 2 k + 4) st1 recZ1 recR1 u2
    hA1 hokZ1 hZ1_eq (hrecR_eq ▸ hokR) hR1_eq (hrecR_eq ▸ hQ_R) (by omega) ?_
  have hu1' : u1 ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card := by
    simpa [MeasuredGap.prepReq] using hu1
  rw [hr1', ht1']
  simp only [Nat.sub_self, zero_mul, add_zero, one_mul]
  omega

/-! ### 2.5 Standalone Unconditional Section B.3 on `ChartsAndIntervals.Chart` -/

/-- Default admissible tolerance `e` for Section B.3 given `(k, Γ, τnext)`. -/
noncomputable def defaultB3Tol (k : ℕ) (Γ τnext : ℝ) : ℝ :=
  MeasuredGap.rhoR k Γ * ((MeasuredGap.bigN k : ℝ) ^ 20)⁻¹ *
    min Γ (min τnext ((MeasuredGap.bigN k : ℝ) ^ 12)⁻¹) / 16

lemma defaultB3Tol_admissible {k : ℕ} {Γ τnext : ℝ}
    (hk : 1 ≤ k) (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) (hτ : 0 < τnext) :
    MeasuredGap.AdmissibleTol k Γ τnext (defaultB3Tol k Γ τnext) := by
  have hρ := MeasuredGap.rhoR_pos hk hΓ0
  have hN20 := MeasuredGap.inv_pow_bigN_pos hk 20
  have hN12 := MeasuredGap.inv_pow_bigN_pos hk 12
  have hmin : 0 < min Γ (min τnext ((MeasuredGap.bigN k : ℝ) ^ 12)⁻¹) :=
    lt_min hΓ0 (lt_min hτ hN12)
  refine ⟨hk, hΓ0, hΓ1, hτ, by unfold defaultB3Tol; positivity, ?_⟩
  unfold defaultB3Tol
  linarith

/-- Standalone input for unconditional Section B.3 measured-gap division on a recorded
`ChartsAndIntervals.Chart` `U` over `k` participating buyers `buyers : Fin k → Fin n`. -/
structure UnconditionalB3Account (n k : ℕ) where
  buyers : Fin k → Fin n
  U : Chart
  evals : Fin k → List ℝ
  A₀ : Fin k → Fin k → ℝ
  M₀ : Fin k ≃ Fin k
  G₀ : BipOpenGraph (Fin k) (Fin k)
  pos : Finset (Fin k)
  side : Fin k → Bool
  refundTitles : Finset (Fin k)
  refund : Fin k → ℝ → ℝ
  rstar : ℝ
  Q : ℝ → ℝ
  Γ : ℝ
  τnext : ℝ

/-- Output of standalone unconditional Section B.3 measured-gap division on `ChartsAndIntervals.Chart`:
canonical `Chart.Valid` title grant additions `grantAdd` and child banks `Cplus, Cminus`
partitioning `U.toSet`, updated open graph `G` and matching `M`, and round/triple counters. -/
structure UnconditionalB3Output (k : ℕ) where
  G : BipOpenGraph (Fin k) (Fin k)
  M : Fin k ≃ Fin k
  grantAdd : Fin k → Chart
  Cplus : Chart
  Cminus : Chart
  S : Chart
  rounds : ℕ
  trip : ℕ

/-- Convert a recorded `UnconditionalB3Account` chart `(U, evals)` into `PriceGrid.RChart (Fin k)`. -/
noncomputable def accountToRChart {n k : ℕ} (acc : UnconditionalB3Account n k) :
    PriceGrid.RChart (Fin k) :=
  (List.finRange acc.U.segs.length).map fun idx =>
    let s := acc.U.segs.get idx
    ⟨⟨s.a, s.b, s.rc⟩, fun i => (acc.evals i).getD idx.val 0⟩

/-- Canonicalized `MeasuredGap.B3Input k` constructed from `UnconditionalB3Account`. -/
noncomputable def accountToB3Input {n k : ℕ} (acc : UnconditionalB3Account n k) :
    MeasuredGap.B3Input k :=
  let recU := accountToRChart acc
  let segs := recU.map PriceGrid.RSeg.seg
  { U := rchartToMGChart recU
    valU := fun i => PriceGrid.RChart.rval recU i
    A₀ := acc.A₀
    M₀ := acc.M₀
    G₀ := acc.G₀
    pos := acc.pos
    side := acc.side
    refundTitles := acc.refundTitles
    refund := fun l => if l ∈ acc.refundTitles then canonStepFn segs (acc.refund l) else fun _ => 0
    rstar := acc.rstar
    Q := canonStepFn segs acc.Q
    Γ := acc.Γ
    τnext := acc.τnext
    e := defaultB3Tol k acc.Γ acc.τnext }

/-- **Unconditional Section B.3 Measured-Gap Division (`unconditional_b3_division`)**:
Concrete, unconditional `RWTree n` procedure executing Section B.3 on an unspent account
`acc : UnconditionalB3Account n k` and returning canonical `ChartsAndIntervals.Chart` pieces. -/
noncomputable def unconditional_b3_division {n k : ℕ} (acc : UnconditionalB3Account n k) :
    RWTree n (UnconditionalB3Output k) :=
  let recU := accountToRChart acc
  let b3Inp := accountToB3Input acc
  (MeasuredGap.relabelTree acc.buyers (concreteB3Tree b3Inp recU)).map fun out =>
    { G := out.G
      M := out.M
      grantAdd := fun l => mgChartToCIChart (out.H l)
      Cplus := mgChartToCIChart out.Cplus
      Cminus := mgChartToCIChart out.Cminus
      S := mgChartToCIChart (out.Cplus ++ out.Cminus)
      rounds := out.rounds
      trip := out.trip }

lemma accountToRChart_ok_and_set {n k : ℕ} (V : Fin n → CakeValuation)
    (acc : UnconditionalB3Account n k) (hU : acc.U.Valid)
    (hevals : ∀ i : Fin k,
      acc.evals i = acc.U.segs.map (fun s => (V (acc.buyers i)).val (Set.Icc s.a s.b))) :
    PriceGrid.RChart.OK (V ∘ acc.buyers) id (accountToRChart acc) ∧
      PriceGrid.RChart.toSet (accountToRChart acc) = acc.U.toSet := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
    exact hU.1 _ (List.get_mem _ idx)
  · unfold accountToRChart
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    have hdisj_pw : acc.U.segs.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) :=
      hU.2.imp fun hp => hp.disjoint
    by_cases hlt : i₁ < i₂
    · exact (List.pairwise_iff_get.mp hdisj_pw) i₁ i₂ hlt
    · exact ((List.pairwise_iff_get.mp hdisj_pw) i₂ i₁
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  · intro r hr i
    rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
    dsimp only [Function.comp, id_eq]
    rw [hevals i, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem idx.isLt]
    dsimp only [Option.map_some, Option.getD_some]
    have hget : acc.U.segs[idx.val] = acc.U.segs.get idx := rfl
    rw [hget]
    exact (PriceGrid.Seg.val_toSet (V (acc.buyers i))
      ⟨(acc.U.segs.get idx).a, (acc.U.segs.get idx).b, (acc.U.segs.get idx).rc⟩).symm
  · ext x
    simp only [accountToRChart, PriceGrid.RChart.toSet, Chart.toSet, mem_iUnion, List.mem_map,
      List.mem_finRange, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨idx, rfl⟩, hx⟩
      exact ⟨acc.U.segs.get idx, List.get_mem _ idx, hx⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨_, ⟨idx, rfl⟩, hx⟩

/-- **Specification of `unconditional_b3_division`**:
Under valid recorded account `acc` with plain physical `Q`-mean gap `Γ ∈ (0, 1]`, residual density
`1 - ∑_{l ∈ refundTitles} refund l ≥ rstar > 0`, and entrance shortfall `≤ (1000 k)^{-8}` in
residual units, `unconditional_b3_division acc` produces pairwise-disjoint `Chart.Valid` title
grants and child banks partitioning `acc.U.toSet`, leaves no mixed titles, meets the child
entrance tolerance `τnext`, establishes cross-side and frozen-title future-bank guards, and obeys
the amortized Section B.3 query bound. -/
theorem unconditional_b3_division_spec {n k : ℕ} (V : Fin n → CakeValuation)
    (acc : UnconditionalB3Account n k)
    (hk : 2 ≤ k)
    (hU : acc.U.Valid)
    (hevals : ∀ i : Fin k,
      acc.evals i = acc.U.segs.map (fun s => (V (acc.buyers i)).val (Set.Icc s.a s.b)))
    (hΓ0 : 0 < acc.Γ) (hΓ1 : acc.Γ ≤ 1)
    (hτ : 0 < acc.τnext)
    (hrstar0 : 0 < acc.rstar) (hrstar1 : acc.rstar ≤ 1)
    (hQ_step : ∀ s ∈ acc.U.segs, ∀ x ∈ s.toSet, acc.Q x = acc.Q s.a)
    (hQ_01 : ∀ x ∈ acc.U.toSet, 0 ≤ acc.Q x ∧ acc.Q x ≤ 1)
    (href_step : ∀ l ∈ acc.refundTitles, ∀ s ∈ acc.U.segs, ∀ x ∈ s.toSet,
      acc.refund l x = acc.refund l s.a)
    (href_nn : ∀ l ∈ acc.refundTitles, ∀ x ∈ acc.U.toSet, 0 ≤ acc.refund l x)
    (hres : ∀ x ∈ acc.U.toSet,
      acc.rstar ≤ 1 - ∑ l ∈ acc.refundTitles, acc.refund l x)
    (hpos_iff : ∀ i : Fin k, i ∈ acc.pos ↔ 0 < (V (acc.buyers i)).val acc.U.toSet)
    (hpos_ne : acc.pos.Nonempty)
    (hgap : ∀ i ∈ acc.pos, ∀ j ∈ acc.pos, acc.side i = false → acc.side j = true →
      acc.Γ ≤ MeasuredGap.qMean (V (acc.buyers j)) acc.Q acc.U.toSet -
        MeasuredGap.qMean (V (acc.buyers i)) acc.Q acc.U.toSet)
    (hG_pos : ∀ e ∈ acc.G₀.edges, e.1 ∈ acc.pos ∧ acc.M₀.symm e.2 ∈ acc.pos)
    (hM_open : ∀ i ∈ acc.pos, (i, acc.M₀ i) ∈ acc.G₀.edges)
    (hentry : ∀ i ∈ acc.pos,
      let ideal := fun i' l' => acc.A₀ i' l' +
        if l' ∈ acc.refundTitles then
          ∫ x in acc.U.toSet, acc.refund l' x ∂(V (acc.buyers i')).measure
        else 0
      let resVal := (V (acc.buyers i)).val acc.U.toSet -
        ∑ l ∈ acc.refundTitles, ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure
      acc.G₀.rowShortfall ideal acc.M₀ i ≤ ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * resVal ∧
      ∀ f, acc.M₀.symm f ∉ acc.pos →
        ideal i f ≤ ideal i (acc.M₀ i) + ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * resVal) :
    let b3Inp := accountToB3Input acc
    MeasuredGap.SpecQ V
      (fun out u =>
        let fam : Fin k ⊕ Bool → Chart
          | .inl l => out.grantAdd l
          | .inr true => out.Cplus
          | .inr false => out.Cminus
        (∀ j, (fam j).Valid) ∧
        out.S.Valid ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (fam j₁).toSet (fam j₂).toSet) ∧
        (⋃ j, (fam j).toSet) = acc.U.toSet ∧
        out.S.toSet = out.Cplus.toSet ∪ out.Cminus.toSet ∧
        (∀ i, i ∉ acc.pos → out.M i = acc.M₀ i) ∧
        (∀ i ∈ acc.pos, (i, out.M i) ∈ out.G.edges) ∧
        out.G.edges ⊆ acc.G₀.edges ∧
        (∀ l, ∀ i ∈ acc.pos, ∀ j ∈ acc.pos,
          (i, l) ∈ out.G.edges → (j, l) ∈ out.G.edges → acc.side i = acc.side j) ∧
        (∀ i ∈ acc.pos,
          let vi := V (acc.buyers i)
          let F := fun l => acc.A₀ i l + vi.val (out.grantAdd l).toSet
          let ownChild := if acc.side i then out.Cplus else out.Cminus
          let oppChild := if !acc.side i then out.Cplus else out.Cminus
          (∀ l, (i, l) ∈ out.G.edges →
            F l ≤ F (out.M i) + acc.τnext * vi.val ownChild.toSet) ∧
          (∀ l, (i, l) ∈ acc.G₀.edges → (i, l) ∉ out.G.edges →
            F l + vi.val out.S.toSet < F (out.M i)) ∧
          (∀ f, acc.M₀.symm f ∉ acc.pos →
            F f + vi.val out.S.toSet < F (out.M i)) ∧
          vi.val out.S.toSet / k ≤ vi.val ownChild.toSet ∧
          (∀ l, (i, l) ∈ acc.G₀.edges →
            (∃ j ∈ acc.pos, (j, l) ∈ out.G.edges ∧ acc.side j ≠ acc.side i) →
            F l + vi.val oppChild.toSet < F (out.M i))) ∧
        (∀ i, i ∉ acc.pos → ∀ l, (V (acc.buyers i)).val (out.grantAdd l).toSet = 0) ∧
        out.rounds ≤ 4 * Nat.log 2 k + 4 ∧
        out.trip ≤ 2 * (acc.G₀.edges.card - out.G.edges.card) ∧
        u ≤ b3CostRes k b3Inp.e acc.rstar acc.refundTitles.card +
          (out.rounds - 1) * b3CostRes k b3Inp.e acc.rstar 0 +
          out.rounds * PriceGrid.b1Budget k (MeasuredGap.bL b3Inp) +
          b3COpt k acc.Γ * k * (2 * (acc.G₀.edges.card - out.G.edges.card) + out.rounds) +
          PriceGrid.b1Budget k (MeasuredGap.bZ b3Inp out.rounds) + k * k)
      0 (unconditional_b3_division acc) := by
  set Vk : Fin k → CakeValuation := V ∘ acc.buyers
  set recU := accountToRChart acc
  set b3Inp := accountToB3Input acc
  set segs := recU.map PriceGrid.RSeg.seg
  obtain ⟨hokU, hsetU⟩ := accountToRChart_ok_and_set V acc hU hevals
  have hU_chartSet : MeasuredGap.chartSet b3Inp.U = acc.U.toSet := by
    change MeasuredGap.chartSet (rchartToMGChart recU) = acc.U.toSet
    rw [rchartToMGChart_chartSet, hsetU]
  have hsegs_val : ∀ s ∈ segs, s.Valid := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    exact hokU.valid r hr
  have hsegs_disj : segs.Pairwise (fun s t => Disjoint s.toSet t.toSet) := by
    rw [List.pairwise_map]
    exact hokU.disj
  have hsegs_union : (⋃ s ∈ segs, s.toSet) = acc.U.toSet := by
    rw [← hsetU]
    ext x
    simp [segs, recU, PriceGrid.RChart.toSet]
  have hQ_step_segs : ∀ s ∈ segs, StepConstOn acc.Q s := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
    exact hQ_step _ (List.get_mem _ idx)
  have href_step_segs : ∀ l ∈ acc.refundTitles, ∀ s ∈ segs, StepConstOn (acc.refund l) s := by
    intro l hl s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
    exact href_step l hl _ (List.get_mem _ idx)
  obtain ⟨hQ_canon_in, hQ_canon_out⟩ := canonStepFn_eq_on hsegs_disj hQ_step_segs
  have hQ_def : b3Inp.Q = canonStepFn segs acc.Q := rfl
  have hQ_eqOn : Set.EqOn b3Inp.Q acc.Q acc.U.toSet := by
    intro x hx
    rw [← hsegs_union] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    rw [hQ_def]
    exact hQ_canon_in s hs x hxs
  have href_def : ∀ l, b3Inp.refund l =
      if l ∈ acc.refundTitles then canonStepFn segs (acc.refund l) else fun _ => 0 :=
    fun _ => rfl
  have href_eqOn : ∀ l ∈ acc.refundTitles, Set.EqOn (b3Inp.refund l) (acc.refund l) acc.U.toSet := by
    intro l hl x hx
    rw [← hsegs_union] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    rw [href_def l, ite_eq_left hl]
    exact (canonStepFn_eq_on hsegs_disj (href_step_segs l hl)).1 s hs x hxs
  -- Establish `MeasuredGap.B3Hyp Vk b3Inp`
  have hk1 : 1 ≤ k := by omega
  have hyp : MeasuredGap.B3Hyp Vk b3Inp := by
    refine
      { k_ge := hk
        adm := defaultB3Tol_admissible hk1 hΓ0 hΓ1 hτ
        U_valid := rchartToMGChart_valid hokU
        valU := fun i => by
          change PriceGrid.RChart.rval recU i = (Vk i).val (MeasuredGap.chartSet (rchartToMGChart recU))
          rw [rchartToMGChart_chartSet]
          exact (hokU.val_eq i).symm
        Q_stat := by
          rw [hQ_def]
          refine ⟨measurable_canonStepFn segs acc.Q, fun x => ?_, fun x => ?_⟩
          · by_cases hx : x ∈ (⋃ s ∈ segs, s.toSet)
            · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
              rw [hQ_canon_in s hs x hxs]
              exact (hQ_01 x (hsegs_union ▸ hx)).1
            · rw [hQ_canon_out x hx]
          · by_cases hx : x ∈ (⋃ s ∈ segs, s.toSet)
            · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
              rw [hQ_canon_in s hs x hxs]
              exact (hQ_01 x (hsegs_union ▸ hx)).2
            · rw [hQ_canon_out x hx]; exact zero_le_one
        Q_step := hQ_def ▸ isStepFn_canonStepFn segs acc.Q
        rstar_pos := hrstar0
        rstar_le := hrstar1
        refund_ok := fun l => by
          rw [href_def l]
          split_ifs with hl
          · obtain ⟨hin, hout⟩ := canonStepFn_eq_on hsegs_disj (href_step_segs l hl)
            refine ⟨measurable_canonStepFn segs (acc.refund l),
              isStepFn_canonStepFn segs (acc.refund l), fun x => ?_⟩
            by_cases hx : x ∈ (⋃ s ∈ segs, s.toSet)
            · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
              rw [hin s hs x hxs]
              exact href_nn l hl x (hsegs_union ▸ hx)
            · rw [hout x hx]
          · exact ⟨measurable_const, MeasuredGap.isStepFn_zero, fun _ => le_rfl⟩
        refund_zero := fun l hl x => by
          change (if l ∈ acc.refundTitles then canonStepFn segs (acc.refund l) else fun _ => 0) x = 0
          rw [ite_eq_right (show l ∉ acc.refundTitles from hl)]
        residual := fun x hx => by
          rw [hU_chartSet] at hx
          have hsum_eq : ∑ l : Fin k, b3Inp.refund l x =
              ∑ l ∈ acc.refundTitles, acc.refund l x := by
            rw [← Finset.sum_subset (Finset.subset_univ acc.refundTitles)]
            · refine Finset.sum_congr rfl fun l hl => href_eqOn l hl hx
            · intro l _ hl
              change (if l ∈ acc.refundTitles then canonStepFn segs (acc.refund l) else fun _ => 0) x = 0
              rw [ite_eq_right hl]
          rw [hsum_eq]
          exact hres x hx
        pos_iff := fun i => by
          rw [hU_chartSet]; exact hpos_iff i
        pos_ne := hpos_ne
        gap := fun i hi j hj hsi hsj => by
          rw [hU_chartSet]
          have hmean : ∀ m : Fin k,
              MeasuredGap.qMean (Vk m) b3Inp.Q acc.U.toSet =
                MeasuredGap.qMean (Vk m) acc.Q acc.U.toSet := by
            intro m
            unfold MeasuredGap.qMean MeasuredGap.qInt
            rw [setIntegral_congr_fun acc.U.measurableSet_toSet hQ_eqOn]
          rw [hmean j, hmean i]
          exact hgap i hi j hj hsi hsj
        G_pos := hG_pos
        M_open := hM_open
        entry := fun i hi => by
          have hideal_eq : ∀ i' l', MeasuredGap.idealTable Vk b3Inp i' l' =
              acc.A₀ i' l' +
                if l' ∈ acc.refundTitles then
                  ∫ x in acc.U.toSet, acc.refund l' x ∂(V (acc.buyers i')).measure
                else 0 := by
            intro i' l'
            unfold MeasuredGap.idealTable
            rw [hU_chartSet]
            congr 1
            split_ifs with hl'
            · exact setIntegral_congr_fun acc.U.measurableSet_toSet (href_eqOn l' hl')
            · have h0 : Set.EqOn (b3Inp.refund l') (fun _ => (0 : ℝ)) acc.U.toSet := by
                intro x _
                change (if l' ∈ acc.refundTitles then canonStepFn segs (acc.refund l') else fun _ => 0) x = 0
                rw [ite_eq_right hl']
              rw [setIntegral_congr_fun acc.U.measurableSet_toSet h0]
              simp
          have hres_eq : MeasuredGap.residualVal Vk b3Inp i =
              (V (acc.buyers i)).val acc.U.toSet -
                ∑ l ∈ acc.refundTitles,
                  ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure := by
            unfold MeasuredGap.residualVal
            rw [hU_chartSet]
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ acc.refundTitles)]
            · refine Finset.sum_congr rfl fun l hl =>
                setIntegral_congr_fun acc.U.measurableSet_toSet (href_eqOn l hl)
            · intro l _ hl
              have h0 : Set.EqOn (b3Inp.refund l) (fun _ => (0 : ℝ)) acc.U.toSet := by
                intro x _
                change (if l ∈ acc.refundTitles then canonStepFn segs (acc.refund l) else fun _ => 0) x = 0
                rw [ite_eq_right hl]
              rw [setIntegral_congr_fun acc.U.measurableSet_toSet h0]
              simp
          have he := (hentry i hi).1
          have hfn : MeasuredGap.idealTable Vk b3Inp =
              (fun i' l' => acc.A₀ i' l' +
                if l' ∈ acc.refundTitles then
                  ∫ x in acc.U.toSet, acc.refund l' x ∂(V (acc.buyers i')).measure
                else 0) := by
            ext i' l'; exact hideal_eq i' l'
          rwa [hfn, hres_eq]
        frozen_entry := fun i hi f hf => by
          have hideal_eq : ∀ l', MeasuredGap.idealTable Vk b3Inp i l' =
              acc.A₀ i l' +
                if l' ∈ acc.refundTitles then
                  ∫ x in acc.U.toSet, acc.refund l' x ∂(V (acc.buyers i)).measure
                else 0 := by
            intro l'
            unfold MeasuredGap.idealTable
            rw [hU_chartSet]
            congr 1
            split_ifs with hl'
            · exact setIntegral_congr_fun acc.U.measurableSet_toSet (href_eqOn l' hl')
            · have h0 : Set.EqOn (b3Inp.refund l') (fun _ => (0 : ℝ)) acc.U.toSet := by
                intro x _
                change (if l' ∈ acc.refundTitles then canonStepFn segs (acc.refund l') else fun _ => 0) x = 0
                rw [ite_eq_right hl']
              rw [setIntegral_congr_fun acc.U.measurableSet_toSet h0]
              simp
          have hres_eq : MeasuredGap.residualVal Vk b3Inp i =
              (V (acc.buyers i)).val acc.U.toSet -
                ∑ l ∈ acc.refundTitles,
                  ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure := by
            unfold MeasuredGap.residualVal
            rw [hU_chartSet]
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ acc.refundTitles)]
            · refine Finset.sum_congr rfl fun l hl =>
                setIntegral_congr_fun acc.U.measurableSet_toSet (href_eqOn l hl)
            · intro l _ hl
              have h0 : Set.EqOn (b3Inp.refund l) (fun _ => (0 : ℝ)) acc.U.toSet := by
                intro x _
                change (if l ∈ acc.refundTitles then canonStepFn segs (acc.refund l) else fun _ => 0) x = 0
                rw [ite_eq_right hl]
              rw [setIntegral_congr_fun acc.U.measurableSet_toSet h0]
              simp
          have hM0_eq : b3Inp.M₀ = acc.M₀ := rfl
          rw [hM0_eq, hideal_eq f, hideal_eq (acc.M₀ i), hres_eq]
          exact (hentry i hi).2 f hf }
  have hQ_recU : ∀ r ∈ recU, StepConstOn b3Inp.Q r.seg := by
    intro r hr
    rw [hQ_def]
    exact canonStepFn_stepConstOn hsegs_val hsegs_disj hQ_step_segs r.seg (List.mem_map_of_mem hr)
  have href_recU : ∀ l ∈ b3Inp.refundTitles, ∀ r ∈ recU, StepConstOn (b3Inp.refund l) r.seg := by
    intro l hl r hr
    have hl' : l ∈ acc.refundTitles := hl
    rw [href_def l, ite_eq_left hl']
    exact canonStepFn_stepConstOn hsegs_val hsegs_disj (href_step_segs l hl')
      r.seg (List.mem_map_of_mem hr)
  have hcore := concreteB3Tree_specQ hyp hokU rfl hQ_recU href_recU
  have hrel := MeasuredGap.specQ_relabel acc.buyers hcore
  unfold unconditional_b3_division
  dsimp only [RWTree.map]
  refine hrel.bind fun raw u hpost => .pure ?_
  obtain ⟨htrip_le, hq_amort⟩ := MeasuredGap.b3_queries_amortized hpost
  have hSp_valid : MeasuredGap.ChartValid (raw.Cplus ++ raw.Cminus) :=
    MeasuredGap.chartValid_append (hpost.phys.1 (.inr true)) (hpost.phys.1 (.inr false))
      (hpost.phys.2.1 (.inr true) (.inr false) (by simp))
  have hS_set : (mgChartToCIChart (raw.Cplus ++ raw.Cminus)).toSet =
      MeasuredGap.chartSet raw.S := by
    rw [mgChartToCIChart_toSet hSp_valid, MeasuredGap.chartSet_append, ← hpost.S_eq]
  have hCplus_set : (mgChartToCIChart raw.Cplus).toSet = MeasuredGap.chartSet raw.Cplus :=
    mgChartToCIChart_toSet (hpost.phys.1 (.inr true))
  have hCminus_set : (mgChartToCIChart raw.Cminus).toSet = MeasuredGap.chartSet raw.Cminus :=
    mgChartToCIChart_toSet (hpost.phys.1 (.inr false))
  have hH_set : ∀ l, (mgChartToCIChart (raw.H l)).toSet = MeasuredGap.chartSet (raw.H l) :=
    fun l => mgChartToCIChart_toSet (hpost.phys.1 (.inl l))
  have hfam_set : ∀ j : Fin k ⊕ Bool,
      ((match j with
        | .inl l => mgChartToCIChart (raw.H l)
        | .inr true => mgChartToCIChart raw.Cplus
        | .inr false => mgChartToCIChart raw.Cminus) : Chart).toSet =
      MeasuredGap.chartSet (MeasuredGap.outFam raw j) := by
    rintro (l | b)
    · exact hH_set l
    · cases b
      · exact hCminus_set
      · exact hCplus_set
  refine ⟨?_, mgChartToCIChart_valid hSp_valid, ?_, ?_, ?_, hpost.M_fix, hpost.M_open,
    hpost.G_sub, hpost.not_mixed, ?_, ?_, hpost.rounds_log, ?_, ?_⟩
  · rintro (l | b)
    · exact mgChartToCIChart_valid (hpost.phys.1 (.inl l))
    · cases b
      · exact mgChartToCIChart_valid (hpost.phys.1 (.inr false))
      · exact mgChartToCIChart_valid (hpost.phys.1 (.inr true))
  · intro j₁ j₂ hne
    rw [hfam_set j₁, hfam_set j₂]
    exact hpost.phys.2.1 j₁ j₂ hne
  · simp_rw [hfam_set]
    rw [hpost.phys.2.2, hU_chartSet]
  · rw [hS_set, hCplus_set, hCminus_set, hpost.S_eq]
  · intro i hi
    have hrow := hpost.rows i hi
    have hown_set :
        (if acc.side i then mgChartToCIChart raw.Cplus else mgChartToCIChart raw.Cminus).toSet =
          MeasuredGap.chartSet (MeasuredGap.childOf raw (b3Inp.side i)) := by
      dsimp [b3Inp, accountToB3Input, MeasuredGap.childOf]
      cases acc.side i
      · exact hCminus_set
      · exact hCplus_set
    have hopp_set :
        (if !acc.side i then mgChartToCIChart raw.Cplus else mgChartToCIChart raw.Cminus).toSet =
          MeasuredGap.chartSet (MeasuredGap.childOf raw (!b3Inp.side i)) := by
      dsimp [b3Inp, accountToB3Input, MeasuredGap.childOf]
      cases acc.side i
      · exact hCplus_set
      · exact hCminus_set
    have hF_eq : ∀ l,
        acc.A₀ i l + (V (acc.buyers i)).val (mgChartToCIChart (raw.H l)).toSet =
          MeasuredGap.finalScore Vk b3Inp raw i l := by
      intro l
      rw [hH_set l]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      dsimp only
      rw [hF_eq l, hF_eq (raw.M i), hown_set]
      have h1 := hrow.open_regret l hl
      have h2 := hrow.child_regret
      have hτ_eq : b3Inp.τnext = acc.τnext := rfl
      rw [hτ_eq] at h2
      exact h1.trans (add_le_add le_rfl h2)
    · intro l hl1 hl2
      dsimp only
      rw [hF_eq l, hF_eq (raw.M i), hS_set]
      exact hrow.closed_margin l hl1 hl2
    · intro f hf
      dsimp only
      rw [hF_eq f, hF_eq (raw.M i), hS_set]
      exact hrow.frozen_margin f hf
    · dsimp only
      rw [hS_set, hown_set]
      exact hrow.child_value
    · intro l hl hex
      dsimp only
      rw [hF_eq l, hF_eq (raw.M i), hopp_set]
      exact hrow.cross_guard l hl hex
  · intro i hi l
    rw [hH_set l]
    exact hpost.null_rows i hi l
  · have hG0_eq : b3Inp.G₀ = acc.G₀ := rfl
    rw [← hG0_eq]
    simpa [MeasuredGap.eCl] using htrip_le
  · have h1 : b3Inp.rstar = acc.rstar := rfl
    have h2 : b3Inp.refundTitles = acc.refundTitles := rfl
    have h3 : b3Inp.Γ = acc.Γ := rfl
    have h4 : b3Inp.G₀ = acc.G₀ := rfl
    change u ≤ b3CostRes k b3Inp.e acc.rstar acc.refundTitles.card +
      (raw.rounds - 1) * b3CostRes k b3Inp.e acc.rstar 0 +
      raw.rounds * PriceGrid.b1Budget k (MeasuredGap.bL b3Inp) +
      b3COpt k acc.Γ * k * (2 * (acc.G₀.edges.card - raw.G.edges.card) + raw.rounds) +
      PriceGrid.b1Budget k (MeasuredGap.bZ b3Inp raw.rounds) + k * k
    rw [← h1, ← h2, ← h3, ← h4]
    simpa [MeasuredGap.eCl] using hq_amort

/-! ### 2.6 Polynomial Big-O Query Bound for `concreteB3Tree` (`concreteB3Tree_queries_poly`) -/

/-- Universal Lemma B.1 query constant from `PriceGrid.b1Budget_bound`. -/
noncomputable def b1UnivConst : ℝ :=
  Classical.choose PriceGrid.b1Budget_bound

lemma b1UnivConst_pos : 0 < b1UnivConst :=
  (Classical.choose_spec PriceGrid.b1Budget_bound).1

lemma b1UnivConst_spec (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 0 < b) :
    (PriceGrid.b1Budget k b : ℝ) ≤
      b1UnivConst * (b + 1) * (k : ℝ) ^ ((45 : ℝ) / 16) * Real.log (2 * k) :=
  (Classical.choose_spec PriceGrid.b1Budget_bound).2 k hk b hb

/-- Upper bound on `b3COpt k Γ` depending only on the log-exponent `cR` of `2 / rhoR k Γ`. -/
noncomputable def b3COptBound (cR : ℕ) : ℕ :=
  max (4 * logFreeQueryConstant (1 / 2) 3 (cR : ℝ))
      (4 * generalMomentConstant * (1 + ⌈Real.log 512 + (cR : ℝ) * Real.log 4⌉₊))

/-- Per-closure query constant `c₃(cL, cR)` for `concreteB3Tree` with inverse-polynomial
tolerances `log(1 / (e λ)) ≤ cL log k` and `log(2 / ρ) ≤ cR log k`. -/
noncomputable def b3PolyC3 (cL cR : ℕ) : ℕ :=
  let ℓ := Real.log 4
  let τ0 := 4 / Real.log 2 + 4 / ℓ
  let CR := (4 * (generalMomentConstant : ℝ) * (2 / Real.log 2 + 3 + (cL : ℝ))) *
    max 1 (1 / ℓ)
  let CB := b1UnivConst
  let cOpt := (b3COptBound cR : ℝ)
  ⌈CR + τ0 * CR + τ0 * CB * ((cL : ℝ) + 1) + 2 * cOpt + cOpt * τ0 / ℓ +
    CB * (((cL : ℝ) + 1) / ℓ + τ0 * (cR : ℝ)) + 1 / ℓ ^ 2⌉₊

/-- Sub-cubic overhead constant `c_L(cL, cR)` for `concreteB3Tree` (`L₃ ≤ c_L k² ⌈k^{0.95}⌉`). -/
noncomputable def b3PolyCL (cL cR : ℕ) : ℕ :=
  1024 * b3PolyC3 cL cR

lemma b3COpt_le_bound {k cR : ℕ} {Γ : ℝ} (hk : 2 ≤ k) (hΓ0 : 0 < Γ)
    (hρ : Real.log (2 / MeasuredGap.rhoR k Γ) ≤ (cR : ℝ) * Real.log (k : ℝ)) :
    b3COpt k Γ ≤ b3COptBound cR := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  set e := MeasuredGap.hR k Γ / 4
  have he_pos : 0 < e := div_pos (MeasuredGap.hR_pos hk1 hΓ0) (by norm_num)
  have hρ_pos : 0 < MeasuredGap.rhoR k Γ := MeasuredGap.rhoR_pos hk1 hΓ0
  have hinv_le : 1 / e ≤ 2 / MeasuredGap.rhoR k Γ := by
    have hN : (2 : ℝ) ≤ (MeasuredGap.bigN k : ℝ) ^ 10 := by
      have h1 : (2 : ℝ) ≤ MeasuredGap.bigN k := by
        rw [MeasuredGap.bigN_eq]; linarith
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ (MeasuredGap.bigN k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
    have hh_pos : 0 < MeasuredGap.hR k Γ := MeasuredGap.hR_pos hk1 hΓ0
    have h1 : 1 / e = 4 / MeasuredGap.hR k Γ := by dsimp [e]; ring
    have h2 : 2 / MeasuredGap.rhoR k Γ =
        2 * (MeasuredGap.bigN k : ℝ) ^ 10 / MeasuredGap.hR k Γ := by
      unfold MeasuredGap.rhoR
      have hNpos : 0 < (MeasuredGap.bigN k : ℝ) ^ 10 := by positivity
      field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) hh_pos.le
  have hlog_e : Real.log (1 / e) ≤ (cR : ℝ) * Real.log (k : ℝ) :=
    (Real.log_le_log (one_div_pos.mpr he_pos) hinv_le).trans hρ
  unfold b3COpt b3COptBound
  dsimp only
  change (if 4 ≤ k then 4 * logFreeQueryConstant (1 / 2) 3 (Real.log (1 / e) / Real.log (k : ℝ))
    else 4 * generalMomentConstant * (1 + ⌈Real.log (8 * (k : ℝ) ^ 3 / e)⌉₊)) ≤ _
  split_ifs with hk4
  · refine le_trans ?_ (le_max_left _ _)
    refine Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 17 ?_)
    unfold logFreeBlockCount
    refine Nat.ceil_mono ?_
    have hdiv : Real.log (1 / e) / Real.log (k : ℝ) ≤ (cR : ℝ) :=
      (div_le_iff₀ hlogk).mpr hlog_e
    have hmax : max (Real.log (1 / e) / Real.log (k : ℝ)) 0 ≤ max (cR : ℝ) 0 :=
      max_le_max hdiv le_rfl
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  · refine le_trans ?_ (le_max_right _ _)
    refine Nat.mul_le_mul_left (4 * generalMomentConstant) (Nat.add_le_add_left ?_ 1)
    refine Nat.ceil_mono ?_
    have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
    have h8k3 : 8 * (k : ℝ) ^ 3 ≤ 512 := by
      have hk3 : (k : ℝ) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ hkpos.le hk_le4 3
      linarith
    have hprod : 8 * (k : ℝ) ^ 3 / e ≤ 512 * (1 / e) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right h8k3 (one_div_pos.mpr he_pos).le
    have hlog1 : Real.log (8 * (k : ℝ) ^ 3 / e) ≤ Real.log 512 + Real.log (1 / e) := by
      calc Real.log (8 * (k : ℝ) ^ 3 / e)
          ≤ Real.log (512 * (1 / e)) :=
            Real.log_le_log (div_pos (by positivity) he_pos) hprod
        _ = Real.log 512 + Real.log (1 / e) :=
            Real.log_mul (by norm_num) (one_div_pos.mpr he_pos).ne'
    have hlogk4 : Real.log (k : ℝ) ≤ Real.log 4 := Real.log_le_log hkpos hk_le4
    have hcR_nn : (0 : ℝ) ≤ cR := Nat.cast_nonneg cR
    linarith [mul_le_mul_of_nonneg_left hlogk4 hcR_nn]

/-- **Polynomial Big-O Query Bound for `concreteB3Tree`**:
On an unweighted bank (`inp.refundTitles = ∅`) with inverse-polynomial parameters
`log(1 / (e λ)) ≤ cL log k` and `log(2 / ρ) ≤ cR log k`, `concreteB3Tree` uses at most
`b3PolyC3 cL cR * (k * eCl) + b3PolyCL cL cR * k² * ⌈k^{0.95}⌉` queries. -/
theorem concreteB3Tree_queries_poly {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {out : MeasuredGap.B3Out k} {u : ℕ}
    (hpost : MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
      (PriceGrid.b1Budget k) out u)
    (href_empty : inp.refundTitles = ∅)
    {cL cR : ℕ}
    (heLam : Real.log (1 / (inp.e * MeasuredGap.lamR inp.rstar)) ≤ (cL : ℝ) * Real.log (k : ℝ))
    (hρ : Real.log (2 / MeasuredGap.rhoR k inp.Γ) ≤ (cR : ℝ) * Real.log (k : ℝ)) :
    u ≤ b3PolyC3 cL cR * (k * MeasuredGap.eCl inp out) +
      b3PolyCL cL cR * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ := by
  have hk2 : 2 ≤ k := hyp.k_ge
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ k := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log 4
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  set L2 := Real.log (2 * (k : ℝ))
  have hL2_ge_ℓ : ℓ ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2_ge_log2 : Real.log 2 ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2_pos : 0 < L2 := lt_of_lt_of_le hℓ hL2_ge_ℓ
  have hlogk_le_L2 : Real.log (k : ℝ) ≤ L2 := Real.log_le_log hkpos (by linarith)
  -- Reserve rounding bound `b3CostRes k inp.e inp.rstar 0`
  set CR0 := 4 * (generalMomentConstant : ℝ) * (2 / Real.log 2 + 3 + (cL : ℝ))
  set CR := CR0 * max 1 (1 / ℓ)
  have hCR_nn : 0 ≤ CR := by positivity
  have hRes0_raw : (b3CostRes k inp.e inp.rstar 0 : ℝ) ≤ CR0 * (k : ℝ) ^ 2 * L2 := by
    unfold b3CostRes
    dsimp only
    have he_lt_half : inp.e < 1 / 2 := by
      have h1 := hyp.adm.e_lt_alpha_div
      have h2 := MeasuredGap.alphaR_le_one hk1
      linarith
    have hlam_le1 : MeasuredGap.lamR inp.rstar ≤ 1 := by
      unfold MeasuredGap.lamR
      have := hyp.rstar_le
      linarith
    have helam_pos : 0 < inp.e * MeasuredGap.lamR inp.rstar :=
      mul_pos hyp.adm.e_pos hyp.lam_pos
    have helam_le_half : inp.e * MeasuredGap.lamR inp.rstar / (0 + 1 : ℝ) ≤ 1 / 2 := by
      rw [zero_add, div_one]
      have hlam0 := hyp.lam_pos.le
      have he0 := hyp.adm.e_pos.le
      nlinarith
    have hmin_eq :
        min (1 / 2) (inp.e * MeasuredGap.lamR inp.rstar / ((0 : ℕ) + 1 : ℝ)) =
          inp.e * MeasuredGap.lamR inp.rstar := by
      push_cast
      rw [min_eq_right helam_le_half, zero_add, div_one]
    set arg := 2 * (k : ℝ) * ((k * (0 + 4) : ℕ) : ℝ) /
      min (1 / 2) (inp.e * MeasuredGap.lamR inp.rstar / ((0 : ℕ) + 1 : ℝ))
    have harg_eq : arg = (8 * (k : ℝ) ^ 2) * (1 / (inp.e * MeasuredGap.lamR inp.rstar)) := by
      dsimp only [arg]
      rw [hmin_eq]
      push_cast
      ring
    have h8k2 : 8 * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 3 := by
      have : (8 : ℝ) * (k : ℝ) ^ 2 ≤ 8 * (k : ℝ) ^ 3 := by nlinarith
      linarith [show (2 * (k : ℝ)) ^ 3 = 8 * (k : ℝ) ^ 3 by ring]
    have hlog_arg : Real.log arg ≤ (3 + (cL : ℝ)) * L2 := by
      rw [harg_eq, Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log (8 * (k : ℝ) ^ 2) ≤ 3 * L2 := by
        calc Real.log (8 * (k : ℝ) ^ 2)
            ≤ Real.log ((2 * (k : ℝ)) ^ 3) := Real.log_le_log (by positivity) h8k2
          _ = 3 * L2 := by rw [Real.log_pow]; ring
      have h2 : Real.log (1 / (inp.e * MeasuredGap.lamR inp.rstar)) ≤ (cL : ℝ) * L2 :=
        heLam.trans (mul_le_mul_of_nonneg_left hlogk_le_L2 (Nat.cast_nonneg cL))
      linarith
    have hY_nn : 0 ≤ (3 + (cL : ℝ)) * L2 := by positivity
    have hceil : (⌈Real.log arg⌉₊ : ℝ) ≤ (3 + (cL : ℝ)) * L2 + 1 := by
      calc (⌈Real.log arg⌉₊ : ℝ)
          ≤ (⌈(3 + (cL : ℝ)) * L2⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono hlog_arg
        _ ≤ (3 + (cL : ℝ)) * L2 + 1 := (Nat.ceil_lt_add_one hY_nn).le
    have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * L2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hfactor : (1 : ℝ) + (⌈Real.log arg⌉₊ : ℝ) ≤ (2 / Real.log 2 + 3 + (cL : ℝ)) * L2 := by
      linarith
    push_cast
    calc (generalMomentConstant : ℝ) * (k : ℝ) * ((k : ℝ) * 4) * (1 + (⌈Real.log arg⌉₊ : ℝ))
        = 4 * (generalMomentConstant : ℝ) * (k : ℝ) ^ 2 * (1 + (⌈Real.log arg⌉₊ : ℝ)) := by ring
      _ ≤ 4 * (generalMomentConstant : ℝ) * (k : ℝ) ^ 2 *
          ((2 / Real.log 2 + 3 + (cL : ℝ)) * L2) := by
          exact mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = CR0 * (k : ℝ) ^ 2 * L2 := by dsimp only [CR0]; ring
  have hRes0 : (b3CostRes k inp.e inp.rstar 0 : ℝ) ≤ CR * (k : ℝ) ^ 2 * L2 := by
    calc (b3CostRes k inp.e inp.rstar 0 : ℝ)
        ≤ CR0 * (k : ℝ) ^ 2 * L2 := hRes0_raw
      _ = CR0 * 1 * ((k : ℝ) ^ 2 * L2) := by ring
      _ ≤ CR0 * max 1 (1 / ℓ) * ((k : ℝ) ^ 2 * L2) := by
          gcongr; exact le_max_left 1 (1 / ℓ)
      _ = CR * (k : ℝ) ^ 2 * L2 := by dsimp only [CR]; ring
  have hRes1 :
      (b3CostRes k inp.e inp.rstar inp.refundTitles.card : ℝ) ≤ CR * (k : ℝ) ^ 2 * L2 ^ 2 := by
    rw [href_empty, Finset.card_empty]
    have hL2_sq : L2 ≤ (1 / ℓ) * L2 ^ 2 := by
      have h1 : 1 ≤ L2 / ℓ := (le_div_iff₀ hℓ).mpr (by linarith [hL2_ge_ℓ])
      calc L2 = L2 * 1 := (mul_one L2).symm
        _ ≤ L2 * (L2 / ℓ) := mul_le_mul_of_nonneg_left h1 hL2_pos.le
        _ = (1 / ℓ) * L2 ^ 2 := by ring
    calc (b3CostRes k inp.e inp.rstar 0 : ℝ)
        ≤ CR0 * (k : ℝ) ^ 2 * L2 := hRes0_raw
      _ ≤ CR0 * (k : ℝ) ^ 2 * ((1 / ℓ) * L2 ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_sq (by positivity)
      _ = CR0 * (1 / ℓ) * ((k : ℝ) ^ 2 * L2 ^ 2) := by ring
      _ ≤ CR0 * max 1 (1 / ℓ) * ((k : ℝ) ^ 2 * L2 ^ 2) := by
          gcongr; exact le_max_right 1 (1 / ℓ)
      _ = CR * (k : ℝ) ^ 2 * L2 ^ 2 := by dsimp only [CR]; ring
  -- Apply `MeasuredGap.b3_queries_bigO`
  have hbigO := MeasuredGap.b3_queries_bigO hyp hpost
    hCR_nn b1UnivConst_pos.le (Nat.cast_nonneg cL) (Nat.cast_nonneg cR)
    hRes1 hRes0 (fun b hb => b1UnivConst_spec k hk1 b hb) heLam hρ
  dsimp only at hbigO
  have hcOpt_le : (b3COpt k inp.Γ : ℝ) ≤ (b3COptBound cR : ℝ) := by
    exact_mod_cast b3COpt_le_bound hk2 hyp.adm.Γ_pos hρ
  set τ0 := 4 / Real.log 2 + 4 / ℓ
  have hτ0_nn : 0 ≤ τ0 := by positivity
  set C_real := CR + τ0 * CR + τ0 * b1UnivConst * ((cL : ℝ) + 1) +
    2 * (b3COptBound cR : ℝ) + (b3COptBound cR : ℝ) * τ0 / ℓ +
    b1UnivConst * (((cL : ℝ) + 1) / ℓ + τ0 * (cR : ℝ)) + 1 / ℓ ^ 2
  have hC_mono :
      CR + τ0 * CR + τ0 * b1UnivConst * ((cL : ℝ) + 1) +
        2 * (b3COpt k inp.Γ : ℝ) + (b3COpt k inp.Γ : ℝ) * τ0 / ℓ +
        b1UnivConst * (((cL : ℝ) + 1) / ℓ + τ0 * (cR : ℝ)) + 1 / ℓ ^ 2 ≤ C_real := by
    dsimp only [C_real]
    have hterm2 : (b3COpt k inp.Γ : ℝ) * τ0 / ℓ ≤ (b3COptBound cR : ℝ) * τ0 / ℓ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcOpt_le hτ0_nn) hℓ.le
    linarith
  have hC_ceil : C_real ≤ (b3PolyC3 cL cR : ℝ) := Nat.le_ceil C_real
  have hlog_sq := PhysicalDivision.rpow_mul_log_sq_le hk1R
  have hrpow295 := PhysicalDivision.rpow_295_le k
  have hK_le :
      (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2 ≤
        1024 * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ)) :=
    hlog_sq.trans (mul_le_mul_of_nonneg_left hrpow295 (by norm_num))
  have hRHS_nn :
      0 ≤ (k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
        (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2 := by positivity
  have hu_real :
      (u : ℝ) ≤ (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ)) +
        (b3PolyCL cL cR : ℝ) * (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := by
    calc (u : ℝ)
        ≤ C_real * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
            (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2) :=
          hbigO.trans (mul_le_mul_of_nonneg_right hC_mono hRHS_nn)
      _ ≤ (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
            (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2) :=
          mul_le_mul_of_nonneg_right hC_ceil hRHS_nn
      _ ≤ (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
            1024 * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hK_le) (Nat.cast_nonneg _)
      _ = (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ)) +
          (b3PolyCL cL cR : ℝ) * (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := by
          unfold b3PolyCL; push_cast; ring
  exact_mod_cast hu_real

/-! ### 2.7 Effective `w dv_i`-Mean Gap Bridge (`unconditional_b3_division_effective`) -/

/-- Effective conditional `Q`-mean `(∫_P Q w dv) / (∫_P w dv)` on an unspent account with
residual weight density `w`. -/
noncomputable def effMean (v : CakeValuation) (Q w : ℝ → ℝ) (P : Set ℝ) : ℝ :=
  (∫ x in P, Q x * w x ∂v.measure) / (∫ x in P, w x ∂v.measure)

/-- Relative residual-unit tolerance `e_rel` for initial refund-payoff rounding. -/
noncomputable def effRelTol (k : ℕ) (Γ : ℝ) : ℝ :=
  min (1 / 16) (min (Γ / 20) ((8 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹))

/-- Bank-unit tolerance `e₀ = rstar * effRelTol k Γ` for the initial refund-payoff rounding that
reduces an effective `w dv_i`-mean gap `Γ` on `(U, refund)` to a plain physical `v_i`-mean gap
`Γ / 2` on the working reserve `U₁`. -/
noncomputable def effPayoffTol (k : ℕ) (Γ rstar : ℝ) : ℝ :=
  rstar * effRelTol k Γ

/-- Query budget of the initial refund-payoff rounding on `H` refund titles. -/
noncomputable def effPayoffCost (k : ℕ) (Γ rstar : ℝ) (H : ℕ) : ℕ :=
  let D := k * (H + 2)
  let e₀ := effPayoffTol k Γ rstar
  generalMomentConstant * k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e₀)⌉₊)

private noncomputable def effResValRec {n k : ℕ} (acc : UnconditionalB3Account n k)
    (recU : PriceGrid.RChart (Fin k)) (i : Fin k) : ℝ :=
  ∑ A : Fin recU.length,
    (1 - ∑ l ∈ acc.refundTitles, acc.refund l (recU.get A).seg.a) * (recU.get A).rv i

private noncomputable def effPayoffRate₀ {n k : ℕ} (acc : UnconditionalB3Account n k)
    (c_seg : ChartCell) : ({ l : Fin k // l ∈ acc.refundTitles } ⊕ Unit) → ℝ :=
  if segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩ &&
      decide (∀ l : { l : Fin k // l ∈ acc.refundTitles }, 0 ≤ acc.refund l.1 c_seg.a) &&
      decide ((∑ l : { l : Fin k // l ∈ acc.refundTitles }, acc.refund l.1 c_seg.a) ≤ 1) then
    fun col => match col with
      | .inl l => acc.refund l.1 c_seg.a
      | .inr () => 1 - ∑ l : { l : Fin k // l ∈ acc.refundTitles }, acc.refund l.1 c_seg.a
  else
    fun col => match col with
      | .inl _ => 0
      | .inr () => 1

private def EffPayoffGuard {n k : ℕ} (acc : UnconditionalB3Account n k)
    (recU : PriceGrid.RChart (Fin k)) : Prop :=
  let M₀ := recU.length
  let e₀ := effPayoffTol k acc.Γ acc.rstar
  1 ≤ k ∧ 0 < e₀ ∧ e₀ < 1 ∧
  (∀ A : Fin M₀, (pgSegToCell (recU.get A).seg).Valid) ∧
  Pairwise (fun A B : Fin M₀ =>
    Disjoint (pgSegToCell (recU.get A).seg).toSet
      (pgSegToCell (recU.get B).seg).toSet)

private noncomputable def mkEffPayoffMomInp {n k : ℕ} (acc : UnconditionalB3Account n k)
    (recU : PriceGrid.RChart (Fin k)) (hguard : EffPayoffGuard acc recU) :
    let Idx := Fin k × ({ l : Fin k // l ∈ acc.refundTitles } ⊕ Bool)
    RecordedMomentProblem k k recU.length (Fintype.card Idx)
      ({ l : Fin k // l ∈ acc.refundTitles } ⊕ Unit) :=
  let Idx := Fin k × ({ l : Fin k // l ∈ acc.refundTitles } ⊕ Bool)
  let ev : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let vBank : Fin k → ℝ := fun i => PriceGrid.RChart.rval recU i
  { buyers := id
    rowScale := fun i => if 0 < vBank i then 1 / vBank i else 0
    hscale_nn := fun i => by
      split_ifs with h
      · exact div_nonneg zero_le_one h.le
      · exact le_rfl
    cells := fun A => pgSegToCell (recU.get A).seg
    hcells_valid := hguard.2.2.2.1
    hcells_disj := hguard.2.2.2.2
    rate₀ := fun A col => effPayoffRate₀ acc (pgSegToCell (recU.get A).seg) col
    hrate_nn := fun A col => by
      unfold effPayoffRate₀
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases col with l | ⟨⟩
        · exact h.1.2 l
        · change 0 ≤ 1 - ∑ l : { l : Fin k // l ∈ acc.refundTitles }, acc.refund l.1 _
          linarith [h.2]
      · rcases col with _ | ⟨⟩ <;> simp
    hrate_sum := fun A => by
      unfold effPayoffRate₀
      split_ifs with h
      · rw [Fintype.sum_sum_type]
        simp only [Fintype.univ_punit, Finset.sum_singleton]
        ring
      · rw [Fintype.sum_sum_type]
        simp
    hD_pos := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
      have hk1 := hguard.1
      nlinarith
    momentColor := fun r => match (ev.symm r).2 with
      | .inl l => .inl l
      | .inr _ => .inr ()
    momentReader := fun r => (ev.symm r).1
    weightVal := fun r A => match (ev.symm r).2 with
      | .inl _ => 1
      | .inr false => 1
      | .inr true => max 0 (min 1 (acc.Q (recU.get A).seg.a))
    hweight_mem := fun r A => by
      rcases (ev.symm r).2 with _ | b
      · exact ⟨zero_le_one, le_rfl⟩
      · cases b
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    initVal := fun i A => (recU.get A).rv i }

/-- **Unconditional Section B.3 with Effective `w dv_i`-Mean Gap
(`unconditional_b3_division_effective`)**:
First rounds the owed refunds `{F₀ l}` (`l ∈ acc.refundTitles`) and the unweighted working
reserve `U₁` (`rate = 1 - ∑ refund ≥ rstar`) via `MomentRounding.roundMomentsGeneral` so that
`MeasuredGap.condMean_perturb` converts an effective `w dv_i`-mean gap `Γ` into a plain physical
`v_i`-mean gap `Γ / 2` on `U₁`, then runs `concreteB3Tree` on `U₁` and prepends `F₀ l` to each
title's grant addition. -/
noncomputable def unconditional_b3_division_effective {n k : ℕ}
    (acc : UnconditionalB3Account n k) : RWTree n (UnconditionalB3Output k) :=
  let recU := accountToRChart acc
  let e₀ := effPayoffTol k acc.Γ acc.rstar
  if hguard : EffPayoffGuard acc recU then
    (MeasuredGap.relabelTree acc.buyers
      (roundMomentsGeneral (mkEffPayoffMomInp acc recU hguard) e₀)).bind fun res =>
      let recF₀ : Fin k → PriceGrid.RChart (Fin k) := fun l =>
        if hl : l ∈ acc.refundTitles then rchartOfColor res (.inl ⟨l, hl⟩) else []
      let recU₁ : PriceGrid.RChart (Fin k) := rchartOfColor res (.inr ())
      let segs₁ := recU₁.map PriceGrid.RSeg.seg
      let A₁ : Fin k → Fin k → ℝ := fun i l =>
        acc.A₀ i l + PriceGrid.RChart.rval (recF₀ l) i
      let b3Inp₁ : MeasuredGap.B3Input k :=
        { U := rchartToMGChart recU₁
          valU := fun i => PriceGrid.RChart.rval recU₁ i
          A₀ := A₁
          M₀ := acc.M₀
          G₀ := acc.G₀
          pos := acc.pos
          side := acc.side
          refundTitles := ∅
          refund := fun _ _ => 0
          rstar := 1
          Q := canonStepFn segs₁ acc.Q
          Γ := acc.Γ / 2
          τnext := acc.τnext
          e := defaultB3Tol k (acc.Γ / 2) acc.τnext }
      (MeasuredGap.relabelTree acc.buyers (concreteB3Tree b3Inp₁ recU₁)).map fun raw =>
        { G := raw.G
          M := raw.M
          grantAdd := fun l => mgChartToCIChart (rchartToMGChart (recF₀ l) ++ raw.H l)
          Cplus := mgChartToCIChart raw.Cplus
          Cminus := mgChartToCIChart raw.Cminus
          S := mgChartToCIChart (raw.Cplus ++ raw.Cminus)
          rounds := raw.rounds
          trip := raw.trip }
  else
    unconditional_b3_division acc

set_option maxHeartbeats 800000 in
/-- **Specification of Unconditional Section B.3 with Effective `w dv_i`-Mean Gap**:
Given an unspent account `acc` whose separating statistic `acc.Q` has an **effective `w dv_i`-mean**
gap `acc.Γ` (where `w = 1 - ∑_{l ∈ refundTitles} refund l ≥ rstar > 0`) and entrance shortfall at
most `(2 N^8)⁻¹ ∫_U w dv_i`, `unconditional_b3_division_effective acc` produces valid,
pairwise-disjoint `ChartsAndIntervals.Chart` title grant additions `grantAdd` and child banks
`Cplus, Cminus` partitioning `acc.U.toSet` with all Section B.3 postconditions and explicit
path-counted query bound `effPayoffCost + B3Cost`. -/
theorem unconditional_b3_division_effective_spec {n k : ℕ} (V : Fin n → CakeValuation)
    (acc : UnconditionalB3Account n k)
    (hk : 2 ≤ k)
    (hU : acc.U.Valid)
    (hevals : ∀ i : Fin k,
      acc.evals i = acc.U.segs.map (fun s => (V (acc.buyers i)).val (Set.Icc s.a s.b)))
    (hΓ0 : 0 < acc.Γ) (hΓ1 : acc.Γ ≤ 1)
    (hτ : 0 < acc.τnext)
    (hrstar0 : 0 < acc.rstar) (hrstar1 : acc.rstar ≤ 1)
    (hQ_step : ∀ s ∈ acc.U.segs, ∀ x ∈ s.toSet, acc.Q x = acc.Q s.a)
    (hQ_01 : ∀ x ∈ acc.U.toSet, 0 ≤ acc.Q x ∧ acc.Q x ≤ 1)
    (href_step : ∀ l ∈ acc.refundTitles, ∀ s ∈ acc.U.segs, ∀ x ∈ s.toSet,
      acc.refund l x = acc.refund l s.a)
    (href_nn : ∀ l ∈ acc.refundTitles, ∀ x ∈ acc.U.toSet, 0 ≤ acc.refund l x)
    (hres : ∀ x ∈ acc.U.toSet, acc.rstar ≤ 1 - ∑ l ∈ acc.refundTitles, acc.refund l x)
    (hpos_iff : ∀ i : Fin k, i ∈ acc.pos ↔ 0 < (V (acc.buyers i)).val acc.U.toSet)
    (hpos_ne : acc.pos.Nonempty)
    (hgap_eff : ∀ i ∈ acc.pos, ∀ j ∈ acc.pos,
      acc.side i = false → acc.side j = true →
      acc.Γ ≤
        effMean (V (acc.buyers j)) acc.Q
          (fun x => 1 - ∑ l ∈ acc.refundTitles, acc.refund l x) acc.U.toSet -
        effMean (V (acc.buyers i)) acc.Q
          (fun x => 1 - ∑ l ∈ acc.refundTitles, acc.refund l x) acc.U.toSet)
    (hG_pos : ∀ e ∈ acc.G₀.edges, e.1 ∈ acc.pos ∧ acc.M₀.symm e.2 ∈ acc.pos)
    (hM_open : ∀ i ∈ acc.pos, (i, acc.M₀ i) ∈ acc.G₀.edges)
    (hentry_eff : ∀ i ∈ acc.pos,
      let ideal := fun i' l' => acc.A₀ i' l' +
        if l' ∈ acc.refundTitles then
          ∫ x in acc.U.toSet, acc.refund l' x ∂(V (acc.buyers i')).measure
        else 0
      let resVal := (V (acc.buyers i)).val acc.U.toSet -
        ∑ l ∈ acc.refundTitles,
          ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure
      acc.G₀.rowShortfall ideal acc.M₀ i ≤
        (2 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * resVal ∧
      (∀ f, acc.M₀.symm f ∉ acc.pos →
        ideal i f ≤ ideal i (acc.M₀ i) +
          (2 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * resVal)) :
    let e₁ := defaultB3Tol k (acc.Γ / 2) acc.τnext
    MeasuredGap.SpecQ V
      (fun out u =>
        let fam : Fin k ⊕ Bool → Chart
          | .inl l => out.grantAdd l
          | .inr true => out.Cplus
          | .inr false => out.Cminus
        (∀ j, (fam j).Valid) ∧
        out.S.Valid ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (fam j₁).toSet (fam j₂).toSet) ∧
        (⋃ j, (fam j).toSet) = acc.U.toSet ∧
        out.S.toSet = out.Cplus.toSet ∪ out.Cminus.toSet ∧
        (∀ i, i ∉ acc.pos → out.M i = acc.M₀ i) ∧
        (∀ i ∈ acc.pos, (i, out.M i) ∈ out.G.edges) ∧
        out.G.edges ⊆ acc.G₀.edges ∧
        (∀ l, ∀ i ∈ acc.pos, ∀ j ∈ acc.pos,
          (i, l) ∈ out.G.edges → (j, l) ∈ out.G.edges → acc.side i = acc.side j) ∧
        (∀ i ∈ acc.pos,
          let vi := V (acc.buyers i)
          let F := fun l => acc.A₀ i l + vi.val (out.grantAdd l).toSet
          let ownChild := if acc.side i then out.Cplus else out.Cminus
          let oppChild := if !acc.side i then out.Cplus else out.Cminus
          (∀ l, (i, l) ∈ out.G.edges →
            F l ≤ F (out.M i) + acc.τnext * vi.val ownChild.toSet) ∧
          (∀ l, (i, l) ∈ acc.G₀.edges → (i, l) ∉ out.G.edges →
            F l + vi.val out.S.toSet < F (out.M i)) ∧
          (∀ f, acc.M₀.symm f ∉ acc.pos →
            F f + vi.val out.S.toSet < F (out.M i)) ∧
          vi.val out.S.toSet / k ≤ vi.val ownChild.toSet ∧
          (∀ l, (i, l) ∈ acc.G₀.edges →
            (∃ j ∈ acc.pos, (j, l) ∈ out.G.edges ∧ acc.side j ≠ acc.side i) →
            F l + vi.val oppChild.toSet < F (out.M i))) ∧
        (∀ i, i ∉ acc.pos → ∀ l, (V (acc.buyers i)).val (out.grantAdd l).toSet = 0) ∧
        out.rounds ≤ 4 * Nat.log 2 k + 4 ∧
        out.trip ≤ 2 * (acc.G₀.edges.card - out.G.edges.card) ∧
        u ≤ effPayoffCost k acc.Γ acc.rstar acc.refundTitles.card +
            b3CostRes k e₁ 1 0 +
            (out.rounds - 1) * b3CostRes k e₁ 1 0 +
            out.rounds * PriceGrid.b1Budget k
              (Real.log (1 / (e₁ * MeasuredGap.lamR 1)) / Real.log k) +
            b3COpt k (acc.Γ / 2) * k *
              (2 * (acc.G₀.edges.card - out.G.edges.card) + out.rounds) +
            PriceGrid.b1Budget k
              (Real.log (1 / (e₁ * (MeasuredGap.lamR 1 *
                (MeasuredGap.rhoR k (acc.Γ / 2) / 2) ^ out.rounds))) / Real.log k) +
            k * k)
      0 (unconditional_b3_division_effective acc) := by
  intro e₁
  have hk1 : 1 ≤ k := by omega
  let Vk : Fin k → CakeValuation := V ∘ acc.buyers
  set recU := accountToRChart acc
  obtain ⟨hokU, hsetU⟩ := accountToRChart_ok_and_set V acc hU hevals
  have hokU' : PriceGrid.RChart.OK V acc.buyers recU :=
    ⟨hokU.valid, hokU.disj, fun s hs i => hokU.recd s hs i⟩
  set e_rel := effRelTol k acc.Γ
  set e₀ := effPayoffTol k acc.Γ acc.rstar
  have hN8_pos : 0 < (MeasuredGap.bigN k : ℝ) ^ 8 :=
    pow_pos (MeasuredGap.bigN_pos hk1) 8
  have herel_pos : 0 < e_rel :=
    lt_min (by norm_num) (lt_min (div_pos hΓ0 (by norm_num))
      (inv_pos.mpr (mul_pos (by norm_num) hN8_pos)))
  have herel_le16 : e_rel ≤ 1 / 16 := min_le_left _ _
  have herel_leΓ : e_rel ≤ acc.Γ / 20 := (min_le_right _ _).trans (min_le_left _ _)
  have herel_leN : e_rel ≤ (8 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have herel_lt1 : e_rel < 1 := lt_of_le_of_lt herel_le16 (by norm_num)
  have he₀_pos : 0 < e₀ := mul_pos hrstar0 herel_pos
  have he₀_lt1 : e₀ < 1 := by
    change acc.rstar * e_rel < 1
    nlinarith [hrstar1, herel_lt1, herel_pos]
  have hcells_val : ∀ A : Fin recU.length, (pgSegToCell (recU.get A).seg).Valid :=
    fun A => hokU.valid _ (List.get_mem _ A)
  have hcells_disj : Pairwise (fun A B : Fin recU.length =>
      Disjoint (pgSegToCell (recU.get A).seg).toSet
        (pgSegToCell (recU.get B).seg).toSet) := by
    intro A B hne
    by_cases hlt : A < B
    · exact (List.pairwise_iff_get.mp hokU.disj) A B hlt
    · exact ((List.pairwise_iff_get.mp hokU.disj) B A
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hguard : EffPayoffGuard acc recU := ⟨hk1, he₀_pos, he₀_lt1, hcells_val, hcells_disj⟩
  unfold unconditional_b3_division_effective
  dsimp only
  rw [dite_eq_left hguard]
  set momInp := mkEffPayoffMomInp acc recU hguard
  set Idx := Fin k × ({ l : Fin k // l ∈ acc.refundTitles } ⊕ Bool)
  set D := Fintype.card Idx
  have hD_eq : D = k * (acc.refundTitles.card + 2) := by
    dsimp only [D, Idx]
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_bool]
  have hchartSet_eq : momInp.chartSet = acc.U.toSet := by
    rw [← hsetU]
    ext x
    simp only [RecordedMomentProblem.chartSet, PriceGrid.RChart.toSet, mem_iUnion]
    constructor
    · rintro ⟨A, hx⟩
      exact ⟨recU.get A, List.get_mem _ A, hx⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨A, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨A, hx⟩
  have hcompat : momInp.Compatible Vk := by
    refine ⟨fun i A => hokU.recd _ (List.get_mem _ A) i, fun i => ?_⟩
    change (if 0 < PriceGrid.RChart.rval recU i then
        1 / PriceGrid.RChart.rval recU i else 0) *
      (V (acc.buyers i)).val momInp.chartSet ≤ 1
    rw [hchartSet_eq, ← hsetU, hokU'.val_eq i]
    split_ifs with hv
    · rw [one_div_mul_cancel hv.ne']
    · rw [zero_mul]; exact zero_le_one
  have hgen := preserving_finitely_many_moments_general momInp Vk hcompat he₀_pos he₀_lt1
  have hgen_bud :
      generalMomentConstant * k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e₀)⌉₊) ≤
        effPayoffCost k acc.Γ acc.rstar acc.refundTitles.card := by
    unfold effPayoffCost
    dsimp only
    rw [← hD_eq]
  have hgen_rel := MeasuredGap.spec_relabel acc.buyers (hgen.mono_budget hgen_bud)
  refine (MeasuredGap.SpecQ.of_spec hgen_rel 0).bind
    fun res u0 ⟨⟨hvalid, _⟩, hu0⟩ => ?_
  dsimp only [RWTree.map]
  set recF₀ : Fin k → PriceGrid.RChart (Fin k) := fun l =>
    if hl : l ∈ acc.refundTitles then rchartOfColor res (.inl ⟨l, hl⟩) else []
  set recU₁ : PriceGrid.RChart (Fin k) := rchartOfColor res (.inr ())
  set segs₁ := recU₁.map PriceGrid.RSeg.seg
  set A₁ : Fin k → Fin k → ℝ := fun i l =>
    acc.A₀ i l + PriceGrid.RChart.rval (recF₀ l) i
  set b3Inp₁ : MeasuredGap.B3Input k :=
    { U := rchartToMGChart recU₁
      valU := fun i => PriceGrid.RChart.rval recU₁ i
      A₀ := A₁
      M₀ := acc.M₀
      G₀ := acc.G₀
      pos := acc.pos
      side := acc.side
      refundTitles := ∅
      refund := fun _ _ => 0
      rstar := 1
      Q := canonStepFn segs₁ acc.Q
      Γ := acc.Γ / 2
      τnext := acc.τnext
      e := e₁ }
  have hokF₀ : ∀ l, PriceGrid.RChart.OK Vk id (recF₀ l) := fun l => by
    dsimp only [recF₀]
    split_ifs with hl
    · exact rchartOfColor_ok (inp := momInp) rfl hvalid (.inl ⟨l, hl⟩)
    · exact PriceGrid.RChart.ok_nil
  have hokU₁ : PriceGrid.RChart.OK Vk id recU₁ :=
    rchartOfColor_ok (inp := momInp) rfl hvalid (.inr ())
  have hU₁_set : PriceGrid.RChart.toSet recU₁ = res.piece (.inr ()) :=
    rchartOfColor_toSet res (.inr ())
  have hU₁_chartSet : MeasuredGap.chartSet b3Inp₁.U = res.piece (.inr ()) := by
    change MeasuredGap.chartSet (rchartToMGChart recU₁) = res.piece (.inr ())
    rw [rchartToMGChart_chartSet, hU₁_set]
  have hF₀_set : ∀ l,
      MeasuredGap.chartSet (rchartToMGChart (recF₀ l)) =
        if hl : l ∈ acc.refundTitles then res.piece (.inl ⟨l, hl⟩) else ∅ := by
    intro l
    dsimp only [recF₀]
    split_ifs with hl
    · rw [rchartToMGChart_chartSet, rchartOfColor_toSet]
    · simp
  have hpiece_sub : ∀ col, res.piece col ⊆ acc.U.toSet := fun col => by
    rw [← hchartSet_eq, ← hvalid.2.2.1]
    exact subset_iUnion _ col
  -- Step-constancy of `acc.Q` and `acc.refund` on `recU` and `recU₁`
  have hQ_recU : ∀ r ∈ recU, StepConstOn acc.Q r.seg := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
    exact hQ_step _ (List.get_mem _ idx)
  have href_recU : ∀ l ∈ acc.refundTitles, ∀ r ∈ recU, StepConstOn (acc.refund l) r.seg := by
    intro l hl r hr
    rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
    exact href_step l hl _ (List.get_mem _ idx)
  have hQ_recU₁ : ∀ r ∈ recU₁, StepConstOn acc.Q r.seg :=
    rchartOfColor_stepConstOn (inp := momInp) rfl (fun _ => rfl) hvalid hQ_recU (.inr ())
  have hsegs₁_val : ∀ s ∈ segs₁, s.Valid := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    exact hokU₁.valid r hr
  have hsegs₁_disj : segs₁.Pairwise (fun s t => Disjoint s.toSet t.toSet) := by
    rw [List.pairwise_map]; exact hokU₁.disj
  have hsegs₁_union : (⋃ s ∈ segs₁, s.toSet) = res.piece (.inr ()) := by
    rw [← hU₁_set]
    ext x
    simp [segs₁, recU₁, PriceGrid.RChart.toSet]
  have hQ_segs₁ : ∀ s ∈ segs₁, StepConstOn acc.Q s := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    exact hQ_recU₁ r hr
  obtain ⟨hQ₁_in, hQ₁_out⟩ := canonStepFn_eq_on hsegs₁_disj hQ_segs₁
  have hQ₁_eqOn : Set.EqOn b3Inp₁.Q acc.Q (res.piece (.inr ())) := by
    intro x hx
    rw [← hsegs₁_union] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    exact hQ₁_in s hs x hxs
  -- Residual weight density `w` and identification of `effResValRec` via `setIntegral_rchart_of_stepConstOn`
  set w : ℝ → ℝ := fun x => 1 - ∑ l ∈ acc.refundTitles, acc.refund l x
  have hw_step_recU : ∀ r ∈ recU, StepConstOn w r.seg := by
    intro r hr x hx
    dsimp only [w]
    congr 1
    refine Finset.sum_congr rfl fun l hl => href_recU l hl r hr x hx
  have hQw_step_recU : ∀ r ∈ recU, StepConstOn (fun x => acc.Q x * w x) r.seg := by
    intro r hr x hx
    dsimp only
    rw [hQ_recU r hr x hx, hw_step_recU r hr x hx]
  have list_map_sum_eq_fin_sum :
      ∀ {α : Type} (L : List α) (f : α → ℝ),
        (L.map f).sum = ∑ A : Fin L.length, f (L.get A) := by
    intro α L f
    induction L with
    | nil => simp
    | cons a L' ih =>
        rw [List.map_cons, List.sum_cons, ih]
        exact (Fin.sum_univ_succ (fun A : Fin (a :: L').length => f ((a :: L').get A))).symm
  have href_int : ∀ (i : Fin k), ∀ l ∈ acc.refundTitles,
      (∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure) =
        ∑ A : Fin recU.length, acc.refund l (recU.get A).seg.a * (recU.get A).rv i := by
    intro i l hl
    obtain ⟨hI, _⟩ := setIntegral_rchart_of_stepConstOn hokU' (href_recU l hl) i
    rw [← hsetU, hI, list_map_sum_eq_fin_sum recU]
  have hw_int : ∀ i : Fin k,
      (∫ x in acc.U.toSet, w x ∂(V (acc.buyers i)).measure) = effResValRec acc recU i ∧
      IntegrableOn w acc.U.toSet (V (acc.buyers i)).measure ∧
      effResValRec acc recU i =
        (V (acc.buyers i)).val acc.U.toSet -
          ∑ l ∈ acc.refundTitles, ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure := by
    intro i
    obtain ⟨hIw, hint_w⟩ := setIntegral_rchart_of_stepConstOn hokU' hw_step_recU i
    rw [hsetU] at hIw hint_w
    have hIw' : (∫ x in acc.U.toSet, w x ∂(V (acc.buyers i)).measure) =
        effResValRec acc recU i := by
      rw [hIw, list_map_sum_eq_fin_sum recU]
      rfl
    have hval_sum : (V (acc.buyers i)).val acc.U.toSet = ∑ A : Fin recU.length, (recU.get A).rv i := by
      rw [← hsetU, hokU'.val_eq i, PriceGrid.RChart.rval, list_map_sum_eq_fin_sum recU]
    have href_sum :
        (∑ l ∈ acc.refundTitles, ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure) =
          ∑ A : Fin recU.length,
            (∑ l ∈ acc.refundTitles, acc.refund l (recU.get A).seg.a) * (recU.get A).rv i := by
      calc (∑ l ∈ acc.refundTitles, ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure)
          = ∑ l ∈ acc.refundTitles,
              ∑ A : Fin recU.length, acc.refund l (recU.get A).seg.a * (recU.get A).rv i :=
            Finset.sum_congr rfl fun l hl => href_int i l hl
        _ = ∑ A : Fin recU.length,
              ∑ l ∈ acc.refundTitles, acc.refund l (recU.get A).seg.a * (recU.get A).rv i :=
            Finset.sum_comm
        _ = ∑ A : Fin recU.length,
              (∑ l ∈ acc.refundTitles, acc.refund l (recU.get A).seg.a) * (recU.get A).rv i :=
            Finset.sum_congr rfl fun A _ => (Finset.sum_mul _ _ _).symm
    have heff_eq :
        effResValRec acc recU i =
          (V (acc.buyers i)).val acc.U.toSet -
            ∑ l ∈ acc.refundTitles, ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure := by
      unfold effResValRec
      rw [hval_sum, href_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => by ring
    exact ⟨hIw', hint_w, heff_eq⟩
  -- Lower bound `acc.rstar * v_i(U) ≤ s_i` and positivity of `s_i = effResValRec acc recU i`
  have hs_ge : ∀ i : Fin k, acc.rstar * (V (acc.buyers i)).val acc.U.toSet ≤ effResValRec acc recU i := by
    intro i
    have hval_sum : (V (acc.buyers i)).val acc.U.toSet = ∑ A : Fin recU.length, (recU.get A).rv i := by
      rw [← hsetU, hokU'.val_eq i, PriceGrid.RChart.rval, list_map_sum_eq_fin_sum recU]
    unfold effResValRec
    rw [hval_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    set c_seg := pgSegToCell (recU.get A).seg
    have hc_val : (⟨c_seg.a, c_seg.b, c_seg.rc⟩ : ChartSeg).Valid := hcells_val A
    cases hne : segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩
    · have hemp : (recU.get A).seg.toSet = ∅ := by
        rw [← pgSegToCell_toSet]
        exact toSet_eq_empty_of_segNonempty_false hc_val hne
      have hrv0 : (recU.get A).rv i = 0 := by
        rw [hokU'.recd _ (List.get_mem _ A) i, hemp, (V (acc.buyers i)).val_empty]
      rw [hrv0, mul_zero, mul_zero]
    · have ha_mem : c_seg.a ∈ c_seg.toSet := (segNonempty_true_iff hc_val).mp hne
      have ha_U : (recU.get A).seg.a ∈ acc.U.toSet := by
        rw [← hchartSet_eq]
        exact Set.mem_iUnion.mpr ⟨A, ha_mem⟩
      have hrv_nn : 0 ≤ (recU.get A).rv i := by
        rw [hokU'.recd _ (List.get_mem _ A) i]
        exact (V (acc.buyers i)).val_nonneg _
      exact mul_le_mul_of_nonneg_right (hres _ ha_U) hrv_nn
  have hs_pos : ∀ i ∈ acc.pos, 0 < effResValRec acc recU i := fun i hi =>
    lt_of_lt_of_le (mul_pos hrstar0 ((hpos_iff i).mp hi)) (hs_ge i)
  -- Pointwise identification of `momInp.rateFn` and `momInp.weightFn` on `momInp.chartSet`
  set ev : Idx ≃ Fin D := Fintype.equivFin Idx
  have hrate_on : ∀ (A : Fin recU.length) {x : ℝ}, x ∈ (momInp.cells A).toSet →
      (∀ l : { l : Fin k // l ∈ acc.refundTitles },
        momInp.rateFn (.inl l) x = acc.refund l.1 x) ∧
      momInp.rateFn (.inr ()) x = w x := by
    intro A x hx
    set c_seg := pgSegToCell (recU.get A).seg
    have hc_val : (⟨c_seg.a, c_seg.b, c_seg.rc⟩ : ChartSeg).Valid := hcells_val A
    have hne : segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩ = true := by
      cases h : segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩
      · exfalso
        exact Set.notMem_empty x (toSet_eq_empty_of_segNonempty_false hc_val h ▸ hx)
      · rfl
    have hca_mem : c_seg.a ∈ c_seg.toSet := (segNonempty_true_iff hc_val).mp hne
    have hca_U : c_seg.a ∈ acc.U.toSet := by
      rw [← hchartSet_eq]; exact Set.mem_iUnion.mpr ⟨A, hca_mem⟩
    have hx_seg : x ∈ (recU.get A).seg.toSet := by
      simpa [momInp, mkEffPayoffMomInp, pgSegToCell_toSet] using hx
    have hsum_coe :
        (∑ l : { l : Fin k // l ∈ acc.refundTitles }, acc.refund l.1 c_seg.a) =
          ∑ l ∈ acc.refundTitles, acc.refund l c_seg.a :=
      Finset.sum_coe_sort acc.refundTitles (fun l => acc.refund l c_seg.a)
    have hcond :
        (segNonempty ⟨c_seg.a, c_seg.b, c_seg.rc⟩ &&
          decide (∀ l : { l : Fin k // l ∈ acc.refundTitles }, 0 ≤ acc.refund l.1 c_seg.a) &&
          decide ((∑ l : { l : Fin k // l ∈ acc.refundTitles }, acc.refund l.1 c_seg.a) ≤ 1)) =
        true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hne, fun l => href_nn l.1 l.2 _ hca_U⟩, ?_⟩
      rw [hsum_coe]
      have := hres _ hca_U
      linarith
    refine ⟨fun l => ?_, ?_⟩
    · rw [momInp.rateFn_eq_on_cell (.inl l) A hx]
      change effPayoffRate₀ acc c_seg (.inl l) = acc.refund l.1 x
      unfold effPayoffRate₀
      rw [ite_eq_left hcond]
      exact (href_recU l.1 l.2 _ (List.get_mem _ A) x hx_seg).symm
    · rw [momInp.rateFn_eq_on_cell (.inr ()) A hx]
      change effPayoffRate₀ acc c_seg (.inr ()) = w x
      unfold effPayoffRate₀
      rw [ite_eq_left hcond]
      dsimp only
      rw [hsum_coe]
      exact (hw_step_recU _ (List.get_mem _ A) x hx_seg).symm
  -- Moment error consequences for every `i ∈ acc.pos`
  have hrow_mom : ∀ i ∈ acc.pos,
      let s := effResValRec acc recU i
      let ideal := fun l' => acc.A₀ i l' +
        if l' ∈ acc.refundTitles then
          ∫ x in acc.U.toSet, acc.refund l' x ∂(V (acc.buyers i)).measure
        else 0
      (∀ l : Fin k, |A₁ i l - ideal l| ≤ e_rel * s) ∧
      |(V (acc.buyers i)).val (res.piece (.inr ())) - s| ≤ e_rel * s ∧
      |(∫ x in res.piece (.inr ()), acc.Q x ∂(V (acc.buyers i)).measure) -
        effMean (V (acc.buyers i)) acc.Q w acc.U.toSet * s| ≤ e_rel * s := by
    intro i hi s ideal
    have hs := hs_pos i hi
    have hv_pos : 0 < (V (acc.buyers i)).val acc.U.toSet := (hpos_iff i).mp hi
    have hrval_U : PriceGrid.RChart.rval recU i = (V (acc.buyers i)).val acc.U.toSet := by
      rw [← hsetU, hokU'.val_eq i]
    have hsc : momInp.rowScale i = 1 / (V (acc.buyers i)).val acc.U.toSet := by
      change (if 0 < PriceGrid.RChart.rval recU i then
          1 / PriceGrid.RChart.rval recU i else 0) = 1 / (V (acc.buyers i)).val acc.U.toSet
      rw [hrval_U, ite_eq_left hv_pos]
    have he₀_v_le : e₀ * (V (acc.buyers i)).val acc.U.toSet ≤ e_rel * s := by
      change (acc.rstar * e_rel) * (V (acc.buyers i)).val acc.U.toSet ≤ e_rel * s
      calc (acc.rstar * e_rel) * (V (acc.buyers i)).val acc.U.toSet
          = e_rel * (acc.rstar * (V (acc.buyers i)).val acc.U.toSet) := by ring
        _ ≤ e_rel * s := mul_le_mul_of_nonneg_left (hs_ge i) herel_pos.le
    have herr_idx : ∀ q : { l : Fin k // l ∈ acc.refundTitles } ⊕ Bool,
        let r := ev (i, q)
        |(∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V (acc.buyers i)).measure) -
         (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
              ∂(V (acc.buyers i)).measure)| ≤
          e_rel * s := by
      intro q r
      have hraw := hvalid.2.2.2.2.2.2.2.2.2 r
      have hbuyers : momInp.buyers = id := rfl
      have hmr : momInp.momentReader r = i := by
        dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
      rw [hbuyers, hmr] at hraw
      dsimp only [Vk, Function.comp_apply, id] at hraw
      rw [hsc, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hv_pos),
        one_div_mul_eq_div, div_le_iff₀ hv_pos] at hraw
      exact hraw.trans he₀_v_le
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp only [A₁, ideal, recF₀]
      by_cases hl : l ∈ acc.refundTitles
      · rw [dite_eq_left hl, ite_eq_left hl]
        have hrval :
            PriceGrid.RChart.rval (rchartOfColor res (.inl ⟨l, hl⟩)) i =
              (V (acc.buyers i)).val (res.piece (.inl ⟨l, hl⟩)) := by
          have h := (rchartOfColor_ok (inp := momInp) rfl hvalid (.inl ⟨l, hl⟩)).val_eq i
          rw [rchartOfColor_toSet] at h
          exact h.symm
        rw [hrval]
        have heq_sub :
            (acc.A₀ i l + (V (acc.buyers i)).val (res.piece (.inl ⟨l, hl⟩))) -
              (acc.A₀ i l + ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure) =
            (V (acc.buyers i)).val (res.piece (.inl ⟨l, hl⟩)) -
              ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure := by ring
        rw [heq_sub]
        have hraw := herr_idx (.inl ⟨l, hl⟩)
        let r := ev (i, .inl ⟨l, hl⟩)
        have hcol : momInp.momentColor r = .inl ⟨l, hl⟩ := by
          dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
        have hw1_on : ∀ (A : Fin recU.length), momInp.weightVal r A = 1 := fun A => by
          dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
        have hI1 :
            (∫ x in res.piece (momInp.momentColor r),
              momInp.weightFn r x ∂(V (acc.buyers i)).measure) =
              (V (acc.buyers i)).val (res.piece (.inl ⟨l, hl⟩)) := by
          rw [hcol]
          have hc1 : Set.EqOn (momInp.weightFn r) (fun _ => (1 : ℝ))
              (res.piece (.inl ⟨l, hl⟩)) := by
            intro x hx
            have hx_ch : x ∈ momInp.chartSet := hchartSet_eq.symm ▸ hpiece_sub _ hx
            obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx_ch
            rw [momInp.weightFn_eq_on_cell r A hxA, hw1_on A]
          rw [setIntegral_congr_fun (hvalid.1 _).measurableSet hc1]
          simp [CakeValuation.val, Measure.real]
        have hI2 :
            (∫ x in momInp.chartSet,
              (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
                ∂(V (acc.buyers i)).measure) =
              ∫ x in acc.U.toSet, acc.refund l x ∂(V (acc.buyers i)).measure := by
          rw [hcol]
          have hc2 : Set.EqOn
              (fun x => momInp.rateFn (.inl ⟨l, hl⟩) x * momInp.weightFn r x)
              (acc.refund l) momInp.chartSet := by
            intro x hx
            dsimp only
            obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
            rw [(hrate_on A hxA).1 ⟨l, hl⟩, momInp.weightFn_eq_on_cell r A hxA, hw1_on A, mul_one]
          rw [setIntegral_congr_fun momInp.measurableSet_chartSet hc2, hchartSet_eq]
        change |(∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V (acc.buyers i)).measure) -
          (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
              ∂(V (acc.buyers i)).measure)| ≤
          e_rel * s at hraw
        rwa [hI1, hI2] at hraw
      · rw [dite_eq_right hl, ite_eq_right hl]
        simp only [PriceGrid.RChart.rval, List.map_nil, List.sum_nil, add_zero, sub_self, abs_zero]
        exact mul_nonneg herel_pos.le hs.le
    · have hraw := herr_idx (.inr false)
      let r := ev (i, .inr false)
      have hcol : momInp.momentColor r = .inr () := by
        dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
      have hw1_on : ∀ (A : Fin recU.length), momInp.weightVal r A = 1 := fun A => by
        dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
      have hI1 :
          (∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V (acc.buyers i)).measure) =
            (V (acc.buyers i)).val (res.piece (.inr ())) := by
        rw [hcol]
        have hc1 : Set.EqOn (momInp.weightFn r) (fun _ => (1 : ℝ)) (res.piece (.inr ())) := by
          intro x hx
          have hx_ch : x ∈ momInp.chartSet := hchartSet_eq.symm ▸ hpiece_sub _ hx
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx_ch
          rw [momInp.weightFn_eq_on_cell r A hxA, hw1_on A]
        rw [setIntegral_congr_fun (hvalid.1 _).measurableSet hc1]
        simp [CakeValuation.val, Measure.real]
      have hI2 :
          (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
              ∂(V (acc.buyers i)).measure) = s := by
        rw [hcol]
        have hc2 : Set.EqOn
            (fun x => momInp.rateFn (.inr ()) x * momInp.weightFn r x)
            w momInp.chartSet := by
          intro x hx
          dsimp only
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
          rw [(hrate_on A hxA).2, momInp.weightFn_eq_on_cell r A hxA, hw1_on A, mul_one]
        rw [setIntegral_congr_fun momInp.measurableSet_chartSet hc2, hchartSet_eq,
          (hw_int i).1]
      change |(∫ x in res.piece (momInp.momentColor r),
          momInp.weightFn r x ∂(V (acc.buyers i)).measure) -
        (∫ x in momInp.chartSet,
          (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
            ∂(V (acc.buyers i)).measure)| ≤
        e_rel * s at hraw
      rwa [hI1, hI2] at hraw
    · have hraw := herr_idx (.inr true)
      let r := ev (i, .inr true)
      have hcol : momInp.momentColor r = .inr () := by
        dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
      have hwQ_on : ∀ {x : ℝ}, x ∈ momInp.chartSet → momInp.weightFn r x = acc.Q x := by
        intro x hx
        obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
        rw [momInp.weightFn_eq_on_cell r A hxA]
        have h1 : momInp.weightVal r A = max 0 (min 1 (acc.Q (recU.get A).seg.a)) := by
          dsimp [momInp, mkEffPayoffMomInp, r]; rw [ev.symm_apply_apply]
        rw [h1]
        have hx_seg : x ∈ (recU.get A).seg.toSet := by
          simpa [momInp, mkEffPayoffMomInp, pgSegToCell_toSet] using hxA
        have hx_U : x ∈ acc.U.toSet := hchartSet_eq ▸ hx
        rw [← hQ_recU _ (List.get_mem _ A) x hx_seg]
        obtain ⟨hQ0, hQ1⟩ := hQ_01 x hx_U
        rw [min_eq_right hQ1, max_eq_right hQ0]
      have hI1 :
          (∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V (acc.buyers i)).measure) =
            ∫ x in res.piece (.inr ()), acc.Q x ∂(V (acc.buyers i)).measure := by
        rw [hcol]
        refine setIntegral_congr_fun (hvalid.1 _).measurableSet fun x hx =>
          hwQ_on (hchartSet_eq.symm ▸ hpiece_sub _ hx)
      have hI2 :
          (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
              ∂(V (acc.buyers i)).measure) =
            effMean (V (acc.buyers i)) acc.Q w acc.U.toSet * s := by
        rw [hcol]
        have hc2 : Set.EqOn
            (fun x => momInp.rateFn (.inr ()) x * momInp.weightFn r x)
            (fun x => acc.Q x * w x) momInp.chartSet := by
          intro x hx
          dsimp only
          obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp hx
          rw [(hrate_on A hxA).2, hwQ_on hx, mul_comm]
        rw [setIntegral_congr_fun momInp.measurableSet_chartSet hc2, hchartSet_eq]
        unfold effMean
        rw [(hw_int i).1]
        exact (div_mul_cancel₀ _ hs.ne').symm
      change |(∫ x in res.piece (momInp.momentColor r),
          momInp.weightFn r x ∂(V (acc.buyers i)).measure) -
        (∫ x in momInp.chartSet,
          (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
            ∂(V (acc.buyers i)).measure)| ≤
        e_rel * s at hraw
      rwa [hI1, hI2] at hraw
  -- Apply `MeasuredGap.condMean_perturb` on `res.piece (.inr ())` for every `i ∈ acc.pos`
  have hperturb : ∀ i ∈ acc.pos,
      (15 / 16 : ℝ) * effResValRec acc recU i ≤ (V (acc.buyers i)).val (res.piece (.inr ())) ∧
      |MeasuredGap.qMean (V (acc.buyers i)) acc.Q (res.piece (.inr ())) -
        effMean (V (acc.buyers i)) acc.Q w acc.U.toSet| ≤ acc.Γ / 4 := by
    intro i hi
    set s := effResValRec acc recU i
    have hs := hs_pos i hi
    obtain ⟨_, hm, hI⟩ := hrow_mom i hi
    -- Show `0 ≤ effMean ≤ 1`
    have hw_int_i : IntegrableOn w acc.U.toSet (V (acc.buyers i)).measure := (hw_int i).2.1
    have hQw_int_i :
        IntegrableOn (fun x => acc.Q x * w x) acc.U.toSet (V (acc.buyers i)).measure := by
      have h := (setIntegral_rchart_of_stepConstOn hokU' hQw_step_recU i).2
      rwa [hsetU] at h
    have hμ0 : 0 ≤ effMean (V (acc.buyers i)) acc.Q w acc.U.toSet := by
      unfold effMean
      rw [(hw_int i).1]
      refine div_nonneg
        (MeasureTheory.setIntegral_nonneg acc.U.measurableSet_toSet fun x hx => ?_) hs.le
      exact mul_nonneg (hQ_01 x hx).1 (le_trans hrstar0.le (hres x hx))
    have hμ1 : effMean (V (acc.buyers i)) acc.Q w acc.U.toSet ≤ 1 := by
      unfold effMean
      rw [(hw_int i).1, div_le_one hs, ← (hw_int i).1]
      refine MeasureTheory.setIntegral_mono_on hQw_int_i hw_int_i acc.U.measurableSet_toSet
        fun x hx => ?_
      have hw_nn : 0 ≤ w x := le_trans hrstar0.le (hres x hx)
      calc acc.Q x * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right (hQ_01 x hx).2 hw_nn
        _ = w x := one_mul _
    have hm1 : |(V (acc.buyers i)).val (res.piece (.inr ())) - 1 * s| ≤ e_rel * s := by
      simpa using hm
    have hI1 : |(∫ x in res.piece (.inr ()), acc.Q x ∂(V (acc.buyers i)).measure) -
        1 * effMean (V (acc.buyers i)) acc.Q w acc.U.toSet * s| ≤ e_rel * s := by
      simpa using hI
    obtain ⟨hlb, herr⟩ := MeasuredGap.condMean_perturb hs herel_pos.le herel_lt1 hμ0 hμ1 hm1 hI1
    refine ⟨?_, ?_⟩
    · have : (15 / 16 : ℝ) ≤ 1 - e_rel := by linarith [herel_le16]
      exact (mul_le_mul_of_nonneg_right this hs.le).trans hlb
    · unfold MeasuredGap.qMean MeasuredGap.qInt
      refine herr.trans ?_
      have h1 : (15 / 16 : ℝ) ≤ 1 - e_rel := by linarith [herel_le16]
      calc 2 * e_rel / (1 - e_rel)
          ≤ 2 * (acc.Γ / 20) / (15 / 16) := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            nlinarith [herel_leΓ, herel_pos]
        _ ≤ acc.Γ / 4 := by linarith
  -- Build `MeasuredGap.B3Hyp Vk b3Inp₁`
  have hyp₁ : MeasuredGap.B3Hyp Vk b3Inp₁ := by
    refine
      { k_ge := hk
        adm := defaultB3Tol_admissible hk1 (div_pos hΓ0 (by norm_num))
          (show acc.Γ / 2 ≤ 1 by linarith [hΓ1]) hτ
        U_valid := rchartToMGChart_valid hokU₁
        valU := fun i => by
          change PriceGrid.RChart.rval recU₁ i =
            (Vk i).val (MeasuredGap.chartSet (rchartToMGChart recU₁))
          rw [rchartToMGChart_chartSet]
          exact (hokU₁.val_eq i).symm
        Q_stat := by
          have hQ₁_def : b3Inp₁.Q = canonStepFn segs₁ acc.Q := rfl
          rw [hQ₁_def]
          refine ⟨measurable_canonStepFn segs₁ acc.Q, fun x => ?_, fun x => ?_⟩
          · by_cases hx : x ∈ (⋃ s ∈ segs₁, s.toSet)
            · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
              rw [hQ₁_in s hs x hxs]
              exact (hQ_01 x (hpiece_sub (.inr ()) (hsegs₁_union ▸ hx))).1
            · rw [hQ₁_out x hx]
          · by_cases hx : x ∈ (⋃ s ∈ segs₁, s.toSet)
            · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
              rw [hQ₁_in s hs x hxs]
              exact (hQ_01 x (hpiece_sub (.inr ()) (hsegs₁_union ▸ hx))).2
            · rw [hQ₁_out x hx]; exact zero_le_one
        Q_step := isStepFn_canonStepFn segs₁ acc.Q
        rstar_pos := zero_lt_one
        rstar_le := le_rfl
        refund_ok := fun _ => ⟨measurable_const, MeasuredGap.isStepFn_zero, fun _ => le_rfl⟩
        refund_zero := fun _ _ _ => rfl
        residual := fun _ _ => by change (1 : ℝ) ≤ 1 - ∑ _l : Fin k, (0 : ℝ); simp
        pos_iff := fun i => by
          rw [hU₁_chartSet]
          constructor
          · intro hi
            exact lt_of_lt_of_le (mul_pos (by norm_num) (hs_pos i hi)) (hperturb i hi).1
          · intro hv1_pos
            exact (hpos_iff i).mpr
              (lt_of_lt_of_le hv1_pos ((V (acc.buyers i)).val_mono (hpiece_sub (.inr ()))))
        pos_ne := hpos_ne
        gap := fun i hi j hj hsi hsj => by
          rw [hU₁_chartSet]
          have hmean_eq : ∀ m : Fin k,
              MeasuredGap.qMean (V (acc.buyers m)) b3Inp₁.Q (res.piece (.inr ())) =
                MeasuredGap.qMean (V (acc.buyers m)) acc.Q (res.piece (.inr ())) := by
            intro m
            unfold MeasuredGap.qMean MeasuredGap.qInt
            rw [setIntegral_congr_fun (hvalid.1 (.inr ())).measurableSet hQ₁_eqOn]
          dsimp only [Vk, Function.comp_apply]
          rw [hmean_eq j, hmean_eq i]
          have hgi := abs_le.mp (hperturb i hi).2
          have hgj := abs_le.mp (hperturb j hj).2
          have hg0 := hgap_eff i hi j hj hsi hsj
          change acc.Γ / 2 ≤ _
          linarith
        G_pos := hG_pos
        M_open := hM_open
        entry := fun i hi => by
          have hideal_eq : MeasuredGap.idealTable Vk b3Inp₁ = A₁ := by
            ext i' l'
            unfold MeasuredGap.idealTable
            change A₁ i' l' + ∫ _x in MeasuredGap.chartSet b3Inp₁.U, (0 : ℝ) ∂_ = A₁ i' l'
            rw [MeasureTheory.integral_zero, add_zero]
          have hres_eq : MeasuredGap.residualVal Vk b3Inp₁ i =
              (V (acc.buyers i)).val (res.piece (.inr ())) := by
            unfold MeasuredGap.residualVal
            rw [hU₁_chartSet]
            change (V (acc.buyers i)).val (res.piece (.inr ())) -
              ∑ _l : Fin k, ∫ _x in res.piece (.inr ()), (0 : ℝ) ∂_ = _
            simp only [MeasureTheory.integral_zero, Finset.sum_const_zero, sub_zero]
          rw [hideal_eq, hres_eq]
          change acc.G₀.rowShortfall A₁ acc.M₀ i ≤
            ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * (V (acc.buyers i)).val (res.piece (.inr ()))
          set s := effResValRec acc recU i
          have hs := hs_pos i hi
          have hv1_lb := (hperturb i hi).1
          obtain ⟨hA_err, _, _⟩ := hrow_mom i hi
          have he_in := (hentry_eff i hi).1
          rw [← (hw_int i).2.2] at he_in
          unfold BipOpenGraph.rowShortfall
          split_ifs with hne
          · refine Finset.sup'_le _ _ fun l hl => ?_
            have h_in_l :=
              (acc.G₀.sub_le_rowShortfall _ acc.M₀ (acc.G₀.mem_neighbors.mp hl)).trans he_in
            have hel := (abs_le.mp (hA_err l)).2
            have heM := (abs_le.mp (hA_err (acc.M₀ i))).1
            have he0_s : 2 * (e_rel * s) ≤ (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s := by
              have h1 : 2 * e_rel ≤ (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
                have h2 : 2 * (8 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ =
                    (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
                  field_simp; ring
                linarith [herel_leN]
              nlinarith [hs]
            have h34 :
                (2 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s +
                  (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s ≤
                ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * ((15 / 16 : ℝ) * s) := by
              have hNinv_pos : 0 < ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := inv_pos.mpr hN8_pos
              have h_alg :
                  (2 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s +
                    (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s =
                  ((3 / 4 : ℝ) * s) * ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
                field_simp; ring
              rw [h_alg]
              nlinarith [hs, hNinv_pos]
            have h15 :
                ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * ((15 / 16 : ℝ) * s) ≤
                  ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
                    (V (acc.buyers i)).val (res.piece (.inr ())) :=
              mul_le_mul_of_nonneg_left hv1_lb (inv_pos.mpr hN8_pos).le
            linarith
          · exact mul_nonneg (inv_pos.mpr hN8_pos).le ((V (acc.buyers i)).val_nonneg _)
        frozen_entry := fun i hi f hf => by
          have hideal_eq : ∀ l', MeasuredGap.idealTable Vk b3Inp₁ i l' = A₁ i l' := by
            intro l'
            unfold MeasuredGap.idealTable
            change A₁ i l' + ∫ _x in MeasuredGap.chartSet b3Inp₁.U, (0 : ℝ) ∂_ = A₁ i l'
            rw [MeasureTheory.integral_zero, add_zero]
          have hres_eq : MeasuredGap.residualVal Vk b3Inp₁ i =
              (V (acc.buyers i)).val (res.piece (.inr ())) := by
            unfold MeasuredGap.residualVal
            rw [hU₁_chartSet]
            change (V (acc.buyers i)).val (res.piece (.inr ())) -
              ∑ _l : Fin k, ∫ _x in res.piece (.inr ()), (0 : ℝ) ∂_ = _
            simp only [MeasureTheory.integral_zero, Finset.sum_const_zero, sub_zero]
          have hM0_eq : b3Inp₁.M₀ = acc.M₀ := rfl
          rw [hM0_eq, hideal_eq f, hideal_eq (acc.M₀ i), hres_eq]
          set s := effResValRec acc recU i
          have hs := hs_pos i hi
          have hv1_lb := (hperturb i hi).1
          obtain ⟨hA_err, _, _⟩ := hrow_mom i hi
          have he_fr := (hentry_eff i hi).2 f hf
          rw [← (hw_int i).2.2] at he_fr
          have hef := (abs_le.mp (hA_err f)).2
          have heM := (abs_le.mp (hA_err (acc.M₀ i))).1
          have he0_s : 2 * (e_rel * s) ≤ (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s := by
            have h1 : 2 * e_rel ≤ (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
              have h2 : 2 * (8 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ =
                  (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
                field_simp; ring
              linarith [herel_leN]
            nlinarith [hs]
          have h34 :
              (2 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s +
                (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s ≤
              ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * ((15 / 16 : ℝ) * s) := by
            have hNinv_pos : 0 < ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := inv_pos.mpr hN8_pos
            have h_alg :
                (2 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s +
                  (4 * (MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * s =
                ((3 / 4 : ℝ) * s) * ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
              field_simp; ring
            rw [h_alg]
            nlinarith [hs, hNinv_pos]
          have h15 :
              ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * ((15 / 16 : ℝ) * s) ≤
                ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
                  (V (acc.buyers i)).val (res.piece (.inr ())) :=
            mul_le_mul_of_nonneg_left hv1_lb (inv_pos.mpr hN8_pos).le
          linarith }
  have hQ₁_recU₁ : ∀ r ∈ recU₁, StepConstOn b3Inp₁.Q r.seg := by
    intro r hr
    exact canonStepFn_stepConstOn hsegs₁_val hsegs₁_disj hQ_segs₁ r.seg (List.mem_map_of_mem hr)
  have href₁_recU₁ : ∀ l ∈ b3Inp₁.refundTitles, ∀ r ∈ recU₁, StepConstOn (b3Inp₁.refund l) r.seg := by
    intro l hl
    exact absurd hl (Finset.notMem_empty l)
  have hcore := concreteB3Tree_specQ hyp₁ hokU₁ rfl hQ₁_recU₁ href₁_recU₁
  have hrel := MeasuredGap.specQ_relabel acc.buyers hcore
  have hshift :
      ∀ {α : Type} {post : α → ℕ → Prop} {t : RWTree n α},
        MeasuredGap.SpecQ V post 0 t →
        MeasuredGap.SpecQ V (fun x u => ∃ u', post x u' ∧ u = u0 + u') u0 t := by
    intro α post t ht
    have hgen_shift :
        ∀ {c : ℕ} {t : RWTree n α},
          MeasuredGap.SpecQ V post c t →
          MeasuredGap.SpecQ V (fun x u => ∃ u', post x u' ∧ u = u0 + u') (u0 + c) t := by
      intro c t hspec
      induction hspec with
      | pure hp => exact .pure ⟨_, hp, rfl⟩
      | eval ha hab hb _ ih =>
          rw [← Nat.add_assoc] at ih
          exact .eval ha hab hb ih
      | cut ha ha1 ht' ht1 _ ih =>
          exact .cut ha ha1 ht' ht1 fun b h1 h2 h3 => by
            simpa [Nat.add_assoc] using ih b h1 h2 h3
    simpa using hgen_shift ht
  refine (hshift hrel).bind fun raw u_tot ⟨u1, hpost, hu_eq⟩ => .pure ?_
  obtain ⟨htrip_le, hq_amort⟩ := MeasuredGap.b3_queries_amortized hpost
  -- Physical disjointness and set union of `F₀ l ++ raw.H l`, `raw.Cplus`, `raw.Cminus`
  have hH_sub_U₁ : ∀ j : Fin k ⊕ Bool,
      MeasuredGap.chartSet (MeasuredGap.outFam raw j) ⊆ res.piece (.inr ()) := by
    intro j
    rw [← hU₁_chartSet, ← hpost.phys.2.2]
    exact subset_iUnion (fun j' => MeasuredGap.chartSet (MeasuredGap.outFam raw j')) j
  have hF₀_H_disj : ∀ l : Fin k,
      Disjoint (MeasuredGap.chartSet (rchartToMGChart (recF₀ l)))
        (MeasuredGap.chartSet (raw.H l)) := by
    intro l
    rw [hF₀_set l]
    split_ifs with hl
    · exact (hvalid.2.1 (by simp : (Sum.inl ⟨l, hl⟩ :
        { l // l ∈ acc.refundTitles } ⊕ Unit) ≠ .inr ())).mono_right (hH_sub_U₁ (.inl l))
    · simp
  have hF₀_H_valid : ∀ l : Fin k,
      MeasuredGap.ChartValid (rchartToMGChart (recF₀ l) ++ raw.H l) := fun l =>
    MeasuredGap.chartValid_append (rchartToMGChart_valid (hokF₀ l))
      (hpost.phys.1 (.inl l)) (hF₀_H_disj l)
  have hSp_valid : MeasuredGap.ChartValid (raw.Cplus ++ raw.Cminus) :=
    MeasuredGap.chartValid_append (hpost.phys.1 (.inr true)) (hpost.phys.1 (.inr false))
      (hpost.phys.2.1 (.inr true) (.inr false) (by simp))
  have hCplus_set : (mgChartToCIChart raw.Cplus).toSet = MeasuredGap.chartSet raw.Cplus :=
    mgChartToCIChart_toSet (hpost.phys.1 (.inr true))
  have hCminus_set : (mgChartToCIChart raw.Cminus).toSet = MeasuredGap.chartSet raw.Cminus :=
    mgChartToCIChart_toSet (hpost.phys.1 (.inr false))
  have hS_set : (mgChartToCIChart (raw.Cplus ++ raw.Cminus)).toSet =
      MeasuredGap.chartSet raw.S := by
    rw [mgChartToCIChart_toSet hSp_valid, MeasuredGap.chartSet_append, ← hpost.S_eq]
  have hgrant_set : ∀ l : Fin k,
      (mgChartToCIChart (rchartToMGChart (recF₀ l) ++ raw.H l)).toSet =
        (if hl : l ∈ acc.refundTitles then res.piece (.inl ⟨l, hl⟩) else ∅) ∪
          MeasuredGap.chartSet (raw.H l) := by
    intro l
    rw [mgChartToCIChart_toSet (hF₀_H_valid l), MeasuredGap.chartSet_append, hF₀_set l]
  have hfam_set : ∀ j : Fin k ⊕ Bool,
      ((match j with
        | .inl l => mgChartToCIChart (rchartToMGChart (recF₀ l) ++ raw.H l)
        | .inr true => mgChartToCIChart raw.Cplus
        | .inr false => mgChartToCIChart raw.Cminus) : Chart).toSet =
      (match j with
       | .inl l => if hl : l ∈ acc.refundTitles then res.piece (.inl ⟨l, hl⟩) else ∅
       | .inr _ => ∅) ∪
      MeasuredGap.chartSet (MeasuredGap.outFam raw j) := by
    rintro (l | b)
    · exact hgrant_set l
    · cases b
      · rw [empty_union]; exact hCminus_set
      · rw [empty_union]; exact hCplus_set
  refine ⟨?_, mgChartToCIChart_valid hSp_valid, ?_, ?_, ?_, hpost.M_fix, hpost.M_open,
    hpost.G_sub, hpost.not_mixed, ?_, ?_, hpost.rounds_log, ?_, ?_⟩
  · rintro (l | b)
    · exact mgChartToCIChart_valid (hF₀_H_valid l)
    · cases b
      · exact mgChartToCIChart_valid (hpost.phys.1 (.inr false))
      · exact mgChartToCIChart_valid (hpost.phys.1 (.inr true))
  · intro j₁ j₂ hne
    rw [hfam_set j₁, hfam_set j₂]
    have hF_disj_out : ∀ (j : Fin k ⊕ Bool) (j' : Fin k ⊕ Bool),
        Disjoint
          (match j with
           | .inl l => if hl : l ∈ acc.refundTitles then res.piece (.inl ⟨l, hl⟩) else ∅
           | .inr _ => ∅)
          (MeasuredGap.chartSet (MeasuredGap.outFam raw j')) := by
      rintro (l | _) j'
      · dsimp only
        split_ifs with hl
        · exact (hvalid.2.1 (by simp : (Sum.inl ⟨l, hl⟩ :
            { l // l ∈ acc.refundTitles } ⊕ Unit) ≠ .inr ())).mono_right (hH_sub_U₁ j')
        · simp
      · simp
    refine Disjoint.union_left ?_ ?_
    · refine Disjoint.union_right ?_ (hF_disj_out j₁ j₂)
      rcases j₁ with l₁ | _ <;> rcases j₂ with l₂ | _ <;> dsimp only
      · split_ifs with h1 h2
        · refine hvalid.2.1 fun heq => hne ?_
          cases heq; rfl
        · simp
        · simp
        · simp
      · simp
      · simp
      · simp
    · refine Disjoint.union_right (hF_disj_out j₂ j₁).symm (hpost.phys.2.1 j₁ j₂ hne)
  · have hcov :
        (⋃ j : Fin k ⊕ Bool,
          ((match j with
            | .inl l => mgChartToCIChart (rchartToMGChart (recF₀ l) ++ raw.H l)
            | .inr true => mgChartToCIChart raw.Cplus
            | .inr false => mgChartToCIChart raw.Cminus) : Chart).toSet) = acc.U.toSet := by
      simp_rw [hfam_set]
      rw [iUnion_union_distrib, hpost.phys.2.2, hU₁_chartSet, ← hchartSet_eq, ← hvalid.2.2.1]
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨j, hx⟩ | hx)
        · rcases j with l | _
          · dsimp only at hx
            split_ifs at hx with hl
            · exact ⟨.inl ⟨l, hl⟩, hx⟩
            · exact hx.elim
          · exact hx.elim
        · exact ⟨.inr (), hx⟩
      · rintro ⟨⟨l, hl⟩ | ⟨⟩, hx⟩
        · left; refine ⟨.inl l, ?_⟩; dsimp only; rw [dite_eq_left hl]; exact hx
        · right; exact hx
    exact hcov
  · rw [hS_set, hCplus_set, hCminus_set, hpost.S_eq]
  · intro i hi
    have hrow := hpost.rows i hi
    have hown_set :
        (if acc.side i then mgChartToCIChart raw.Cplus else mgChartToCIChart raw.Cminus).toSet =
          MeasuredGap.chartSet (MeasuredGap.childOf raw (b3Inp₁.side i)) := by
      dsimp [b3Inp₁, MeasuredGap.childOf]
      cases acc.side i
      · exact hCminus_set
      · exact hCplus_set
    have hopp_set :
        (if !acc.side i then mgChartToCIChart raw.Cplus else mgChartToCIChart raw.Cminus).toSet =
          MeasuredGap.chartSet (MeasuredGap.childOf raw (!b3Inp₁.side i)) := by
      dsimp [b3Inp₁, MeasuredGap.childOf]
      cases acc.side i
      · exact hCplus_set
      · exact hCminus_set
    have hF_eq : ∀ l,
        acc.A₀ i l +
          (V (acc.buyers i)).val
            (mgChartToCIChart (rchartToMGChart (recF₀ l) ++ raw.H l)).toSet =
        MeasuredGap.finalScore Vk b3Inp₁ raw i l := by
      intro l
      have hvalF : (V (acc.buyers i)).val (PriceGrid.RChart.toSet (recF₀ l)) =
          PriceGrid.RChart.rval (recF₀ l) i := (hokF₀ l).val_eq i
      rw [mgChartToCIChart_toSet (hF₀_H_valid l), MeasuredGap.chartSet_append,
        (V (acc.buyers i)).val_union_disjoint (hF₀_H_disj l)
          (MeasuredGap.measurableSet_chartSet _),
        rchartToMGChart_chartSet, hvalF, ← add_assoc]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      dsimp only
      rw [hF_eq l, hF_eq (raw.M i), hown_set]
      have h1 := hrow.open_regret l hl
      have h2 := hrow.child_regret
      exact h1.trans (add_le_add le_rfl h2)
    · intro l hl1 hl2
      dsimp only
      rw [hF_eq l, hF_eq (raw.M i), hS_set]
      exact hrow.closed_margin l hl1 hl2
    · intro f hf
      dsimp only
      rw [hF_eq f, hF_eq (raw.M i), hS_set]
      exact hrow.frozen_margin f hf
    · dsimp only
      rw [hS_set, hown_set]
      exact hrow.child_value
    · intro l hl hex
      dsimp only
      rw [hF_eq l, hF_eq (raw.M i), hopp_set]
      exact hrow.cross_guard l hl hex
  · intro i hi l
    dsimp only
    have hnull : (V (acc.buyers i)).val (MeasuredGap.chartSet (raw.H l)) = 0 :=
      hpost.null_rows i hi l
    rw [mgChartToCIChart_toSet (hF₀_H_valid l), MeasuredGap.chartSet_append,
      (V (acc.buyers i)).val_union_disjoint (hF₀_H_disj l)
        (MeasuredGap.measurableSet_chartSet _),
      hnull, add_zero, hF₀_set l]
    split_ifs with hl
    · have h0 : (V (acc.buyers i)).val acc.U.toSet = 0 := by
        by_contra hne0
        exact hi ((hpos_iff i).mpr
          (lt_of_le_of_ne ((V (acc.buyers i)).val_nonneg _) (Ne.symm hne0)))
      exact le_antisymm
        (((V (acc.buyers i)).val_mono (hpiece_sub (.inl ⟨l, hl⟩))).trans_eq h0)
        ((V (acc.buyers i)).val_nonneg _)
    · exact (V (acc.buyers i)).val_empty
  · simpa [MeasuredGap.eCl] using htrip_le
  · dsimp only
    rw [hu_eq]
    have hq1 :
        u1 ≤ b3CostRes k e₁ 1 0 +
          (raw.rounds - 1) * b3CostRes k e₁ 1 0 +
          raw.rounds * PriceGrid.b1Budget k (MeasuredGap.bL b3Inp₁) +
          b3COpt k (acc.Γ / 2) * k *
            (2 * (acc.G₀.edges.card - raw.G.edges.card) + raw.rounds) +
          PriceGrid.b1Budget k (MeasuredGap.bZ b3Inp₁ raw.rounds) + k * k := by
      simpa [b3Inp₁, MeasuredGap.eCl] using hq_amort
    have hbL_eq :
        MeasuredGap.bL b3Inp₁ = Real.log (1 / (e₁ * MeasuredGap.lamR 1)) / Real.log k := rfl
    have hbZ_eq :
        MeasuredGap.bZ b3Inp₁ raw.rounds =
          Real.log (1 / (e₁ * (MeasuredGap.lamR 1 *
            (MeasuredGap.rhoR k (acc.Γ / 2) / 2) ^ raw.rounds))) / Real.log k := rfl
    rw [hbL_eq, hbZ_eq] at hq1
    have hu0' : u0 ≤ effPayoffCost k acc.Γ acc.rstar acc.refundTitles.card := by omega
    omega
end UnconditionalB3

/-! ## Section 3: Unconditional B.1/B.4 Rounding, B.3 Callback, and Step-Aware Division Controller -/

section StepPhysicalDivision

/-- Step-aware basis-selection contract: extends `PhysicalDivision.SelOKOn` by recording that
every selected basis function is a step function on the chart `L`. -/
def StepSelOKOn {Color : Type} (order : List Color) (f : Color → ℝ → ℝ)
    (sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ))
    (Bc : Color → ℕ) : Prop :=
  PhysicalDivision.SelOKOn order f sel Bc ∧
  ∀ (c c' : Color) (rest : List Color) (L : List (PhysicalDivision.Piece Color)),
    (c :: c' :: rest) <:+ order →
    PhysicalDivision.GeoOK L →
    (∀ l, PhysicalDivision.StepOn L (f l)) →
    ∀ g ∈ sel (c :: c' :: rest) L, PhysicalDivision.StepOn L g

/-- `PhysicalDivision.cramerSel` satisfies `StepSelOKOn` with the per-step basis sizes of
Section B.1 (`d₀ + |Exc| + 2` on exceptional colors, `d₀ + 2` thereafter). -/
theorem stepSelOKOn_cramerSel_of_dim {Color : Type} [DecidableEq Color]
    {f : Color → ℝ → ℝ} (hf : ∀ l y, 0 ≤ f l y)
    (Exc : Finset Color) {d₀ : ℕ} (w : Fin d₀ → ℝ → ℝ)
    (hw : ∀ l, l ∉ Exc → ∃ a : Fin d₀ → ℝ, ∀ y, f l y = ∑ t, a t * w t y)
    {order : List Color} (hord : PhysicalDivision.ExcFirst Exc order) :
    StepSelOKOn order f (PhysicalDivision.cramerSel f)
      (fun c => if c ∈ Exc then d₀ + Exc.card + 2 else d₀ + 2) := by
  refine ⟨PhysicalDivision.selOKOn_cramerSel_of_dim hf Exc w hw hord, ?_⟩
  intro c c' rest L _ _ hstep g hg
  change g ∈ (PhysicalDivision.cramerCols f (c' :: rest) L).toList.map
    (PhysicalDivision.cramerCol f (c' :: rest)) at hg
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
  exact PhysicalDivision.pdC_cramerCol_step hstep (c' :: rest) j

/-- The sequential color target `P.target J c` is a step function on any chart where every rate
`P.f l` is a step function. -/
lemma stepOn_b1Target {k : ℕ} {Color : Type}
    (P : PhysicalDivision.B1Params k Color) (J : List Color) (c : Color)
    {L : List (PhysicalDivision.Piece Color)}
    (hstep : ∀ l, PhysicalDivision.StepOn L (P.f l)) :
    PhysicalDivision.StepOn L (P.target J c) := by
  intro s hs y hy
  have hfn : (fun l => P.f l y) = (fun l => P.f l s.lo) :=
    funext fun l => hstep l s hs y hy
  simp only [PhysicalDivision.B1Params.target, hfn]

/-- Step-aware single-color binary rounding contract for Section B.1 (`res:A.5`):
identical to `PhysicalDivision.RoundingSpec` with the invariants present at the `b1Body` call site
(`inp.basis.length ≤ Bmax` and step-constancy of `inp.p` and `g ∈ inp.basis` on `geo inp.chart`). -/
def StepRoundingSpec {k : ℕ} {Color : Type}
    (V : Fin k → CakeValuation)
    (oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut)
    (Adm : ℕ → Prop) (Bmax : ℕ) (cost ends : ℕ → ℕ → ℕ) (eF : ℝ) : Prop :=
  ∀ inp : PhysicalDivision.RoundIn k Color,
    PhysicalDivision.ChartOK V inp.chart →
    Adm inp.readers.card →
    inp.basis.length ≤ Bmax →
    PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) inp.p →
    (∀ g ∈ inp.basis, PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) g) →
    (∀ y, 0 ≤ inp.p y ∧ inp.p y ≤ 1) →
    (∀ g ∈ inp.basis, ∀ y, |g y| ≤ 1) →
    RWTree.Spec V
      (fun out =>
        out.cuts.length ≤ ends inp.basis.length inp.readers.card ∧
        ∀ ρ ∈ inp.readers, ∀ g ∈ inp.basis,
          |PhysicalDivision.stepSum V ρ
              (PhysicalDivision.testFun g inp.p out.pick)
              (PhysicalDivision.refineGeo (PhysicalDivision.geo inp.chart) out.cuts)| ≤
            eF / 4 * (V ρ).val (PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart)))
      (cost inp.basis.length inp.readers.card)
      (oracle inp)

/-! ### 3.1 Moment-Rounding Bridge for Single-Color Binary Grants -/

/-- Non-degeneracy guard for building a `RecordedMomentProblem` from `RoundIn`:
valid disjoint chart geometry together with nonempty remaining pieces, basis, and readers. -/
def StepRoundGuard {k : ℕ} {Color : Type} (inp : PhysicalDivision.RoundIn k Color) : Prop :=
  PhysicalDivision.GeoOK (PhysicalDivision.geo inp.chart) ∧
  inp.chart.filter (fun s => s.1.own.isNone) ≠ [] ∧
  inp.basis ≠ [] ∧
  inp.readers.Nonempty

/-- Canonical index equivalence `(Fin B × Fin R) × Fin 2 ≃ Fin (B * R * 2)` for `+`/`-` basis-reader
moment pairs. -/
def stepMomEquiv (B R : ℕ) : (Fin B × Fin R) × Fin 2 ≃ Fin (B * R * 2) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- Construct the binary (`Color = Bool`) `RecordedMomentProblem` for one step of Section B.1. -/
noncomputable def mkStepRoundMomInp {k : ℕ} {Color : Type}
    (inp : PhysicalDivision.RoundIn k Color) (hG : StepRoundGuard inp) :
    let remL := inp.chart.filter (fun s => s.1.own.isNone)
    let B := inp.basis.length
    let R := inp.readers.toList.length
    RecordedMomentProblem k k remL.length (B * R * 2) Bool :=
  let remL := inp.chart.filter (fun s => s.1.own.isNone)
  let B := inp.basis.length
  let rdL := inp.readers.toList
  let R := rdL.length
  let ev := stepMomEquiv B R
  let vTot : Fin k → ℝ := fun i => (inp.chart.map (fun s => s.2 i)).sum
  { buyers := id
    rowScale := fun i => if 0 < vTot i then 1 / vTot i else 0
    hscale_nn := fun i => by
      split_ifs with h
      · exact div_nonneg zero_le_one h.le
      · exact le_rfl
    cells := fun A => ⟨(remL.get A).1.lo, (remL.get A).1.hi, false⟩
    hcells_valid := fun A => by
      have hmem : (remL.get A).1 ∈ PhysicalDivision.geo inp.chart :=
        List.mem_map_of_mem (List.mem_of_mem_filter (List.get_mem remL A))
      have hv := hG.1.1 _ hmem
      exact ⟨hv.1, hv.2.1.le, hv.2.2⟩
    hcells_disj := fun A₁ A₂ hne => by
      have hpw_rem : (remL.map Prod.fst).Pairwise (fun s t => Disjoint s.set t.set) :=
        hG.1.2.sublist ((List.filter_sublist).map Prod.fst)
      have hget : ∀ A : Fin remL.length,
          (remL.map Prod.fst).get (Fin.cast (List.length_map Prod.fst).symm A) = (remL.get A).1 := by
        intro A; simp
      by_cases hlt : A₁ < A₂
      · have hd := (List.pairwise_iff_get.mp hpw_rem)
          (Fin.cast (List.length_map Prod.fst).symm A₁)
          (Fin.cast (List.length_map Prod.fst).symm A₂) (by simpa using hlt)
        simpa [ChartCell.toSet, PhysicalDivision.Piece.set, hget] using hd
      · have hgt : A₂ < A₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hd := (List.pairwise_iff_get.mp hpw_rem)
          (Fin.cast (List.length_map Prod.fst).symm A₂)
          (Fin.cast (List.length_map Prod.fst).symm A₁) (by simpa using hgt)
        simpa [ChartCell.toSet, PhysicalDivision.Piece.set, hget] using hd.symm
    rate₀ := fun A c =>
      let p0 := max 0 (min 1 (inp.p (remL.get A).1.lo))
      if c then p0 else 1 - p0
    hrate_nn := fun A c => by
      dsimp only
      have h0 : 0 ≤ max 0 (min 1 (inp.p (remL.get A).1.lo)) := le_max_left 0 _
      have h1 : max 0 (min 1 (inp.p (remL.get A).1.lo)) ≤ 1 :=
        max_le zero_le_one (min_le_left 1 _)
      cases c
      · change 0 ≤ 1 - max 0 (min 1 (inp.p (remL.get A).1.lo)); linarith
      · exact h0
    hrate_sum := fun A => by
      simp
    hD_pos := by
      have hB : 1 ≤ B := List.length_pos_iff.mpr hG.2.2.1
      have hR : 1 ≤ R := by
        dsimp only [R, rdL]
        rw [Finset.length_toList]
        exact Finset.card_pos.mpr hG.2.2.2
      nlinarith
    momentColor := fun _ => true
    momentReader := fun r => rdL.get (ev.symm r).1.2
    weightVal := fun r A =>
      let g := inp.basis.get (ev.symm r).1.1
      let x := (remL.get A).1.lo
      if (ev.symm r).2.val = 0 then
        max 0 (min 1 (max (g x) 0))
      else
        max 0 (min 1 (max (-g x) 0))
    hweight_mem := fun r A => by
      dsimp only
      split_ifs <;> exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    initVal := fun i A => (remL.get A).2 i }

lemma mkStepRoundMomInp_chartSet {k : ℕ} {Color : Type}
    (inp : PhysicalDivision.RoundIn k Color) (hG : StepRoundGuard inp) :
    (mkStepRoundMomInp inp hG).chartSet =
      PhysicalDivision.ownSet none (PhysicalDivision.geo inp.chart) := by
  ext x
  simp only [RecordedMomentProblem.chartSet, mkStepRoundMomInp, ChartCell.toSet,
    Bool.false_eq_true, ↓reduceIte, PhysicalDivision.ownSet, PhysicalDivision.geo,
    PhysicalDivision.Piece.set, Set.mem_iUnion, List.mem_map]
  constructor
  · rintro ⟨A, hx⟩
    have hmem := List.get_mem (inp.chart.filter (fun s => s.1.own.isNone)) A
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmem
    exact ⟨_, ⟨_, hm1, rfl⟩, Option.isNone_iff_eq_none.mp hm2, hx⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hnone, hx⟩
    have hmem : s ∈ inp.chart.filter (fun s => s.1.own.isNone) :=
      List.mem_filter.mpr ⟨hs, Option.isNone_iff_eq_none.mpr hnone⟩
    obtain ⟨A, hA⟩ := List.mem_iff_get.mp hmem
    refine ⟨A, ?_⟩
    rw [List.get_eq_getElem] at hA
    simpa [hA] using hx

lemma mkStepRoundMomInp_compatible {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {inp : PhysicalDivision.RoundIn k Color}
    (hOK : PhysicalDivision.ChartOK V inp.chart) (hG : StepRoundGuard inp) :
    (mkStepRoundMomInp inp hG).Compatible V ∧
    (∀ c : Bool, ((mkStepRoundMomInp inp hG).readersOfColor c).card ≤ inp.readers.card) := by
  have hvTot : ∀ i : Fin k,
      (inp.chart.map (fun s => s.2 i)).sum =
        (V i).val (PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart)) := by
    intro i
    rw [PhysicalDivision.val_chartSet V i hOK.1, PhysicalDivision.geo, List.map_map]
    congr 1
    exact List.map_congr_left fun s hs => hOK.2 s hs i
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i A
    have hmem := List.mem_of_mem_filter
      (List.get_mem (inp.chart.filter (fun s => s.1.own.isNone)) A)
    exact hOK.2 _ hmem i
  · intro i
    change (if 0 < (inp.chart.map (fun s => s.2 i)).sum then
        1 / (inp.chart.map (fun s => s.2 i)).sum else 0) *
      (V i).val (mkStepRoundMomInp inp hG).chartSet ≤ 1
    rw [mkStepRoundMomInp_chartSet, hvTot i]
    have hle : (V i).val (PhysicalDivision.ownSet none (PhysicalDivision.geo inp.chart)) ≤
        (V i).val (PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart)) :=
      (V i).val_mono (PhysicalDivision.ownSet_subset_chartSet none _)
    split_ifs with hpos
    · rw [one_div_mul_eq_div, div_le_one hpos]
      exact hle
    · rw [zero_mul]; exact zero_le_one
  · intro c
    have hsub : (mkStepRoundMomInp inp hG).readersOfColor c ⊆ inp.readers := by
      intro i hi
      simp only [RecordedMomentProblem.readersOfColor, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      obtain ⟨r, rfl, -⟩ := hi
      dsimp only [mkStepRoundMomInp]
      exact Finset.mem_toList.mp (List.get_mem inp.readers.toList _)
    exact Finset.card_le_card hsub

open Classical in
/-- Smallest element of `S` strictly greater than `y` (defaulting to `y + 1` if none exists). -/
noncomputable def nextEndGt (S : Finset ℝ) (y : ℝ) : ℝ :=
  let Sgt := S.filter (fun z => y < z)
  if h : Sgt.Nonempty then Sgt.min' h else y + 1

open Classical in
/-- Convert a binary `MomentRoundingResult` into `PhysicalDivision.RoundOut` by taking the newly
created public boundaries as `cuts` and testing midpoint membership in `res.piece true`. -/
noncomputable def roundOutOfMomResult {k M₀ D : ℕ}
    (momInp : RecordedMomentProblem k k M₀ D Bool)
    (res : MomentRoundingResult k M₀ Bool) : PhysicalDivision.RoundOut :=
  let S := momInp.origEndpoints ∪ res.newBoundaries
  { cuts := res.newBoundaries.toList
    pick := fun y => decide ((y + nextEndGt S y) / 2 ∈ res.piece true) }

private lemma cutGeo_none_ends {Color : Type}
    {L : List (PhysicalDivision.Piece Color)} (hL : PhysicalDivision.GeoOK L)
    {S : Finset ℝ} (x : ℝ)
    (hend : ∀ s ∈ L, s.own = none → s.lo ∈ S ∧ s.hi ∈ S)
    (hno : ∀ s ∈ L, s.own = none → ∀ z ∈ S, ¬ (s.lo < z ∧ z < s.hi)) :
    (∀ t ∈ PhysicalDivision.cutGeo L x, t.own = none →
      t.lo ∈ insert x S ∧ t.hi ∈ insert x S) ∧
    (∀ t ∈ PhysicalDivision.cutGeo L x, t.own = none →
      ∀ z ∈ insert x S, ¬ (t.lo < z ∧ z < t.hi)) := by
  refine ⟨?_, ?_⟩
  · intro t ht hto
    obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
    have hso : s.own = none := (PhysicalDivision.splitGeo_own hts).symm.trans hto
    obtain ⟨hslo, hshi⟩ := hend s hs hso
    unfold PhysicalDivision.splitGeo at hts
    split_ifs at hts with hsp
    · rcases List.mem_pair.mp hts with rfl | rfl
      · exact ⟨Finset.mem_insert_of_mem hslo, Finset.mem_insert_self x S⟩
      · exact ⟨Finset.mem_insert_self x S, Finset.mem_insert_of_mem hshi⟩
    · rw [List.mem_singleton.mp hts]
      exact ⟨Finset.mem_insert_of_mem hslo, Finset.mem_insert_of_mem hshi⟩
  · intro t ht hto z hz
    obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
    have hso : s.own = none := (PhysicalDivision.splitGeo_own hts).symm.trans hto
    have hsv := hL.1 s hs
    have htv := PhysicalDivision.splitGeo_valid hsv hts
    have hsub := PhysicalDivision.splitGeo_subset hts
    have hlo_ge : s.lo ≤ t.lo := (hsub (PhysicalDivision.Piece.lo_mem htv)).1
    have hhi_le : t.hi ≤ s.hi := by
      by_contra hnot
      push Not at hnot
      have htlo_lt : t.lo < s.hi := (hsub (PhysicalDivision.Piece.lo_mem htv)).2
      have hmem : s.hi ∈ t.set := ⟨htlo_lt.le, hnot⟩
      exact (hsub hmem).2.false
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · unfold PhysicalDivision.splitGeo at hts
      split_ifs at hts with hsp
      · rcases List.mem_pair.mp hts with rfl | rfl <;> intro hcon <;> linarith [hcon.1, hcon.2]
      · rw [List.mem_singleton.mp hts]
        intro hcon
        exact hsp ⟨hso, hcon.1, hcon.2⟩
    · intro hcon
      exact hno s hs hso z hzS ⟨lt_of_le_of_lt hlo_ge hcon.1, lt_of_lt_of_le hcon.2 hhi_le⟩

private lemma refineGeo_none_ends {Color : Type} :
    ∀ (cuts : List ℝ) {L : List (PhysicalDivision.Piece Color)},
      PhysicalDivision.GeoOK L →
      ∀ {S : Finset ℝ},
        (∀ s ∈ L, s.own = none → s.lo ∈ S ∧ s.hi ∈ S) →
        (∀ s ∈ L, s.own = none → ∀ z ∈ S, ¬ (s.lo < z ∧ z < s.hi)) →
        (∀ t ∈ PhysicalDivision.refineGeo L cuts, t.own = none →
          t.lo ∈ S ∪ cuts.toFinset ∧ t.hi ∈ S ∪ cuts.toFinset) ∧
        (∀ t ∈ PhysicalDivision.refineGeo L cuts, t.own = none →
          ∀ z ∈ S ∪ cuts.toFinset, ¬ (t.lo < z ∧ z < t.hi))
  | [], L, _, S, hend, hno => by
      simp only [PhysicalDivision.refineGeo_nil, List.toFinset_nil, Finset.union_empty]
      exact ⟨hend, hno⟩
  | x :: xs, L, hL, S, hend, hno => by
      obtain ⟨hend1, hno1⟩ := cutGeo_none_ends hL x hend hno
      obtain ⟨hend2, hno2⟩ := refineGeo_none_ends xs (PhysicalDivision.geoOK_cutGeo hL x) hend1 hno1
      have hset : insert x S ∪ xs.toFinset = S ∪ (x :: xs).toFinset := by
        ext z; simp
      rw [← hset]
      exact ⟨hend2, hno2⟩

private lemma setIntegral_ownSet_none_inter {k : ℕ} {Color : Type}
    (V : Fin k → CakeValuation) (ρ : Fin k)
    {Y : Set ℝ} (hY : MeasurableSet Y) (f c : ℝ → ℝ) :
    ∀ {M : List (PhysicalDivision.Piece Color)}, PhysicalDivision.GeoOK M →
      (∀ t ∈ M, t.own = none → ∀ x ∈ t.set ∩ Y, f x = c t.lo) →
      IntegrableOn f (PhysicalDivision.ownSet none M ∩ Y) (V ρ).measure ∧
      (∫ x in PhysicalDivision.ownSet none M ∩ Y, f x ∂(V ρ).measure) =
        (M.map fun t => if t.own.isNone then c t.lo * (V ρ).val (t.set ∩ Y) else 0).sum
  | [], _, _ => by simp [IntegrableOn]
  | t :: rest, hM, hfc => by
      obtain ⟨ihI, ihE⟩ := setIntegral_ownSet_none_inter V ρ hY f c hM.tail
        (fun s hs => hfc s (List.mem_cons_of_mem t hs))
      rw [PhysicalDivision.ownSet_cons, Set.union_inter_distrib_right]
      by_cases hto : t.own = none
      · have his : t.own.isNone = true := Option.isNone_iff_eq_none.mpr hto
        have hhead_eq : (⋃ (_ : t.own = none), t.set) ∩ Y = t.set ∩ Y := by simp [hto]
        rw [hhead_eq]
        have hmeas_tY : MeasurableSet (t.set ∩ Y) := t.measurableSet.inter hY
        have hmeas_rY : MeasurableSet (PhysicalDivision.ownSet none rest ∩ Y) :=
          (PhysicalDivision.measurableSet_ownSet none rest).inter hY
        have hdisj : Disjoint (t.set ∩ Y) (PhysicalDivision.ownSet none rest ∩ Y) :=
          (hM.disjoint_head.mono_right
            (PhysicalDivision.ownSet_subset_chartSet none rest)).mono
            Set.inter_subset_left Set.inter_subset_left
        have heqOn : Set.EqOn f (fun _ => c t.lo) (t.set ∩ Y) :=
          fun x hx => hfc t List.mem_cons_self hto x hx
        have htI : IntegrableOn f (t.set ∩ Y) (V ρ).measure :=
          (integrableOn_const (C := c t.lo) (measure_ne_top _ _)).congr_fun heqOn.symm hmeas_tY
        refine ⟨htI.union ihI, ?_⟩
        rw [setIntegral_union hdisj hmeas_rY htI ihI, ihE,
          setIntegral_congr_fun hmeas_tY heqOn, setIntegral_const,
          List.map_cons, List.sum_cons, ite_eq_left his]
        simp [CakeValuation.val, smul_eq_mul, mul_comm]
      · have his : t.own.isNone = false :=
          Bool.eq_false_iff.mpr fun h => hto (Option.isNone_iff_eq_none.mp h)
        have hhead_eq : (⋃ (_ : t.own = none), t.set) ∩ Y = ∅ := by simp [hto]
        rw [hhead_eq, Set.empty_union]
        refine ⟨ihI, ?_⟩
        rw [List.map_cons, List.sum_cons, ite_eq_right (Bool.eq_false_iff.mp his), zero_add, ihE]

/-- Core accuracy & boundary-count theorem translating `MomentRoundingResult` (`ValidResult`) into
`PhysicalDivision.RoundOut` test sums on `refineGeo (geo inp.chart) out.cuts`. -/
lemma roundOutOfMomResult_spec {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {inp : PhysicalDivision.RoundIn k Color}
    (hOK : PhysicalDivision.ChartOK V inp.chart) (hG : StepRoundGuard inp)
    (hp_step : PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) inp.p)
    (hg_step : ∀ g ∈ inp.basis, PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) g)
    (hp01 : ∀ y, 0 ≤ inp.p y ∧ inp.p y ≤ 1)
    (hg01 : ∀ g ∈ inp.basis, ∀ y, |g y| ≤ 1)
    {eF : ℝ} (_heF : 0 ≤ eF)
    {res : MomentRoundingResult k (inp.chart.filter (fun s => s.1.own.isNone)).length Bool}
    (hvalid : (mkStepRoundMomInp inp hG).ValidResult V (eF / 8) res) :
    let out := roundOutOfMomResult (mkStepRoundMomInp inp hG) res
    out.cuts.length = res.newBoundaries.card ∧
    ∀ ρ ∈ inp.readers, ∀ g ∈ inp.basis,
      |PhysicalDivision.stepSum V ρ
          (PhysicalDivision.testFun g inp.p out.pick)
          (PhysicalDivision.refineGeo (PhysicalDivision.geo inp.chart) out.cuts)| ≤
        eF / 4 * (V ρ).val (PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart)) := by
  classical
  let momInp := mkStepRoundMomInp inp hG
  let out := roundOutOfMomResult momInp res
  have hcuts_len : out.cuts.length = res.newBoundaries.card := Finset.length_toList _
  refine ⟨hcuts_len, ?_⟩
  let remL := inp.chart.filter (fun s => s.1.own.isNone)
  let L₀ := PhysicalDivision.geo inp.chart
  let L' := PhysicalDivision.refineGeo L₀ out.cuts
  have hL'_ok : PhysicalDivision.GeoOK L' := PhysicalDivision.geoOK_refineGeo out.cuts hOK.1
  let S : Finset ℝ := momInp.origEndpoints ∪ res.newBoundaries
  have hcuts_fin : out.cuts.toFinset = res.newBoundaries := by
    ext z; simp [out, roundOutOfMomResult]
  -- Step 1: Original endpoints lie in `momInp.origEndpoints` and never strictly split `L₀`
  have hend₀ : ∀ s ∈ L₀, s.own = none →
      s.lo ∈ momInp.origEndpoints ∧ s.hi ∈ momInp.origEndpoints := by
    intro s hs hso
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    have hmem : p ∈ remL := List.mem_filter.mpr ⟨hp, Option.isNone_iff_eq_none.mpr hso⟩
    obtain ⟨A, hA⟩ := List.mem_iff_get.mp hmem
    have ha := momInp.mem_origEndpoints_a A
    have hb := momInp.mem_origEndpoints_b A
    change (remL.get A).1.lo ∈ momInp.origEndpoints at ha
    change (remL.get A).1.hi ∈ momInp.origEndpoints at hb
    rw [hA] at ha hb
    exact ⟨ha, hb⟩
  have hno₀ : ∀ s ∈ L₀, s.own = none →
      ∀ z ∈ momInp.origEndpoints, ¬ (s.lo < z ∧ z < s.hi) := by
    intro s hs _ z hz ⟨h1, h2⟩
    simp only [RecordedMomentProblem.origEndpoints, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hz
    obtain ⟨A, hzA⟩ := hz
    let u := (remL.get A).1
    have hu_a : (momInp.cells A).a = u.lo := rfl
    have hu_b : (momInp.cells A).b = u.hi := rfl
    have hu_mem : u ∈ L₀ :=
      List.mem_map_of_mem (List.mem_of_mem_filter (List.get_mem remL A))
    have huv : u.Valid := hOK.1.1 u hu_mem
    by_cases hus : u = s
    · rcases hzA with rfl | rfl
      · rw [hu_a, hus] at h1; exact lt_irrefl _ h1
      · rw [hu_b, hus] at h2; exact lt_irrefl _ h2
    · have hdisj : Disjoint u.set s.set := hOK.1.disjoint_of_ne hu_mem hs hus
      rcases hzA with rfl | rfl
      · rw [hu_a] at h1 h2
        have hulo : u.lo ∈ u.set := PhysicalDivision.Piece.lo_mem huv
        have hulo_s : u.lo ∈ s.set := ⟨h1.le, h2⟩
        exact Set.disjoint_left.mp hdisj hulo hulo_s
      · rw [hu_b] at h1 h2
        let m := (max u.lo s.lo + u.hi) / 2
        have hm_gt : max u.lo s.lo < u.hi := max_lt huv.2.1 h1
        have hm_u : m ∈ u.set := ⟨by dsimp [m]; linarith [le_max_left u.lo s.lo],
          by dsimp [m]; linarith⟩
        have hm_s : m ∈ s.set := ⟨by dsimp [m]; linarith [le_max_right u.lo s.lo],
          by dsimp [m]; linarith⟩
        exact Set.disjoint_left.mp hdisj hm_u hm_s
  obtain ⟨hend', hno'⟩ := refineGeo_none_ends out.cuts hOK.1 hend₀ hno₀
  rw [hcuts_fin] at hend' hno'
  -- Step 2: For every `t ∈ L'` with `t.own = none`, `nextEndGt S t.lo = t.hi` and
  -- `(V ρ).val (t.set ∩ res.piece true) = (if out.pick t.lo then 1 else 0) * (V ρ).val t.set`
  have hY_meas : MeasurableSet (res.piece true) := (hvalid.1 true).measurableSet
  have hY_sub : res.piece true ⊆ momInp.chartSet := by
    rw [← hvalid.2.2.1]
    exact Set.subset_iUnion _ true
  have hown_L' : PhysicalDivision.ownSet none L' = momInp.chartSet := by
    rw [PhysicalDivision.ownSet_refineGeo, mkStepRoundMomInp_chartSet]
  have hpiece_val : ∀ (ρ : Fin k), ∀ t ∈ L', t.own = none →
      (V ρ).val (t.set ∩ res.piece true) =
        (if out.pick t.lo then 1 else 0) * (V ρ).val t.set := by
    intro ρ t ht hto
    have htv : t.Valid := hL'_ok.1 t ht
    have hthi_S : t.hi ∈ S := (hend' t ht hto).2
    have hno_t : ∀ z ∈ S, ¬ (t.lo < z ∧ z < t.hi) := hno' t ht hto
    have hnext : nextEndGt S t.lo = t.hi := by
      unfold nextEndGt
      dsimp only
      set Sgt := S.filter (fun z => t.lo < z)
      have hhi_mem : t.hi ∈ Sgt := Finset.mem_filter.mpr ⟨hthi_S, htv.2.1⟩
      have hne : Sgt.Nonempty := ⟨t.hi, hhi_mem⟩
      rw [dite_eq_left hne]
      have hmin_mem := Finset.min'_mem Sgt hne
      obtain ⟨hmin_S, hmin_gt⟩ := Finset.mem_filter.mp hmin_mem
      have hmin_le : Sgt.min' hne ≤ t.hi := Finset.min'_le Sgt t.hi hhi_mem
      exact le_antisymm hmin_le (le_of_not_gt fun hlt => hno_t _ hmin_S ⟨hmin_gt, hlt⟩)
    set m := (t.lo + t.hi) / 2
    have hm_ioo : m ∈ Set.Ioo t.lo t.hi := ⟨by dsimp [m]; linarith [htv.2.1],
      by dsimp [m]; linarith [htv.2.1]⟩
    have hpick_eq : out.pick t.lo = decide (m ∈ res.piece true) := by
      dsimp only [out, roundOutOfMomResult, m]
      rw [hnext]
    have ht_sub_mom : t.set ⊆ momInp.chartSet := by
      rw [← hown_L']
      intro y hy
      simp only [PhysicalDivision.ownSet, Set.mem_iUnion]
      exact ⟨t, ht, hto, hy⟩
    have hm_mom : m ∈ momInp.chartSet := ht_sub_mom ⟨hm_ioo.1.le, hm_ioo.2⟩
    rw [← hvalid.2.2.1, Set.mem_iUnion] at hm_mom
    obtain ⟨c₀, hmc₀⟩ := hm_mom
    simp only [MomentRoundingResult.piece, Set.mem_iUnion, List.mem_filter] at hmc₀
    obtain ⟨a, ⟨ha_mem, ha_col⟩, hm_a⟩ := hmc₀
    obtain ⟨ha_S, hb_S⟩ := hvalid.2.2.2.2.2.2.2.1 a ha_mem
    have ha_bounds : a.cell.a ≤ m ∧ m ≤ a.cell.b := by
      unfold ChartCell.toSet at hm_a
      split_ifs at hm_a
      · exact hm_a
      · exact ⟨hm_a.1, hm_a.2.le⟩
    have ha_le_lo : a.cell.a ≤ t.lo := by
      by_contra hlt; push Not at hlt
      have hS_a : a.cell.a ∈ S := Finset.mem_union.mpr ha_S
      exact hno_t a.cell.a hS_a ⟨hlt, lt_of_le_of_lt ha_bounds.1 hm_ioo.2⟩
    have hhi_le_b : t.hi ≤ a.cell.b := by
      by_contra hlt; push Not at hlt
      have hS_b : a.cell.b ∈ S := Finset.mem_union.mpr hb_S
      exact hno_t a.cell.b hS_b ⟨lt_of_lt_of_le hm_ioo.1 ha_bounds.2, hlt⟩
    have hioo_sub_a : Set.Ioo t.lo t.hi ⊆ a.cell.toSet := by
      intro y hy
      have h1 : a.cell.a ≤ y := ha_le_lo.trans hy.1.le
      have h2 : y < a.cell.b := lt_of_lt_of_le hy.2 hhi_le_b
      unfold ChartCell.toSet
      split_ifs
      · exact ⟨h1, h2.le⟩
      · exact ⟨h1, h2⟩
    have hioo_sub_piece : Set.Ioo t.lo t.hi ⊆ res.piece c₀ := by
      intro y hy
      simp only [MomentRoundingResult.piece, Set.mem_iUnion, List.mem_filter]
      exact ⟨a, ⟨ha_mem, ha_col⟩, hioo_sub_a hy⟩
    -- Drop the single left endpoint `{t.lo}` using `NoAtoms` (`val_singleton = 0`)
    have ht_split : t.set = {t.lo} ∪ Set.Ioo t.lo t.hi := by
      ext y
      simp only [PhysicalDivision.Piece.set, Set.mem_Ico, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).imp Eq.symm (fun h => ⟨h, h2⟩),
        fun h => h.elim (fun h => ⟨h.symm.le, h ▸ htv.2.1⟩) (fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩)⟩
    have hval_t : (V ρ).val t.set = (V ρ).val (Set.Ioo t.lo t.hi) := by
      rw [ht_split, (V ρ).val_union_disjoint
        (Set.disjoint_singleton_left.mpr fun (h : t.lo ∈ Set.Ioo t.lo t.hi) => lt_irrefl _ h.1)
        measurableSet_Ioo, (V ρ).val_singleton, zero_add]
    have hval_inter : (V ρ).val (t.set ∩ res.piece true) =
        (V ρ).val (Set.Ioo t.lo t.hi ∩ res.piece true) := by
      have hinter_split : t.set ∩ res.piece true =
          ({t.lo} ∩ res.piece true) ∪ (Set.Ioo t.lo t.hi ∩ res.piece true) := by
        rw [ht_split, Set.union_inter_distrib_right]
      have hdisj_pt : Disjoint ({t.lo} ∩ res.piece true) (Set.Ioo t.lo t.hi ∩ res.piece true) :=
        (Set.disjoint_singleton_left.mpr fun (h : t.lo ∈ Set.Ioo t.lo t.hi) => lt_irrefl _ h.1).mono
          Set.inter_subset_left Set.inter_subset_left
      have h0 : (V ρ).val ({t.lo} ∩ res.piece true) = 0 :=
        le_antisymm (((V ρ).val_mono Set.inter_subset_left).trans_eq ((V ρ).val_singleton t.lo))
          ((V ρ).val_nonneg _)
      rw [hinter_split, (V ρ).val_union_disjoint hdisj_pt (measurableSet_Ioo.inter hY_meas),
        h0, zero_add]
    rw [hval_inter, hpick_eq]
    cases c₀
    · -- `c₀ = false`: `Ioo t.lo t.hi ⊆ res.piece false`, disjoint from `res.piece true`
      have hdisj_tf : Disjoint (res.piece true) (res.piece false) :=
        hvalid.2.1 (by decide : true ≠ false)
      have hm_not : m ∉ res.piece true :=
        fun hmT => Set.disjoint_left.mp hdisj_tf hmT (hioo_sub_piece hm_ioo)
      have hinter_emp : Set.Ioo t.lo t.hi ∩ res.piece true = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hyT
        exact Set.disjoint_left.mp hdisj_tf hyT (hioo_sub_piece hy)
      simp [hm_not, hinter_emp]
    · -- `c₀ = true`: `Ioo t.lo t.hi ⊆ res.piece true`
      have hm_in : m ∈ res.piece true := hioo_sub_piece hm_ioo
      have hinter_full : Set.Ioo t.lo t.hi ∩ res.piece true = Set.Ioo t.lo t.hi :=
        Set.inter_eq_left.mpr hioo_sub_piece
      simp [hm_in, hinter_full, hval_t]
  -- Step 3: Evaluate `stepSum V ρ (testFun g inp.p out.pick) L'` via the `+` and `-` moments
  intro ρ hρ g hg
  have hvTot_eq : (inp.chart.map (fun s => s.2 ρ)).sum =
      (V ρ).val (PhysicalDivision.chartSet L₀) := by
    rw [PhysicalDivision.val_chartSet V ρ hOK.1, PhysicalDivision.geo, List.map_map]
    congr 1
    exact List.map_congr_left fun s hs => hOK.2 s hs ρ
  let vTot := (V ρ).val (PhysicalDivision.chartSet L₀)
  rcases eq_or_lt_of_le ((V ρ).val_nonneg (PhysicalDivision.chartSet L₀)) with hv0 | hv_pos
  · -- Zero-total reader `vTot = 0`: every subpiece of `L'` has zero value
    have hzero_t : ∀ t ∈ L', (V ρ).val t.set = 0 := by
      intro t ht
      have hsub : t.set ⊆ PhysicalDivision.chartSet L₀ := by
        rw [← PhysicalDivision.chartSet_refineGeo L₀ out.cuts]
        intro y hy
        simp only [PhysicalDivision.chartSet, Set.mem_iUnion]
        exact ⟨t, ht, hy⟩
      exact le_antisymm (((V ρ).val_mono hsub).trans_eq hv0.symm) ((V ρ).val_nonneg _)
    have hsum0 : PhysicalDivision.stepSum V ρ
        (PhysicalDivision.testFun g inp.p out.pick) L' = 0 := by
      unfold PhysicalDivision.stepSum
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [hzero_t t ht, mul_zero]
    change |PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun g inp.p out.pick) L'| ≤
      eF / 4 * (V ρ).val (PhysicalDivision.chartSet L₀)
    rw [hsum0, abs_zero, ← hv0, mul_zero]
  · -- Positive-total reader `0 < vTot`: combine `+` and `-` moment inequalities
    obtain ⟨b, rfl⟩ := List.mem_iff_get.mp hg
    have hρ_list : ρ ∈ inp.readers.toList := Finset.mem_toList.mpr hρ
    obtain ⟨u, hu⟩ := List.mem_iff_get.mp hρ_list
    let B := inp.basis.length
    let R := inp.readers.toList.length
    let rPlus : Fin (B * R * 2) := stepMomEquiv B R ((b, u), ⟨0, by omega⟩)
    let rMinus : Fin (B * R * 2) := stepMomEquiv B R ((b, u), ⟨1, by omega⟩)
    -- Constant values of `rateFn` and `weightFn` on every remaining subpiece `t ∈ L'`
    have hcell_of_none : ∀ t ∈ L', t.own = none →
        (∀ x ∈ t.set, momInp.rateFn true x = inp.p t.lo) ∧
        (∀ x ∈ t.set, momInp.weightFn rPlus x = max (inp.basis.get b t.lo) 0) ∧
        (∀ x ∈ t.set, momInp.weightFn rMinus x = max (-inp.basis.get b t.lo) 0) := by
      intro t ht hto
      obtain ⟨s, hs, hts_sub, htlo_s, hown_eq⟩ :=
        PhysicalDivision.refineGeo_sub out.cuts hOK.1 t ht
      have hso : s.own = none := hown_eq.symm.trans hto
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      have hp_rem : p ∈ remL := List.mem_filter.mpr ⟨hp, Option.isNone_iff_eq_none.mpr hso⟩
      obtain ⟨A, hA⟩ := List.mem_iff_get.mp hp_rem
      have ht_cell : ∀ x ∈ t.set, x ∈ (momInp.cells A).toSet := by
        intro x hx
        change x ∈ Set.Ico (remL.get A).1.lo (remL.get A).1.hi
        rw [hA]
        exact hts_sub hx
      have hp_eq : inp.p p.1.lo = inp.p t.lo := (hp_step p.1 hs t.lo htlo_s).symm
      have hg_eq : inp.basis.get b p.1.lo = inp.basis.get b t.lo :=
        (hg_step _ (List.get_mem _ b) p.1 hs t.lo htlo_s).symm
      have hp_clamp : max 0 (min 1 (inp.p p.1.lo)) = inp.p t.lo := by
        rw [hp_eq, min_eq_right (hp01 t.lo).2, max_eq_right (hp01 t.lo).1]
      have hg_abs := abs_le.mp (hg01 _ (List.get_mem _ b) t.lo)
      have hgp_clamp : max 0 (min 1 (max (inp.basis.get b p.1.lo) 0)) =
          max (inp.basis.get b t.lo) 0 := by
        rw [hg_eq, min_eq_right (max_le hg_abs.2 zero_le_one), max_eq_right (le_max_right _ _)]
      have hgm_clamp : max 0 (min 1 (max (-inp.basis.get b p.1.lo) 0)) =
          max (-inp.basis.get b t.lo) 0 := by
        rw [hg_eq, min_eq_right (max_le (by linarith [hg_abs.1]) zero_le_one),
          max_eq_right (le_max_right _ _)]
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [momInp.rateFn_eq_on_cell true A (ht_cell x hx)]
        change (if true = true then max 0 (min 1 (inp.p (remL.get A).1.lo))
          else 1 - max 0 (min 1 (inp.p (remL.get A).1.lo))) = inp.p t.lo
        simp only [↓reduceIte]
        rw [hA, hp_clamp]
      · rw [momInp.weightFn_eq_on_cell rPlus A (ht_cell x hx)]
        change (if ((stepMomEquiv B R).symm rPlus).2.val = 0 then
            max 0 (min 1 (max (inp.basis.get ((stepMomEquiv B R).symm rPlus).1.1
              (remL.get A).1.lo) 0))
          else
            max 0 (min 1 (max (-inp.basis.get ((stepMomEquiv B R).symm rPlus).1.1
              (remL.get A).1.lo) 0))) = max (inp.basis.get b t.lo) 0
        dsimp only [rPlus]
        rw [Equiv.symm_apply_apply]
        simp only [↓reduceIte]
        rw [hA, hgp_clamp]
      · rw [momInp.weightFn_eq_on_cell rMinus A (ht_cell x hx)]
        change (if ((stepMomEquiv B R).symm rMinus).2.val = 0 then
            max 0 (min 1 (max (inp.basis.get ((stepMomEquiv B R).symm rMinus).1.1
              (remL.get A).1.lo) 0))
          else
            max 0 (min 1 (max (-inp.basis.get ((stepMomEquiv B R).symm rMinus).1.1
              (remL.get A).1.lo) 0))) = max (-inp.basis.get b t.lo) 0
        dsimp only [rMinus]
        rw [Equiv.symm_apply_apply]
        simp only [Nat.one_ne_zero, ↓reduceIte]
        rw [hA, hgm_clamp]
    -- Identify the `+` and `-` moment errors with `stepSum`
    have hmom_diff : ∀ (r : Fin (B * R * 2)) (wF : ℝ → ℝ),
        momInp.momentReader r = ρ →
        momInp.momentColor r = true →
        (∀ t ∈ L', t.own = none → ∀ x ∈ t.set, momInp.weightFn r x = wF t.lo) →
        |PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun wF inp.p out.pick) L'| ≤
          eF / 8 * vTot := by
      intro r wF hr_rd hr_col hwF
      have herr := hvalid.2.2.2.2.2.2.2.2.2 r
      change |momInp.rowScale (momInp.momentReader r) *
          (∫ x in res.piece (momInp.momentColor r),
            momInp.weightFn r x ∂(V (momInp.momentReader r)).measure) -
        momInp.rowScale (momInp.momentReader r) *
          (∫ x in momInp.chartSet,
            (momInp.rateFn (momInp.momentColor r) x * momInp.weightFn r x)
              ∂(V (momInp.momentReader r)).measure)| ≤ eF / 8 at herr
      rw [hr_rd, hr_col] at herr
      have hscale_eq : momInp.rowScale ρ = 1 / vTot := by
        change (if 0 < (inp.chart.map (fun s => s.2 ρ)).sum then
          1 / (inp.chart.map (fun s => s.2 ρ)).sum else 0) = 1 / vTot
        rw [hvTot_eq, ite_eq_left hv_pos]
      rw [hscale_eq] at herr
      have hI1 := (setIntegral_ownSet_none_inter V ρ hY_meas (momInp.weightFn r) wF hL'_ok
        (fun t ht hto x hx => hwF t ht hto x hx.1)).2
      rw [hown_L', Set.inter_eq_right.mpr hY_sub] at hI1
      have hI2 := (setIntegral_ownSet_none_inter V ρ MeasurableSet.univ
        (fun x => momInp.rateFn true x * momInp.weightFn r x)
        (fun y => inp.p y * wF y) hL'_ok
        (fun t ht hto x hx => by
          rw [(hcell_of_none t ht hto).1 x hx.1, hwF t ht hto x hx.1])).2
      simp only [Set.inter_univ, hown_L'] at hI2
      have hdiff_eq :
          (∫ x in res.piece true, momInp.weightFn r x ∂(V ρ).measure) -
          (∫ x in momInp.chartSet, momInp.rateFn true x * momInp.weightFn r x ∂(V ρ).measure) =
          PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun wF inp.p out.pick) L' := by
        rw [hI1, hI2]
        unfold PhysicalDivision.stepSum
        have h1 : (L'.map fun t =>
            if t.own.isNone then wF t.lo * (V ρ).val (t.set ∩ res.piece true) else 0) =
          (L'.map fun t =>
            (if t.own.isNone then wF t.lo * (if out.pick t.lo then 1 else 0) else 0) *
              (V ρ).val t.set) := by
          refine List.map_congr_left fun t ht => ?_
          by_cases hto : t.own.isNone = true
          · rw [ite_eq_left hto, ite_eq_left hto,
              hpiece_val ρ t ht (Option.isNone_iff_eq_none.mp hto)]
            ring
          · simp [hto]
        have h2 : (L'.map fun t =>
            if t.own.isNone then (inp.p t.lo * wF t.lo) * (V ρ).val t.set else 0) =
          (L'.map fun t =>
            (if t.own.isNone then wF t.lo * inp.p t.lo else 0) * (V ρ).val t.set) := by
          refine List.map_congr_left fun t _ => ?_
          by_cases hto : t.own.isNone = true
          · rw [ite_eq_left hto, ite_eq_left hto]; ring
          · rw [ite_eq_right hto, ite_eq_right hto, zero_mul]
        rw [h1, h2]
        change PhysicalDivision.stepSum V ρ
            (fun o y => if o.isNone then wF y * (if out.pick y then 1 else 0) else 0) L' -
          PhysicalDivision.stepSum V ρ
            (fun o y => if o.isNone then wF y * inp.p y else 0) L' = _
        rw [← PhysicalDivision.stepSum_sub]
        refine PhysicalDivision.stepSum_congr V ρ fun t _ => ?_
        unfold PhysicalDivision.testFun
        by_cases hto : t.own.isNone = true
        · simp only [hto, ↓reduceIte]; ring
        · simp only [hto, Bool.false_eq_true, ↓reduceIte]; ring
      have herr' : (1 / vTot) *
          |PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun wF inp.p out.pick) L'| ≤
            eF / 8 := by
        rw [← hdiff_eq, ← abs_of_pos (one_div_pos.mpr hv_pos), ← abs_mul, mul_sub]
        exact herr
      calc |PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun wF inp.p out.pick) L'|
          = vTot * ((1 / vTot) *
              |PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun wF inp.p out.pick) L'|) := by
            rw [← mul_assoc, mul_one_div_cancel hv_pos.ne', one_mul]
        _ ≤ vTot * (eF / 8) := mul_le_mul_of_nonneg_left herr' hv_pos.le
        _ = eF / 8 * vTot := mul_comm _ _
    have hPlus := hmom_diff rPlus (fun y => max (inp.basis.get b y) 0)
      (by
        change inp.readers.toList.get ((stepMomEquiv B R).symm rPlus).1.2 = ρ
        dsimp only [rPlus]; rw [Equiv.symm_apply_apply]; exact hu)
      rfl (fun t ht hto => (hcell_of_none t ht hto).2.1)
    have hMinus := hmom_diff rMinus (fun y => max (-inp.basis.get b y) 0)
      (by
        change inp.readers.toList.get ((stepMomEquiv B R).symm rMinus).1.2 = ρ
        dsimp only [rMinus]; rw [Equiv.symm_apply_apply]; exact hu)
      rfl (fun t ht hto => (hcell_of_none t ht hto).2.2)
    have hdecomp :
        PhysicalDivision.stepSum V ρ (PhysicalDivision.testFun (inp.basis.get b) inp.p out.pick) L' =
        PhysicalDivision.stepSum V ρ
          (PhysicalDivision.testFun (fun y => max (inp.basis.get b y) 0) inp.p out.pick) L' -
        PhysicalDivision.stepSum V ρ
          (PhysicalDivision.testFun (fun y => max (-inp.basis.get b y) 0) inp.p out.pick) L' := by
      rw [← PhysicalDivision.stepSum_sub]
      refine PhysicalDivision.stepSum_congr V ρ fun t _ => ?_
      unfold PhysicalDivision.testFun
      by_cases hto : t.own.isNone = true
      · simp only [hto, ↓reduceIte]
        have hpm : max (inp.basis.get b t.lo) 0 - max (-inp.basis.get b t.lo) 0 =
            inp.basis.get b t.lo := by
          rcases le_total 0 (inp.basis.get b t.lo) with hz | hz
          · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
        rw [← sub_mul, hpm]
      · simp [hto]
    rw [hdecomp]
    calc |PhysicalDivision.stepSum V ρ
            (PhysicalDivision.testFun (fun y => max (inp.basis.get b y) 0) inp.p out.pick) L' -
          PhysicalDivision.stepSum V ρ
            (PhysicalDivision.testFun (fun y => max (-inp.basis.get b y) 0) inp.p out.pick) L'|
        ≤ |PhysicalDivision.stepSum V ρ
            (PhysicalDivision.testFun (fun y => max (inp.basis.get b y) 0) inp.p out.pick) L'| +
          |PhysicalDivision.stepSum V ρ
            (PhysicalDivision.testFun (fun y => max (-inp.basis.get b y) 0) inp.p out.pick) L'| :=
          abs_sub _ _
      _ ≤ eF / 8 * vTot + eF / 8 * vTot := add_le_add hPlus hMinus
      _ = eF / 4 * vTot := by ring

/-! ### 3.2 Concrete Log-Free and General Single-Color Rounding Oracles -/

/-- Query budget `C₂ * k * (2 B R)` of the log-free single-color rounding oracle (`c_exp = 1 / 20`). -/
noncomputable def concreteStepRoundCost (B_deg B_err : ℝ) (k B R : ℕ) : ℕ :=
  logFreeQueryConstant (1 / 20) B_deg B_err * k * (B * R * 2)

/-- Public-boundary budget `C₃ * (2 B R)` of the log-free single-color rounding oracle. -/
noncomputable def concreteStepRoundEnds (B_deg B_err : ℝ) (B R : ℕ) : ℕ :=
  logFreeBoundaryConstant (1 / 20) B_deg B_err * (B * R * 2)

/-- Universal per-reader basis-query factor `κ₀(B_deg, B_err) = 2 (C₂ + C₃)` (so `κ = κ₀ * k`). -/
noncomputable def concreteStepRoundKappa0 (B_deg B_err : ℝ) : ℕ :=
  2 * (logFreeQueryConstant (1 / 20) B_deg B_err + logFreeBoundaryConstant (1 / 20) B_deg B_err)

lemma concreteStepRoundCost_mono (B_deg B_err : ℝ) (k : ℕ) :
    ∀ B B' R R', B ≤ B' → R ≤ R' →
      concreteStepRoundCost B_deg B_err k B R ≤ concreteStepRoundCost B_deg B_err k B' R' := by
  intro B B' R R' hB hR
  unfold concreteStepRoundCost
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB hR))

lemma concreteStepRoundEnds_mono (B_deg B_err : ℝ) :
    ∀ B B' R R', B ≤ B' → R ≤ R' →
      concreteStepRoundEnds B_deg B_err B R ≤ concreteStepRoundEnds B_deg B_err B' R' := by
  intro B B' R R' hB hR
  unfold concreteStepRoundEnds
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB hR))

lemma concreteStepRound_iter (B_deg B_err : ℝ) (k B R : ℕ) :
    concreteStepRoundCost B_deg B_err k B R + k * concreteStepRoundEnds B_deg B_err B R ≤
      (concreteStepRoundKappa0 B_deg B_err * k) * B * R := by
  unfold concreteStepRoundCost concreteStepRoundEnds concreteStepRoundKappa0
  exact le_of_eq (by ring)

open Classical in
/-- **Concrete Log-Free Single-Color Rounding Oracle (`concreteStepRoundOracle`)**:
executes `MomentRounding.roundMomentsLogFree` with exponent slack `c_exp = 1 / 20` (`1 - c_exp = 0.95`)
and tolerance `eF / 8`. -/
noncomputable def concreteStepRoundOracle {k : ℕ} {Color : Type} (eF : ℝ)
    (inp : PhysicalDivision.RoundIn k Color) : RWTree k PhysicalDivision.RoundOut :=
  if hG : StepRoundGuard inp then
    let momInp := mkStepRoundMomInp inp hG
    (roundMomentsLogFree momInp (1 / 20) (eF / 8)).map (roundOutOfMomResult momInp)
  else
    .pure ⟨[], fun _ => false⟩

/-- Degenerate `¬ StepRoundGuard inp` branch of single-color rounding requires `0` queries. -/
private lemma degenerate_stepRound_ok {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {inp : PhysicalDivision.RoundIn k Color}
    (hOK : PhysicalDivision.ChartOK V inp.chart) (hnotG : ¬ StepRoundGuard inp)
    {eF : ℝ} (_heF : 0 ≤ eF) :
    ∀ ρ ∈ inp.readers, ∀ g ∈ inp.basis,
      |PhysicalDivision.stepSum V ρ
          (PhysicalDivision.testFun g inp.p (fun _ => false))
          (PhysicalDivision.refineGeo (PhysicalDivision.geo inp.chart) [])| ≤
        eF / 4 * (V ρ).val (PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart)) := by
  intro ρ hρ g hg
  have hrem_nil : inp.chart.filter (fun s => s.1.own.isNone) = [] := by
    by_contra hne
    exact hnotG ⟨hOK.1, hne, fun hb => by rw [hb] at hg; exact List.not_mem_nil hg, ⟨ρ, hρ⟩⟩
  have hsum0 : PhysicalDivision.stepSum V ρ
      (PhysicalDivision.testFun g inp.p (fun _ => false))
      (PhysicalDivision.geo inp.chart) = 0 := by
    unfold PhysicalDivision.stepSum
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hnot_none : s.1.own.isNone = false := by
      cases h : s.1.own.isNone
      · rfl
      · exfalso
        have : s ∈ inp.chart.filter (fun p => p.1.own.isNone) := List.mem_filter.mpr ⟨hs, h⟩
        rw [hrem_nil] at this
        exact List.not_mem_nil this
    simp [PhysicalDivision.testFun, hnot_none]
  rw [PhysicalDivision.refineGeo_nil, hsum0, abs_zero]
  exact mul_nonneg (by linarith) ((V ρ).val_nonneg _)

/-- **Unconditional Specification of `concreteStepRoundOracle`**:
satisfies `StepRoundingSpec` below the rank threshold `R < ⌈k^{0.95}⌉₊` whenever
`2 * Bmax * k ≤ k ^ B_deg` and `8 / eF ≤ k ^ B_err` (`0 < eF < 8`, `2 ≤ k`). -/
theorem concreteStepRoundOracle_spec {k : ℕ} {Color : Type}
    (V : Fin k → CakeValuation) {Bmax : ℕ} {B_deg B_err eF : ℝ}
    (heF_pos : 0 < eF) (heF_lt : eF < 8)
    (hD_deg : ((2 * Bmax * k : ℕ) : ℝ) ≤ (k : ℝ) ^ B_deg)
    (he_err : 8 / eF ≤ (k : ℝ) ^ B_err) :
    StepRoundingSpec V (concreteStepRoundOracle (Color := Color) eF)
      (fun R => R < ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) Bmax
      (concreteStepRoundCost B_deg B_err k) (concreteStepRoundEnds B_deg B_err) eF := by
  intro inp hOK hR_lt hB_le hp_step hg_step hp01 hg01
  unfold concreteStepRoundOracle
  by_cases hG : StepRoundGuard inp
  · rw [dite_eq_left hG]
    set momInp := mkStepRoundMomInp inp hG
    obtain ⟨hcompat, hR_card⟩ := mkStepRoundMomInp_compatible hOK hG
    have hR_pow : (inp.readers.card : ℝ) ≤ (k : ℝ) ^ (1 - (1 : ℝ) / 20) := by
      have hlt : (inp.readers.card : ℝ) < (k : ℝ) ^ (0.95 : ℝ) :=
        lt_of_not_ge fun hge => not_le_of_gt hR_lt (Nat.ceil_le.mpr hge)
      have hexp : (1 : ℝ) - 1 / 20 = 0.95 := by norm_num
      rw [hexp]
      exact hlt.le
    have hR_le_k : inp.readers.card ≤ k := by
      simpa using Finset.card_le_univ inp.readers
    have hlen_rd : inp.readers.toList.length = inp.readers.card := Finset.length_toList _
    have hD_le : inp.basis.length * inp.readers.toList.length * 2 ≤ 2 * Bmax * k := by
      rw [hlen_rd]
      calc inp.basis.length * inp.readers.card * 2
          = 2 * (inp.basis.length * inp.readers.card) := by ring
        _ ≤ 2 * (Bmax * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hB_le hR_le_k)
        _ = 2 * Bmax * k := by ring
    have hD_poly : ((inp.basis.length * inp.readers.toList.length * 2 : ℕ) : ℝ) ≤
        (k : ℝ) ^ B_deg :=
      (Nat.cast_le.mpr hD_le).trans hD_deg
    have he_pos : 0 < eF / 8 := by linarith
    have he_lt : eF / 8 < 1 := by linarith
    have he_poly : 1 / (eF / 8) ≤ (k : ℝ) ^ B_err := by
      have : 1 / (eF / 8) = 8 / eF := by ring
      rwa [this]
    have hlf := preserving_finitely_many_moments_log_free momInp V hcompat hR_card
      (by norm_num : (0 : ℝ) < 1 / 20) hR_pow hD_poly he_pos he_lt he_poly
    dsimp only [RWTree.map]
    have hbud : logFreeQueryConstant (1 / 20) B_deg B_err * k *
        (inp.basis.length * inp.readers.toList.length * 2) + 0 ≤
        concreteStepRoundCost B_deg B_err k inp.basis.length inp.readers.card := by
      unfold concreteStepRoundCost
      rw [hlen_rd, Nat.add_zero]
    refine (hlf.bind (q₂ := 0) fun res ⟨hvalid, hnb⟩ => .pure ?_).mono_budget hbud
    obtain ⟨hcuts_eq, hacc⟩ :=
      roundOutOfMomResult_spec hOK hG hp_step hg_step hp01 hg01 heF_pos.le hvalid
    refine ⟨?_, hacc⟩
    rw [hcuts_eq]
    refine hnb.trans ?_
    unfold concreteStepRoundEnds
    rw [hlen_rd]
  · rw [dite_eq_right hG]
    refine (RWTree.Spec.pure ⟨Nat.zero_le _, degenerate_stepRound_ok hOK hG heF_pos.le⟩).mono_budget
      (Nat.zero_le _)

/-- Query budget of the general single-color rounding oracle (used for bounded `k < K₀`). -/
noncomputable def concreteGeneralRoundCost (eF : ℝ) (k B R : ℕ) : ℕ :=
  let D := B * R * 2
  generalMomentConstant * k * D *
    (1 + ⌈Real.log (max 1 (2 * (k : ℝ) * (D : ℝ) / (eF / 8)))⌉₊)

/-- Public-boundary budget of the general single-color rounding oracle. -/
noncomputable def concreteGeneralRoundEnds (eF : ℝ) (k B R : ℕ) : ℕ :=
  let D := B * R * 2
  4 * D * (1 + ⌈Real.log (max 1 (2 * (k : ℝ) * (D : ℝ) / (eF / 8)))⌉₊)

lemma concreteGeneralRoundCost_mono {eF : ℝ} (heF : 0 < eF) (k : ℕ) :
    ∀ B B' R R', B ≤ B' → R ≤ R' →
      concreteGeneralRoundCost eF k B R ≤ concreteGeneralRoundCost eF k B' R' := by
  intro B B' R R' hB hR
  unfold concreteGeneralRoundCost
  dsimp only
  have hD : B * R * 2 ≤ B' * R' * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB hR)
  have hDR : ((B * R * 2 : ℕ) : ℝ) ≤ ((B' * R' * 2 : ℕ) : ℝ) := Nat.cast_le.mpr hD
  have harg : 2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (eF / 8) ≤
      2 * (k : ℝ) * ((B' * R' * 2 : ℕ) : ℝ) / (eF / 8) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDR (by positivity)) (by linarith)
  have hlog : Real.log (max 1 (2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (eF / 8))) ≤
      Real.log (max 1 (2 * (k : ℝ) * ((B' * R' * 2 : ℕ) : ℝ) / (eF / 8))) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le_max le_rfl harg)
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left (generalMomentConstant * k) hD)
    (Nat.add_le_add_left (Nat.ceil_mono hlog) 1)

lemma concreteGeneralRoundEnds_mono {eF : ℝ} (heF : 0 < eF) (k : ℕ) :
    ∀ B B' R R', B ≤ B' → R ≤ R' →
      concreteGeneralRoundEnds eF k B R ≤ concreteGeneralRoundEnds eF k B' R' := by
  intro B B' R R' hB hR
  unfold concreteGeneralRoundEnds
  dsimp only
  have hD : B * R * 2 ≤ B' * R' * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB hR)
  have hDR : ((B * R * 2 : ℕ) : ℝ) ≤ ((B' * R' * 2 : ℕ) : ℝ) := Nat.cast_le.mpr hD
  have harg : 2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (eF / 8) ≤
      2 * (k : ℝ) * ((B' * R' * 2 : ℕ) : ℝ) / (eF / 8) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDR (by positivity)) (by linarith)
  have hlog : Real.log (max 1 (2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (eF / 8))) ≤
      Real.log (max 1 (2 * (k : ℝ) * ((B' * R' * 2 : ℕ) : ℝ) / (eF / 8))) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le_max le_rfl harg)
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left 4 hD)
    (Nat.add_le_add_left (Nat.ceil_mono hlog) 1)

open Classical in
/-- **Concrete General Single-Color Rounding Oracle (`concreteGeneralRoundOracle`)**:
executes `MomentRounding.roundMomentsGeneral` with tolerance `eF / 8` for arbitrary reader sets
(used in the bounded-population branch `k < 16`). -/
noncomputable def concreteGeneralRoundOracle {k : ℕ} {Color : Type} (eF : ℝ)
    (inp : PhysicalDivision.RoundIn k Color) : RWTree k PhysicalDivision.RoundOut :=
  if hG : StepRoundGuard inp then
    let momInp := mkStepRoundMomInp inp hG
    (roundMomentsGeneral momInp (eF / 8)).map (roundOutOfMomResult momInp)
  else
    .pure ⟨[], fun _ => false⟩

/-- **Unconditional Specification of `concreteGeneralRoundOracle`**. -/
theorem concreteGeneralRoundOracle_spec {k : ℕ} {Color : Type}
    (V : Fin k → CakeValuation) (Bmax : ℕ) {eF : ℝ}
    (heF_pos : 0 < eF) (heF_lt : eF < 8) :
    StepRoundingSpec V (concreteGeneralRoundOracle (Color := Color) eF) (fun _ => True) Bmax
      (concreteGeneralRoundCost eF k) (concreteGeneralRoundEnds eF k) eF := by
  intro inp hOK _ _ hp_step hg_step hp01 hg01
  unfold concreteGeneralRoundOracle
  by_cases hG : StepRoundGuard inp
  · rw [dite_eq_left hG]
    set momInp := mkStepRoundMomInp inp hG
    obtain ⟨hcompat, _⟩ := mkStepRoundMomInp_compatible hOK hG
    have he_pos : 0 < eF / 8 := by linarith
    have he_lt : eF / 8 < 1 := by linarith
    have hgen := preserving_finitely_many_moments_general momInp V hcompat he_pos he_lt
    have hlen_rd : inp.readers.toList.length = inp.readers.card := Finset.length_toList _
    set D := inp.basis.length * inp.readers.toList.length * 2
    have hD_pos : 1 ≤ D := momInp.hD_pos
    have hk_pos : 1 ≤ k := momInp.k_pos
    have harg_ge1 : 1 ≤ 2 * (k : ℝ) * (D : ℝ) / (eF / 8) := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
      have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
      have hnum : (1 : ℝ) ≤ 2 * (k : ℝ) * (D : ℝ) := by nlinarith
      rw [le_div_iff₀ he_pos]
      linarith
    have hmax_eq : max 1 (2 * (k : ℝ) * (D : ℝ) / (eF / 8)) =
        2 * (k : ℝ) * (D : ℝ) / (eF / 8) := max_eq_right harg_ge1
    dsimp only [RWTree.map]
    have hbud :
        generalMomentConstant * k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / (eF / 8))⌉₊) + 0 ≤
          concreteGeneralRoundCost eF k inp.basis.length inp.readers.card := by
      unfold concreteGeneralRoundCost
      dsimp only
      rw [← hlen_rd]
      change _ + 0 ≤ generalMomentConstant * k * D *
        (1 + ⌈Real.log (max 1 (2 * (k : ℝ) * (D : ℝ) / (eF / 8)))⌉₊)
      rw [hmax_eq, Nat.add_zero]
    refine (hgen.bind (q₂ := 0) fun res ⟨hvalid, hnb⟩ => .pure ?_).mono_budget hbud
    obtain ⟨hcuts_eq, hacc⟩ :=
      roundOutOfMomResult_spec hOK hG hp_step hg_step hp01 hg01 heF_pos.le hvalid
    refine ⟨?_, hacc⟩
    rw [hcuts_eq]
    refine hnb.trans ?_
    unfold concreteGeneralRoundEnds
    dsimp only
    rw [← hlen_rd]
    change _ ≤ 4 * D * (1 + ⌈Real.log (max 1 (2 * (k : ℝ) * (D : ℝ) / (eF / 8)))⌉₊)
    rw [hmax_eq]
  · rw [dite_eq_right hG]
    refine (RWTree.Spec.pure ⟨Nat.zero_le _, degenerate_stepRound_ok hOK hG heF_pos.le⟩).mono_budget
      (Nat.zero_le _)

/-! ### 3.3 Concrete Section B.3 Callback for `divLoop` (`concreteDivB3` & `StepB3Spec`) -/

/-- Convert `MeasuredGap.SpecQ` into `PhysicalDivision.SpecN`. -/
lemma specN_of_specQ {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → ℕ → Prop} :
    ∀ {u : ℕ} {t : RWTree n α}, MeasuredGap.SpecQ V post u t →
      PhysicalDivision.SpecN V (fun x m => post x (u + m)) t
  | _, _, .pure hp => .pure (by simpa using hp)
  | _, _, .eval ha hab hb hk =>
      .eval ha hab hb ((specN_of_specQ hk).mono fun x m h => by rwa [Nat.add_right_comm] at h)
  | _, _, .cut ha ha1 ht ht1 hk =>
      .cut ha ha1 ht ht1 fun b h1 h2 h3 =>
        (specN_of_specQ (hk b h1 h2 h3)).mono fun x m h => by rwa [Nat.add_right_comm] at h

/-- Convert a `PhysicalDivision.RPiece` list into `PriceGrid.RChart (Fin k)`. -/
def rpieceListToRChart {k : ℕ} {Color : Type}
    (L : List (PhysicalDivision.RPiece k Color)) : PriceGrid.RChart (Fin k) :=
  L.map fun s => ⟨⟨s.1.lo, s.1.hi, false⟩, s.2⟩

lemma rpieceListToRChart_ok_and_set {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) :
    PriceGrid.RChart.OK V id (rpieceListToRChart L) ∧
    PriceGrid.RChart.toSet (rpieceListToRChart L) =
      PhysicalDivision.chartSet (PhysicalDivision.geo L) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hv := hOK.1.1 s.1 (List.mem_map_of_mem hs)
    exact ⟨hv.1, hv.2.1.le, hv.2.2⟩
  · unfold rpieceListToRChart
    rw [List.pairwise_map]
    have hpw : (L.map Prod.fst).Pairwise (fun a b => Disjoint a.set b.set) := hOK.1.2
    rw [List.pairwise_map] at hpw
    exact hpw.imp fun hd => hd
  · intro r hr i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact hOK.2 s hs i
  · ext x
    simp only [rpieceListToRChart, PriceGrid.RChart.toSet, PhysicalDivision.chartSet,
      PhysicalDivision.geo, PriceGrid.Seg.toSet, PhysicalDivision.Piece.set,
      Set.mem_iUnion, List.mem_map, Set.mem_Ico]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      exact ⟨s.1, ⟨s, hs, rfl⟩, hx⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      exact ⟨⟨⟨s.1.lo, s.1.hi, false⟩, s.2⟩, ⟨s, hs, rfl⟩, hx⟩

/-- Entrance context passed to the Section B.3 callback when `divLoop` reaches `stopThr`. -/
structure DivB3Ctx (k : ℕ) where
  U : Set ℝ
  pos : Finset (Fin k)
  A₀ : Fin k → Fin k → ℝ
  M₀ : Fin k ≃ Fin k
  G_pos : BipOpenGraph (Fin k) (Fin k)
  τnext : ℝ
  d_min : ℝ

/-- Validity of `DivB3Ctx` at the entrance to a division. -/
structure DivB3Ctx.Valid {k : ℕ} (V : Fin k → CakeValuation) (ctx : DivB3Ctx k) : Prop where
  k_ge : 2 ≤ k
  τ_pos : 0 < ctx.τnext
  d_pos : 0 < ctx.d_min
  pos_ne : ctx.pos.Nonempty
  pos_iff : ∀ i, i ∈ ctx.pos ↔ 0 < (V i).val ctx.U
  G_pos_ok : ∀ e ∈ ctx.G_pos.edges, e.1 ∈ ctx.pos ∧ ctx.M₀.symm e.2 ∈ ctx.pos
  M_open : ∀ i ∈ ctx.pos, (i, ctx.M₀ i) ∈ ctx.G_pos.edges
  entry : ∀ i ∈ ctx.pos,
    ctx.G_pos.rowShortfall ctx.A₀ ctx.M₀ i ≤
      ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * (V i).val ctx.U

open Classical in
/-- Build `MeasuredGap.B3Input k` from `DivB3Ctx k` and `PhysicalDivision.B3In k Color`.
For frozen titles (`ctx.M₀.symm l ∉ ctx.pos`), `A₀ i l` is clamped at
`ctx.A₀ i (ctx.M₀ i) + N^{-8} valU i` so `B3Hyp.frozen_entry` holds unconditionally while
agreeing identically with `ctx.A₀ i l` on every open frozen comparison. -/
noncomputable def divB3ToMGInput {k : ℕ} {Color : Type}
    (ctx : DivB3Ctx k) (inp : PhysicalDivision.B3In k Color) : MeasuredGap.B3Input k :=
  let recU := rpieceListToRChart inp.chart
  let segs := recU.map PriceGrid.RSeg.seg
  let valU : Fin k → ℝ := fun i => PriceGrid.RChart.rval recU i
  let Γ := inp.hi - inp.lo
  { U := rchartToMGChart recU
    valU := valU
    A₀ := fun i l =>
      if ctx.M₀.symm l ∈ ctx.pos then ctx.A₀ i l
      else min (ctx.A₀ i l) (ctx.A₀ i (ctx.M₀ i) + ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * valU i)
    M₀ := ctx.M₀
    G₀ := ctx.G_pos
    pos := ctx.pos
    side := fun j => decide (inp.hi ≤ inp.q j)
    refundTitles := ∅
    refund := fun _ _ => 0
    rstar := 1
    Q := canonStepFn segs inp.Q
    Γ := Γ
    τnext := ctx.τnext
    e := defaultB3Tol k Γ ctx.τnext }

/-- Concrete Section B.3 callback for `PhysicalDivision.divLoop`. -/
noncomputable def concreteDivB3 {k : ℕ} {Color : Type}
    (ctx : DivB3Ctx k) (inp : PhysicalDivision.B3In k Color) :
    RWTree k (Option (MeasuredGap.B3Out k)) :=
  (concreteB3Tree (divB3ToMGInput ctx inp) (rpieceListToRChart inp.chart)).map some

/-- Number `e_+` of positive comparisons closed by `concreteDivB3`. -/
def divB3EPlus {k : ℕ} (ctx : DivB3Ctx k) : Option (MeasuredGap.B3Out k) → ℕ
  | some out => ctx.G_pos.edges.card - out.G.edges.card
  | none => 0

lemma divB3EPlus_le_sq {k : ℕ} (ctx : DivB3Ctx k) (optOut : Option (MeasuredGap.B3Out k)) :
    divB3EPlus ctx optOut ≤ k ^ 2 := by
  cases optOut with
  | none => exact Nat.zero_le _
  | some out =>
      dsimp only [divB3EPlus]
      have hcard : ctx.G_pos.edges.card ≤ k ^ 2 := by
        calc ctx.G_pos.edges.card
            ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = k ^ 2 := by simp [sq]
      omega

/-- Unconditional postcondition produced by `concreteDivB3` at `stopThr`. -/
def ConcreteDivB3Post {k : ℕ} {Color : Type}
    (V : Fin k → CakeValuation) (ctx : DivB3Ctx k)
    (inp : PhysicalDivision.B3In k Color)
    (optOut : Option (MeasuredGap.B3Out k)) : Prop :=
  let b3Inp := divB3ToMGInput ctx inp
  ∃ out u,
    optOut = some out ∧
    MeasuredGap.B3Hyp V b3Inp ∧
    MeasuredGap.B3Post V b3Inp (b3CostRes k b3Inp.e b3Inp.rstar) (b3COpt k b3Inp.Γ)
      (PriceGrid.b1Budget k) out u

/-- Step-aware Section B.3 interface matching the exact invariants established by `b3_ready_step`
when `divLoop` reaches `stopThr`. -/
def StepB3Spec {k : ℕ} {Base Color Out : Type}
    (V : Fin k → CakeValuation) (U : Set ℝ) (pos : Finset (Fin k)) (d_min : ℝ)
    (f₀ : Base → ℝ → ℝ)
    (b3 : PhysicalDivision.B3In k Color → RWTree k Out)
    (Post : PhysicalDivision.B3In k Color → Out → Prop)
    (ePlus : Out → ℕ) (c₃ L₃ : ℕ) : Prop :=
  ∀ inp : PhysicalDivision.B3In k Color,
    PhysicalDivision.ChartOK V inp.chart →
    (∀ s ∈ PhysicalDivision.geo inp.chart, s.own = none) →
    PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart) = U →
    (∀ b : Base, PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) (f₀ b)) →
    PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) inp.Q →
    (∀ y, inp.Q y ∈ Set.Icc (0 : ℝ) 1) →
    (∀ j ∈ pos, inp.q j * (V j).val (PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart)) =
      ∫ x in PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart), inp.Q x ∂(V j).measure) →
    (inp.lo < inp.hi ∧ inp.hi - inp.lo ≤ 1 ∧ d_min ≤ inp.hi - inp.lo) →
    (∀ j ∈ pos, inp.q j ≤ inp.lo ∨ inp.hi ≤ inp.q j) →
    PhysicalDivision.SpecN V (fun out m => Post inp out ∧ m ≤ c₃ * (k * ePlus out) + L₃) (b3 inp)

/-- Explicit log-exponent `cR` for `concreteDivB3` given `1 / d_min ≤ k ^ d_Γ`. -/
def divB3CR (d_Γ : ℕ) : ℕ := 450 + d_Γ

/-- Explicit log-exponent `cL` for `concreteDivB3` given `1 / d_min ≤ k ^ d_Γ` and
`1 / τnext ≤ k ^ d_τ`. -/
def divB3CL (d_Γ d_τ : ℕ) : ℕ := 677 + d_Γ + max d_Γ (max d_τ 132)

private lemma divB3_log_bounds {k d_Γ d_τ : ℕ} {Γ τnext d_min : ℝ}
    (hk2 : 2 ≤ k) (hd0 : 0 < d_min) (hτ0 : 0 < τnext)
    (hd_le : d_min ≤ Γ) (hΓ1 : Γ ≤ 1)
    (hd_pow : 1 / d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / τnext ≤ (k : ℝ) ^ d_τ) :
    Real.log (1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR 1)) ≤
      (divB3CL d_Γ d_τ : ℝ) * Real.log (k : ℝ) ∧
    Real.log (2 / MeasuredGap.rhoR k Γ) ≤
      (divB3CR d_Γ : ℝ) * Real.log (k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hΓ0 : 0 < Γ := lt_of_lt_of_le hd0 hd_le
  have hkR2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (k : ℝ) ^ a ≤ (k : ℝ) ^ b :=
    fun hab => pow_le_pow_right₀ hkR1 hab
  have h2_pow : ∀ m : ℕ, (2 : ℝ) ^ m ≤ (k : ℝ) ^ m :=
    fun m => pow_le_pow_left₀ (by norm_num) hkR2 m
  have h1000 : (1000 : ℝ) ≤ (k : ℝ) ^ 10 :=
    le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 10) (h2_pow 10)
  have hbigN : (MeasuredGap.bigN k : ℝ) ≤ (k : ℝ) ^ 11 := by
    rw [MeasuredGap.bigN_eq]
    calc (1000 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 10 * (k : ℝ) :=
          mul_le_mul_of_nonneg_right h1000 hkpos.le
      _ = (k : ℝ) ^ 11 := by ring
  have h200 : (200 : ℝ) ≤ (k : ℝ) ^ 8 :=
    le_trans (by norm_num : (200 : ℝ) ≤ (2 : ℝ) ^ 8) (h2_pow 8)
  have h128 : (128 : ℝ) ≤ (k : ℝ) ^ 7 :=
    le_trans (by norm_num : (128 : ℝ) ≤ (2 : ℝ) ^ 7) (h2_pow 7)
  have hΓ_inv : 1 / Γ ≤ (k : ℝ) ^ d_Γ :=
    (one_div_le_one_div_of_le hd0 hd_le).trans hd_pow
  -- Bound `2 / rhoR k Γ ≤ k ^ (450 + d_Γ)`
  have hρ_pos : 0 < MeasuredGap.rhoR k Γ := MeasuredGap.rhoR_pos hk1 hΓ0
  have hρ_bound : 2 / MeasuredGap.rhoR k Γ ≤ (k : ℝ) ^ (divB3CR d_Γ) := by
    have hρ_eq : 2 / MeasuredGap.rhoR k Γ =
        200 * (k : ℝ) ^ 2 * (MeasuredGap.bigN k : ℝ) ^ 40 * (1 / Γ) := by
      unfold MeasuredGap.rhoR MeasuredGap.hR MeasuredGap.alphaR
      have hN0 : (MeasuredGap.bigN k : ℝ) ≠ 0 := (MeasuredGap.bigN_pos hk1).ne'
      field_simp [hΓ0.ne', hkpos.ne', hN0]
      ring
    rw [hρ_eq]
    have hN40 : (MeasuredGap.bigN k : ℝ) ^ 40 ≤ (k : ℝ) ^ 440 := by
      calc (MeasuredGap.bigN k : ℝ) ^ 40 ≤ ((k : ℝ) ^ 11) ^ 40 :=
            pow_le_pow_left₀ (MeasuredGap.bigN_pos hk1).le hbigN 40
        _ = (k : ℝ) ^ 440 := by rw [← pow_mul]
    calc 200 * (k : ℝ) ^ 2 * (MeasuredGap.bigN k : ℝ) ^ 40 * (1 / Γ)
        ≤ ((k : ℝ) ^ 8 * (k : ℝ) ^ 2 * (k : ℝ) ^ 440) * (k : ℝ) ^ d_Γ := by
          refine mul_le_mul ?_ hΓ_inv (by positivity) (by positivity)
          refine mul_le_mul ?_ hN40 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h200 (by positivity)
      _ = (k : ℝ) ^ (divB3CR d_Γ) := by
          unfold divB3CR
          rw [← pow_add, ← pow_add, ← pow_add]
  have hlog_ρ : Real.log (2 / MeasuredGap.rhoR k Γ) ≤
      (divB3CR d_Γ : ℝ) * Real.log (k : ℝ) := by
    calc Real.log (2 / MeasuredGap.rhoR k Γ)
        ≤ Real.log ((k : ℝ) ^ (divB3CR d_Γ)) :=
          Real.log_le_log (div_pos (by norm_num) hρ_pos) hρ_bound
      _ = (divB3CR d_Γ : ℝ) * Real.log (k : ℝ) := Real.log_pow _ _
  -- Bound `1 / (defaultB3Tol k Γ τnext * lamR 1) ≤ k ^ (divB3CL d_Γ d_τ)`
  set M_exp := max d_Γ (max d_τ 132)
  set m_val := min Γ (min τnext ((MeasuredGap.bigN k : ℝ) ^ 12)⁻¹)
  have hm_pos : 0 < m_val :=
    lt_min hΓ0 (lt_min hτ0 (MeasuredGap.inv_pow_bigN_pos hk1 12))
  have hm_inv : 1 / m_val ≤ (k : ℝ) ^ M_exp := by
    rcases le_total Γ (min τnext ((MeasuredGap.bigN k : ℝ) ^ 12)⁻¹) with h1 | h1
    · have hm_eq : m_val = Γ := min_eq_left h1
      rw [hm_eq]
      exact hΓ_inv.trans (hpow_mono (le_max_left _ _))
    · have hm_eq : m_val = min τnext ((MeasuredGap.bigN k : ℝ) ^ 12)⁻¹ := min_eq_right h1
      rw [hm_eq]
      rcases le_total τnext ((MeasuredGap.bigN k : ℝ) ^ 12)⁻¹ with h2 | h2
      · rw [min_eq_left h2]
        exact hτ_pow.trans (hpow_mono ((le_max_left _ _).trans (le_max_right _ _)))
      · rw [min_eq_right h2, one_div, inv_inv]
        have hN12 : (MeasuredGap.bigN k : ℝ) ^ 12 ≤ (k : ℝ) ^ 132 := by
          calc (MeasuredGap.bigN k : ℝ) ^ 12 ≤ ((k : ℝ) ^ 11) ^ 12 :=
                pow_le_pow_left₀ (MeasuredGap.bigN_pos hk1).le hbigN 12
            _ = (k : ℝ) ^ 132 := by rw [← pow_mul]
        exact hN12.trans (hpow_mono ((le_max_right _ _).trans (le_max_right _ _)))
  have he_pos : 0 < defaultB3Tol k Γ τnext * MeasuredGap.lamR 1 :=
    mul_pos (defaultB3Tol_admissible hk1 hΓ0 hΓ1 hτ0).e_pos (by unfold MeasuredGap.lamR; norm_num)
  have he_bound : 1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR 1) ≤
      (k : ℝ) ^ (divB3CL d_Γ d_τ) := by
    have he_eq : 1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR 1) =
        128 * (1 / MeasuredGap.rhoR k Γ) * (MeasuredGap.bigN k : ℝ) ^ 20 * (1 / m_val) := by
      unfold defaultB3Tol MeasuredGap.lamR
      dsimp only [m_val]
      have hN0 : (MeasuredGap.bigN k : ℝ) ≠ 0 := (MeasuredGap.bigN_pos hk1).ne'
      field_simp [hρ_pos.ne', hm_pos.ne', hN0]
      ring
    rw [he_eq]
    have h1_ρ : 1 / MeasuredGap.rhoR k Γ ≤ (k : ℝ) ^ (divB3CR d_Γ) :=
      (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hρ_pos.le).trans hρ_bound
    have hN20 : (MeasuredGap.bigN k : ℝ) ^ 20 ≤ (k : ℝ) ^ 220 := by
      calc (MeasuredGap.bigN k : ℝ) ^ 20 ≤ ((k : ℝ) ^ 11) ^ 20 :=
            pow_le_pow_left₀ (MeasuredGap.bigN_pos hk1).le hbigN 20
        _ = (k : ℝ) ^ 220 := by rw [← pow_mul]
    calc 128 * (1 / MeasuredGap.rhoR k Γ) * (MeasuredGap.bigN k : ℝ) ^ 20 * (1 / m_val)
        ≤ ((k : ℝ) ^ 7 * (k : ℝ) ^ (divB3CR d_Γ) * (k : ℝ) ^ 220) * (k : ℝ) ^ M_exp := by
          refine mul_le_mul ?_ hm_inv (by positivity) (by positivity)
          refine mul_le_mul ?_ hN20 (by positivity) (by positivity)
          exact mul_le_mul h128 h1_ρ (by positivity) (by positivity)
      _ = (k : ℝ) ^ (divB3CL d_Γ d_τ) := by
          unfold divB3CL divB3CR
          dsimp only [M_exp]
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
  have hlog_e : Real.log (1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR 1)) ≤
      (divB3CL d_Γ d_τ : ℝ) * Real.log (k : ℝ) := by
    calc Real.log (1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR 1))
        ≤ Real.log ((k : ℝ) ^ (divB3CL d_Γ d_τ)) :=
          Real.log_le_log (one_div_pos.mpr he_pos) he_bound
      _ = (divB3CL d_Γ d_τ : ℝ) * Real.log (k : ℝ) := Real.log_pow _ _
  exact ⟨hlog_e, hlog_ρ⟩

/-- **Unconditional `StepB3Spec` for `concreteDivB3`**:
instantiates the Section B.3 callback of `divLoop` with `concreteB3Tree` and proves both
`ConcreteDivB3Post` and the polynomial query bound
`b3PolyC3 * (k * e_+) + b3PolyCL * k^2 * ⌈k^{0.95}⌉₊`. -/
theorem concreteDivB3_step_spec {k : ℕ} {Base Color : Type}
    {V : Fin k → CakeValuation} {ctx : DivB3Ctx k} (hctx : ctx.Valid V)
    (f₀ : Base → ℝ → ℝ)
    {d_Γ d_τ : ℕ}
    (hd_pow : 1 / ctx.d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / ctx.τnext ≤ (k : ℝ) ^ d_τ) :
    StepB3Spec V ctx.U ctx.pos ctx.d_min f₀
      (concreteDivB3 (Color := Color) ctx) (ConcreteDivB3Post (Color := Color) V ctx)
      (divB3EPlus ctx)
      (b3PolyC3 (divB3CL d_Γ d_τ) (divB3CR d_Γ))
      (b3PolyCL (divB3CL d_Γ d_τ) (divB3CR d_Γ) * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) := by
  intro inp hOK _ hU_set _ hQ_step hQ_01 hq_int ⟨hlohi, hΓ1, hd_le⟩ hsplit
  let recU := rpieceListToRChart inp.chart
  let segs := recU.map PriceGrid.RSeg.seg
  let b3Inp := divB3ToMGInput ctx inp
  obtain ⟨hokU, hrecU_set⟩ := rpieceListToRChart_ok_and_set hOK
  have hU_chartSet : MeasuredGap.chartSet b3Inp.U = ctx.U := by
    change MeasuredGap.chartSet (rchartToMGChart recU) = ctx.U
    rw [rchartToMGChart_chartSet, hrecU_set, hU_set]
  have hsegs_val : ∀ s ∈ segs, s.Valid := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hokU.valid r hr
  have hsegs_disj : segs.Pairwise (fun s t => Disjoint s.toSet t.toSet) := by
    rw [List.pairwise_map]; exact hokU.disj
  have hsegs_union : (⋃ s ∈ segs, s.toSet) = ctx.U := by
    rw [← hU_set, ← hrecU_set]
    ext x
    simp [segs, recU, PriceGrid.RChart.toSet]
  have hQ_step_segs : ∀ s ∈ segs, StepConstOn inp.Q s := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    intro x hx
    exact hQ_step p.1 (List.mem_map_of_mem hp) x hx
  obtain ⟨hQ_in, hQ_out⟩ := canonStepFn_eq_on hsegs_disj hQ_step_segs
  have hQ_eqOn : Set.EqOn b3Inp.Q inp.Q ctx.U := by
    intro x hx
    rw [← hsegs_union] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    exact hQ_in s hs x hxs
  have hΓ0 : 0 < b3Inp.Γ := sub_pos.mpr hlohi
  have hk1 : 1 ≤ k := le_trans (by decide) hctx.k_ge
  have href0 : b3Inp.refund = fun _ _ => 0 := rfl
  have hyp : MeasuredGap.B3Hyp V b3Inp :=
    { k_ge := hctx.k_ge
      adm := defaultB3Tol_admissible hk1 hΓ0 hΓ1 hctx.τ_pos
      U_valid := rchartToMGChart_valid hokU
      valU := fun i => by
        change PriceGrid.RChart.rval recU i = (V i).val (MeasuredGap.chartSet (rchartToMGChart recU))
        rw [rchartToMGChart_chartSet]
        exact (hokU.val_eq i).symm
      Q_stat := by
        have hQ_def : b3Inp.Q = canonStepFn segs inp.Q := rfl
        rw [hQ_def]
        refine ⟨measurable_canonStepFn segs inp.Q, fun x => ?_, fun x => ?_⟩
        · by_cases hx : x ∈ ⋃ s ∈ segs, s.toSet
          · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
            rw [hQ_in s hs x hxs]
            exact (hQ_01 x).1
          · rw [hQ_out x hx]
        · by_cases hx : x ∈ ⋃ s ∈ segs, s.toSet
          · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
            rw [hQ_in s hs x hxs]
            exact (hQ_01 x).2
          · rw [hQ_out x hx]; exact zero_le_one
      Q_step := isStepFn_canonStepFn segs inp.Q
      rstar_pos := zero_lt_one
      rstar_le := le_rfl
      refund_ok := fun _ => ⟨measurable_const, MeasuredGap.isStepFn_zero, fun _ => le_rfl⟩
      refund_zero := fun _ _ _ => rfl
      residual := fun _ _ => by change (1 : ℝ) ≤ 1 - ∑ _l : Fin k, (0 : ℝ); simp
      pos_iff := fun i => by rw [hU_chartSet]; exact hctx.pos_iff i
      pos_ne := hctx.pos_ne
      gap := fun i hi j hj hsi hsj => by
        rw [hU_chartSet]
        have hmean_eq : ∀ m ∈ ctx.pos,
            MeasuredGap.qMean (V m) b3Inp.Q ctx.U = inp.q m := by
          intro m hm
          have hv_pos : 0 < (V m).val ctx.U := (hctx.pos_iff m).mp hm
          unfold MeasuredGap.qMean MeasuredGap.qInt
          rw [setIntegral_congr_fun (by
                rw [← hU_set]; exact PhysicalDivision.measurableSet_chartSet _) hQ_eqOn,
              ← hU_set, ← hq_int m hm, hU_set]
          exact mul_div_cancel_right₀ (inp.q m) hv_pos.ne'
        rw [hmean_eq j hj, hmean_eq i hi]
        have hj_hi : inp.hi ≤ inp.q j := of_decide_eq_true hsj
        have hi_not : ¬ (inp.hi ≤ inp.q i) := of_decide_eq_false hsi
        have hi_lo : inp.q i ≤ inp.lo := (hsplit i hi).resolve_right hi_not
        change inp.hi - inp.lo ≤ inp.q j - inp.q i
        linarith
      G_pos := hctx.G_pos_ok
      M_open := hctx.M_open
      entry := fun i hi => by
        have hideal_pos : ∀ i' l', ctx.M₀.symm l' ∈ ctx.pos →
            MeasuredGap.idealTable V b3Inp i' l' = ctx.A₀ i' l' := by
          intro i' l' hl'
          unfold MeasuredGap.idealTable
          rw [href0, MeasureTheory.integral_zero, add_zero]
          change (if ctx.M₀.symm l' ∈ ctx.pos then ctx.A₀ i' l' else _) = ctx.A₀ i' l'
          exact ite_eq_left hl'
        have hres_eq : MeasuredGap.residualVal V b3Inp i = (V i).val ctx.U := by
          unfold MeasuredGap.residualVal
          rw [hU_chartSet, href0]
          simp only [MeasureTheory.integral_zero, Finset.sum_const_zero, sub_zero]
        rw [hres_eq]
        have hshort_eq : b3Inp.G₀.rowShortfall (MeasuredGap.idealTable V b3Inp) b3Inp.M₀ i =
            ctx.G_pos.rowShortfall ctx.A₀ ctx.M₀ i := by
          have hG0 : b3Inp.G₀ = ctx.G_pos := rfl
          have hM0 : b3Inp.M₀ = ctx.M₀ := rfl
          rw [hG0, hM0]
          unfold BipOpenGraph.rowShortfall
          by_cases hne : (ctx.G_pos.neighbors i).Nonempty
          · rw [dite_eq_left hne, dite_eq_left hne]
            refine Finset.sup'_congr hne rfl fun l hl => ?_
            have hl_edge := ctx.G_pos.mem_neighbors.mp hl
            have hl_pos := (hctx.G_pos_ok (i, l) hl_edge).2
            have hMi_pos := (hctx.G_pos_ok (i, ctx.M₀ i) (hctx.M_open i hi)).2
            rw [hideal_pos i l hl_pos, hideal_pos i (ctx.M₀ i) hMi_pos]
          · rw [dite_eq_right hne, dite_eq_right hne]
        rw [hshort_eq]
        exact hctx.entry i hi
      frozen_entry := fun i hi f hf => by
        unfold MeasuredGap.idealTable MeasuredGap.residualVal
        rw [hU_chartSet, href0]
        simp only [MeasureTheory.integral_zero, add_zero, Finset.sum_const_zero, sub_zero]
        have hMi_pos : ctx.M₀.symm (ctx.M₀ i) ∈ ctx.pos := by
          rw [Equiv.symm_apply_apply]; exact hi
        have hf' : ctx.M₀.symm f ∉ ctx.pos := hf
        change (if ctx.M₀.symm f ∈ ctx.pos then ctx.A₀ i f
            else min (ctx.A₀ i f)
              (ctx.A₀ i (ctx.M₀ i) + ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * recU.rval i)) ≤
          (if ctx.M₀.symm (ctx.M₀ i) ∈ ctx.pos then ctx.A₀ i (ctx.M₀ i) else _) + _
        rw [ite_eq_right hf', ite_eq_left hMi_pos]
        have hval_eq : PriceGrid.RChart.rval recU i = (V i).val ctx.U := by
          rw [← hokU.val_eq i, hrecU_set, hU_set]; rfl
        rw [hval_eq]
        exact min_le_right _ _ }
  have hQ_recU : ∀ r ∈ recU, StepConstOn b3Inp.Q r.seg :=
    fun r hr => canonStepFn_stepConstOn hsegs_val hsegs_disj hQ_step_segs r.seg
      (List.mem_map_of_mem hr)
  have href_recU : ∀ l ∈ b3Inp.refundTitles, ∀ r ∈ recU, StepConstOn (b3Inp.refund l) r.seg :=
    fun _ hl => False.elim (Finset.notMem_empty _ hl)
  have hspecQ := concreteB3Tree_specQ hyp hokU rfl hQ_recU href_recU
  have hspecN := (specN_of_specQ hspecQ).mono fun out m h => by simpa using h
  obtain ⟨heLam, hρ_log⟩ :=
    divB3_log_bounds hctx.k_ge hctx.d_pos hctx.τ_pos hd_le hΓ1 hd_pow hτ_pow
  unfold concreteDivB3
  dsimp only [RWTree.map]
  refine hspecN.bind fun out m hpost => .pure ?_
  have hpoly := concreteB3Tree_queries_poly hyp hpost rfl heLam hρ_log
  refine ⟨⟨out, m, rfl, hyp, hpost⟩, ?_⟩
  simpa [Nat.add_zero, divB3EPlus, MeasuredGap.eCl, b3Inp, divB3ToMGInput] using hpoly

/-- Well-formedness guard on `PhysicalDivision.B3In` for exporting literal `PhysicalDivision.B3Spec`. -/
def GoodDivB3In {k : ℕ} {Color : Type} (ctx : DivB3Ctx k)
    (inp : PhysicalDivision.B3In k Color) : Prop :=
  PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart) = ctx.U ∧
  PhysicalDivision.StepOn (PhysicalDivision.geo inp.chart) inp.Q ∧
  (∀ y, inp.Q y ∈ Set.Icc (0 : ℝ) 1) ∧
  inp.hi - inp.lo ≤ 1 ∧
  ctx.d_min ≤ inp.hi - inp.lo

open Classical in
/-- Guarded wrapper around `concreteDivB3` that also satisfies literal `PhysicalDivision.B3Spec`. -/
noncomputable def concreteDivB3Guarded {k : ℕ} {Color : Type}
    (ctx : DivB3Ctx k) (inp : PhysicalDivision.B3In k Color) :
    RWTree k (Option (MeasuredGap.B3Out k)) :=
  if GoodDivB3In ctx inp then concreteDivB3 ctx inp else .pure none

/-- Literal `PhysicalDivision.B3Spec` instantiation via `concreteDivB3Guarded`. -/
theorem concreteDivB3_literal_B3Spec {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {ctx : DivB3Ctx k} (hctx : ctx.Valid V)
    {d_Γ d_τ : ℕ}
    (hd_pow : 1 / ctx.d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / ctx.τnext ≤ (k : ℝ) ^ d_τ) :
    PhysicalDivision.B3Spec V ctx.pos (concreteDivB3Guarded (Color := Color) ctx)
      (fun inp optOut => GoodDivB3In ctx inp → ConcreteDivB3Post V ctx inp optOut)
      (divB3EPlus ctx)
      (b3PolyC3 (divB3CL d_Γ d_τ) (divB3CR d_Γ))
      (b3PolyCL (divB3CL d_Γ d_τ) (divB3CR d_Γ) * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) := by
  intro inp hOK hnone hq_int hlohi hsplit
  unfold concreteDivB3Guarded
  by_cases hgood : GoodDivB3In ctx inp
  · rw [ite_eq_left hgood]
    obtain ⟨hU, hQstep, hQ01, hΓ1, hdle⟩ := hgood
    have hstep := concreteDivB3_step_spec hctx (fun _ : Unit => fun _ => (0 : ℝ))
      hd_pow hτ_pow inp hOK hnone hU (fun _ _ _ _ _ => rfl) hQstep hQ01
      hq_int ⟨hlohi, hΓ1, hdle⟩ hsplit
    exact hstep.mono fun out m ⟨hp, hm⟩ => ⟨fun _ => hp, hm⟩
  · rw [ite_eq_right hgood]
    exact .pure ⟨fun hg => absurd hg hgood, Nat.zero_le _⟩

/-! ### 3.4 Step-Aware `spec_b1Loop_step` and `spec_division_step` -/

/-- Step-aware hypotheses of a Section B.1 attempt: identical to `PhysicalDivision.B1Hyp` except
using `StepRoundingSpec` and `StepSelOKOn`. -/
structure StepB1Hyp {k : ℕ} {Color : Type}
    (V : Fin k → CakeValuation)
    (P : PhysicalDivision.B1Params k Color)
    (X : PhysicalDivision.B1Ctx k Color)
    (oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut)
    (sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ))
    (Adm : ℕ → Prop) : Prop where
  nodup : X.order.Nodup
  f_nonneg : ∀ l y, 0 ≤ P.f l y
  tot_eq : ∀ j, P.tot j = (V j).val X.U
  tot_pos : ∀ j ∈ P.pos, 0 < P.tot j
  des_sub : P.des ⊆ P.pos
  eF_nonneg : 0 ≤ P.eF
  eF_le : P.eF ≤ P.eO
  eO_pos : 0 < P.eO
  Bc_le : ∀ c, X.Bc c ≤ X.Bmax
  cost_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → X.cost B R ≤ X.cost B' R'
  ends_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → X.ends B R ≤ X.ends B' R'
  adm : ∀ R : ℕ, R < P.thr → Adm R
  oracle : StepRoundingSpec V oracle Adm X.Bmax X.cost X.ends P.eF
  sel : StepSelOKOn X.order P.f sel X.Bc

/-- Lowering `P.thr` to `0` preserves `B1Inv` and inhabits a vacuous `PhysicalDivision.B1Hyp`,
allowing direct reuse of outcome lemmas (`b1_done_spec`, `b1_done_accuracy`). -/
private lemma dummyB1Hyp_thr0 {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st) :
    PhysicalDivision.B1Hyp V { P with thr := 0 } X
      (fun _ => .pure ⟨[], fun _ => false⟩) sel (fun _ => False) ∧
    PhysicalDivision.B1Inv V { P with thr := 0 } X st := by
  refine ⟨{
    nodup := H.nodup
    f_nonneg := H.f_nonneg
    tot_eq := H.tot_eq
    tot_pos := H.tot_pos
    des_sub := H.des_sub
    eF_nonneg := H.eF_nonneg
    eF_le := H.eF_le
    eO_pos := H.eO_pos
    Bc_le := H.Bc_le
    cost_mono := H.cost_mono
    ends_mono := H.ends_mono
    adm := fun _ h => absurd h (Nat.not_lt_zero _)
    oracle := fun _ _ h => h.elim
    sel := H.sel.1 }, ?_⟩
  refine ⟨hI.chartOK, hI.cover, hI.step, hI.orig, hI.own, hI.doneOwned, hI.acc,
    hI.rep, hI.cls, hI.recCount, hI.recs, hI.sep, hI.refinesRep, ?_⟩
  have hcap : ({ P with thr := 0 } : PhysicalDivision.B1Params k Color).cap ≤ P.cap := by
    unfold PhysicalDivision.B1Params.cap
    simp
  have hRmax : ({ P with thr := 0 } : PhysicalDivision.B1Params k Color).Rmax ≤ P.Rmax :=
    Nat.add_le_add_right hcap _
  have hpot : PhysicalDivision.pot { P with thr := 0 } st ≤ PhysicalDivision.pot P st := by
    unfold PhysicalDivision.pot
    dsimp only
    omega
  exact (Nat.add_le_add_left
    (Nat.mul_le_mul hpot (H.ends_mono _ _ _ _ le_rfl hRmax)) _).trans hI.len

theorem b1_done_spec_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st)
    (hw : st.waiting = []) :
    (∀ c, IsCakeBundle (PhysicalDivision.grantOf st c)) ∧
    (∀ c d, c ≠ d → Disjoint (PhysicalDivision.grantOf st c) (PhysicalDivision.grantOf st d)) ∧
    (⋃ c ∈ X.order, PhysicalDivision.grantOf st c) = X.U ∧
    (∀ j ∈ P.pos, ∀ c ∈ X.order,
      |(V j).val (PhysicalDivision.grantOf st c) - X.O j c| ≤
        ((X.order.map X.Bc).sum : ℝ) * P.tol j * (V j).val X.U) := by
  obtain ⟨H0, hI0⟩ := dummyB1Hyp_thr0 H hI
  exact PhysicalDivision.b1_done_spec H0 hI0 hw

theorem b1_done_accuracy_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st)
    (hw : st.waiting = []) {η δ : ℝ}
    (hη : ((X.order.map X.Bc).sum : ℝ) * P.eO ≤ η)
    (hδ : ((X.order.map X.Bc).sum : ℝ) * P.eF ≤ δ) :
    (∀ j ∈ P.pos, ∀ c ∈ X.order,
      |(V j).val (PhysicalDivision.grantOf st c) - X.O j c| ≤ η * (V j).val X.U) ∧
    (∀ j ∈ P.des, ∀ c ∈ X.order,
      |(V j).val (PhysicalDivision.grantOf st c) - X.O j c| ≤ δ * (V j).val X.U) := by
  obtain ⟨H0, hI0⟩ := dummyB1Hyp_thr0 H hI
  exact PhysicalDivision.b1_done_accuracy H0 hI0 hw hη hδ

private lemma tol_nonneg_step {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm) (j : Fin k) : 0 ≤ P.tol j := by
  unfold PhysicalDivision.B1Params.tol
  split_ifs
  · exact H.eF_nonneg
  · exact H.eO_pos.le

private lemma inv_last_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st)
    {c : Color} (hw : st.waiting = [c]) :
    PhysicalDivision.B1Inv V P X
      { st with chart := PhysicalDivision.grantRec c (fun _ => true) st.chart, waiting := [] } := by
  obtain ⟨pre, hord, h1, h2⟩ := hI.acc
  rw [hw] at hord h1
  have hcpre : c ∉ pre := by
    have := H.nodup; rw [hord] at this
    exact fun hc => (List.nodup_append.mp this).2.2 c hc c List.mem_cons_self rfl
  have hnoc : ∀ s ∈ PhysicalDivision.geo st.chart, s.own ≠ some c := fun s hs hsc =>
    (hI.own s hs c hsc).2 (by rw [hw]; exact List.mem_cons_self)
  refine ⟨PhysicalDivision.chartOK_grantRec c _ hI.chartOK, ?_, ?_, ?_, ?_, ?_, ?_,
    hI.rep, hI.cls, hI.recCount, ?_, hI.sep, hI.refinesRep, ?_⟩
  · show PhysicalDivision.chartSet (PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart)) = X.U
    rw [PhysicalDivision.geo_grantRec, PhysicalDivision.chartSet_map_grant, hI.cover]
  · intro l
    show PhysicalDivision.StepOn (PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart)) (P.f l)
    rw [PhysicalDivision.geo_grantRec]; exact PhysicalDivision.stepOn_map_grant c _ (hI.step l)
  · intro j l
    show PhysicalDivision.stepSum V j _ (PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart)) = _
    rw [PhysicalDivision.geo_grantRec, PhysicalDivision.stepSum_map_grant, ← hI.orig j l]
  · intro s hs d hd
    change s ∈ PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart) at hs
    rw [PhysicalDivision.geo_grantRec] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only [PhysicalDivision.grantPiece, PhysicalDivision.newOwn, Bool.and_true] at hd
    split_ifs at hd with hn
    · cases hd; exact ⟨by rw [hord]; simp, by simp⟩
    · exact ⟨(hI.own s₀ hs₀ d hd).1, by simp⟩
  · intro _ s hs
    change s ∈ PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart) at hs
    rw [PhysicalDivision.geo_grantRec] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only [PhysicalDivision.grantPiece, PhysicalDivision.newOwn, Bool.and_true]
    split_ifs with hn
    · simp
    · simpa using hn
  · refine ⟨pre ++ [c], by rw [hord]; simp, by simp, ?_⟩
    intro j hj d hd
    show |PhysicalDivision.stepSum V j (PhysicalDivision.grF d)
        (PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart)) - X.O j d| ≤ _
    rw [PhysicalDivision.geo_grantRec, PhysicalDivision.sum_map_append_singleton]
    have htol : 0 ≤ P.tol j * P.tot j :=
      mul_nonneg (tol_nonneg_step H j) (H.tot_pos j hj).le
    have hS : ((pre.map X.Bc).sum : ℝ) ≤ ((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ) := by
      have : (0 : ℝ) ≤ X.Bc c := Nat.cast_nonneg _
      linarith
    rw [mul_assoc]
    rcases List.mem_append.mp hd with hd | hd
    · have hdc : d ≠ c := fun h => hcpre (h ▸ hd)
      rw [PhysicalDivision.stepSum_grF_after_grant_ne V j hdc]
      have := h2 j hj d hd
      rw [mul_assoc] at this
      exact PhysicalDivision.b1_le_mul_of_le this hS htol
    · rw [List.mem_singleton.mp hd, PhysicalDivision.stepSum_grF_after_grant_last V j P.f c,
        PhysicalDivision.stepSum_grF_eq_zero j hnoc, zero_add]
      have := h1 j hj c List.mem_cons_self
      rw [mul_assoc] at this
      exact PhysicalDivision.b1_le_mul_of_le this hS htol
  · show ∀ rec ∈ st.recs,
        PhysicalDivision.Aligned (PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart)) rec.set ∧ _
    rw [PhysicalDivision.geo_grantRec]
    exact PhysicalDivision.recs_after_longer hI (by simp)
      (fun rec hrec => PhysicalDivision.aligned_map_grant c _ (hI.recs rec hrec).1)
  · show (PhysicalDivision.geo (PhysicalDivision.grantRec c _ st.chart)).length +
        PhysicalDivision.pot P { st with waiting := [] } * _ ≤ _
    have := hI.len
    rw [PhysicalDivision.geo_grantRec, List.length_map]
    unfold PhysicalDivision.pot at this ⊢
    rw [hw] at this
    simp only [List.length_nil, zero_add, List.length_cons] at this ⊢
    nlinarith

private lemma inv_success_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st)
    {c c' : Color} {rest : List Color} (hw : st.waiting = c :: c' :: rest)
    (hcap : PhysicalDivision.numClasses P.pos st.rep ≤ P.cap)
    {out : PhysicalDivision.RoundOut} {L : List (PhysicalDivision.RPiece k Color)}
    (hcuts : out.cuts.length ≤
      X.ends (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart)).length
        (P.readers st.rep).card)
    (hgeo : PhysicalDivision.geo L =
      PhysicalDivision.refineGeo (PhysicalDivision.geo st.chart) out.cuts)
    (hrec : ∀ s ∈ L, PhysicalDivision.RecOK V s)
    (hpass : P.AllPass (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
      (P.target (c :: c' :: rest) c) out.pick L) :
    PhysicalDivision.B1Inv V P X
      { st with chart := PhysicalDivision.grantRec c out.pick L, waiting := c' :: rest } ∧
    PhysicalDivision.b1Cost P X
      { st with chart := PhysicalDivision.grantRec c out.pick L, waiting := c' :: rest } +
        PhysicalDivision.iterCost P X (X.Bc c) = PhysicalDivision.b1Cost P X st ∧
    PhysicalDivision.pot P
      { st with chart := PhysicalDivision.grantRec c out.pick L, waiting := c' :: rest } + 1 =
        PhysicalDivision.pot P st := by
  obtain ⟨hOK, hcov, hstep, horig, hown, htgt, hgr, hal, hlen1, _⟩ :=
    PhysicalDivision.refine_facts hI hgeo hrec
  obtain ⟨pre, hord, h1, h2⟩ := hI.acc
  rw [hw] at hord h1
  have hnd := H.nodup; rw [hord] at hnd
  have hnd' := List.nodup_append.mp hnd
  have hcpre : c ∉ pre := fun hc => hnd'.2.2 c hc c List.mem_cons_self rfl
  have hcrest : c ∉ c' :: rest := (List.nodup_cons.mp hnd'.2.1).1
  have hnoc : ∀ s ∈ PhysicalDivision.geo st.chart, s.own ≠ some c := fun s hs hsc =>
    (hI.own s hs c hsc).2 (by rw [hw]; exact List.mem_cons_self)
  obtain ⟨hlenB, _, hrepB⟩ := H.sel.1 c c' rest (PhysicalDivision.geo st.chart)
    (hw ▸ PhysicalDivision.waiting_suffix hI) hI.chartOK.1 hI.step
  set bs := sel (c :: c' :: rest) (PhysicalDivision.geo st.chart)
  set p := P.target (c :: c' :: rest) c
  have hBc : (bs.length : ℝ) ≤ X.Bc c := by exact_mod_cast hlenB
  have hcomb : ∀ ψ ∈ ((fun _ : ℝ => (1 : ℝ)) ::
      (c' :: rest).map (fun j y => PhysicalDivision.seqTarget (c' :: rest) (fun l => P.f l y) j)),
      ∀ j ∈ P.pos, |PhysicalDivision.stepSum V j (PhysicalDivision.testFun ψ p out.pick)
        (PhysicalDivision.geo L)| ≤ (X.Bc c : ℝ) * (P.tol j * P.tot j) := by
    intro ψ hψ j hj
    obtain ⟨coef, hcoef, hrep⟩ := hrepB ψ hψ
    have hrep' := PhysicalDivision.rep_on_refine hI (cuts := out.cuts) hrep
    rw [← hgeo] at hrep'
    have := PhysicalDivision.abs_test_comb_le V j (fun b => bs.get b) coef hcoef out.pick hrep'
      (fun b => PhysicalDivision.tests_of_pass hrec hpass hj b)
    have htol : 0 ≤ P.tol j * P.tot j :=
      mul_nonneg (tol_nonneg_step H j) (H.tot_pos j hj).le
    exact this.trans (mul_le_mul_of_nonneg_right hBc htol)
  refine ⟨⟨PhysicalDivision.chartOK_grantRec c _ hOK, ?_, ?_, ?_, ?_, ?_, ?_,
    hI.rep, hI.cls, hI.recCount, ?_, hI.sep, hI.refinesRep, ?_⟩, ?_, ?_⟩
  · show PhysicalDivision.chartSet (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)) = X.U
    rw [PhysicalDivision.geo_grantRec, PhysicalDivision.chartSet_map_grant, hcov]
  · intro l
    show PhysicalDivision.StepOn (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)) (P.f l)
    rw [PhysicalDivision.geo_grantRec]; exact PhysicalDivision.stepOn_map_grant c _ (hstep l)
  · intro j l
    show PhysicalDivision.stepSum V j _ (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)) = _
    rw [PhysicalDivision.geo_grantRec, PhysicalDivision.stepSum_map_grant, ← horig j l]
  · intro s hs d hd
    change s ∈ PhysicalDivision.geo (PhysicalDivision.grantRec c _ L) at hs
    rw [PhysicalDivision.geo_grantRec] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only [PhysicalDivision.grantPiece, PhysicalDivision.newOwn] at hd
    split_ifs at hd with hn
    · cases hd; exact ⟨by rw [hord]; simp, hcrest⟩
    · obtain ⟨h1', h2'⟩ := hown s₀ hs₀ d hd
      exact ⟨h1', fun hm => h2' (by rw [hw]; exact List.mem_cons_of_mem c hm)⟩
  · intro h; exact absurd h (List.cons_ne_nil _ _)
  · refine ⟨pre ++ [c], by rw [hord]; simp, ?_, ?_⟩
    · intro j hj d hd
      show |PhysicalDivision.stepSum V j (PhysicalDivision.tgtF P.f (c' :: rest) d)
          (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)) - X.O j d| ≤ _
      rw [PhysicalDivision.geo_grantRec, PhysicalDivision.stepSum_tgt_after_grant V j P.f H.f_nonneg hd,
        htgt, PhysicalDivision.sum_map_append_singleton]
      have hold := h1 j hj d (List.mem_cons_of_mem c hd)
      have htest := hcomb (fun y => PhysicalDivision.seqTarget (c' :: rest) (fun l => P.f l y) d)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, hd, rfl⟩)) j hj
      calc |PhysicalDivision.stepSum V j (PhysicalDivision.tgtF P.f (c :: c' :: rest) d)
              (PhysicalDivision.geo st.chart) -
            PhysicalDivision.stepSum V j (PhysicalDivision.testFun
              (fun y => PhysicalDivision.seqTarget (c' :: rest) (fun l => P.f l y) d)
              (fun y => PhysicalDivision.seqTarget (c :: c' :: rest) (fun l => P.f l y) c)
              out.pick) (PhysicalDivision.geo L) - X.O j d|
          ≤ |PhysicalDivision.stepSum V j (PhysicalDivision.tgtF P.f (c :: c' :: rest) d)
              (PhysicalDivision.geo st.chart) - X.O j d| +
            |PhysicalDivision.stepSum V j (PhysicalDivision.testFun
              (fun y => PhysicalDivision.seqTarget (c' :: rest) (fun l => P.f l y) d)
              (fun y => PhysicalDivision.seqTarget (c :: c' :: rest) (fun l => P.f l y) c)
              out.pick) (PhysicalDivision.geo L)| := by
            rw [show ∀ a b o : ℝ, a - b - o = (a - o) - b from fun a b o => by ring]
            exact abs_sub _ _
        _ ≤ ((pre.map X.Bc).sum : ℝ) * P.tol j * P.tot j + (X.Bc c : ℝ) * (P.tol j * P.tot j) :=
            add_le_add hold htest
        _ = (((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ)) * P.tol j * P.tot j := by ring
    · intro j hj d hd
      show |PhysicalDivision.stepSum V j (PhysicalDivision.grF d)
          (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)) - X.O j d| ≤ _
      rw [PhysicalDivision.geo_grantRec, PhysicalDivision.sum_map_append_singleton]
      have htol : 0 ≤ P.tol j * P.tot j :=
        mul_nonneg (tol_nonneg_step H j) (H.tot_pos j hj).le
      have hS : ((pre.map X.Bc).sum : ℝ) ≤ ((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ) := by
        have : (0 : ℝ) ≤ X.Bc c := Nat.cast_nonneg _
        linarith
      rcases List.mem_append.mp hd with hd | hd
      · have hdc : d ≠ c := fun h => hcpre (h ▸ hd)
        rw [PhysicalDivision.stepSum_grF_after_grant_ne V j hdc, hgr]
        have := h2 j hj d hd
        rw [mul_assoc] at this ⊢
        exact PhysicalDivision.b1_le_mul_of_le this hS htol
      · rw [List.mem_singleton.mp hd, PhysicalDivision.stepSum_grF_after_grant V j P.f c (c' :: rest),
          hgr, PhysicalDivision.stepSum_grF_eq_zero j hnoc, zero_add, htgt]
        have hold := h1 j hj c List.mem_cons_self
        have htest := hcomb (fun _ => 1) List.mem_cons_self j hj
        calc |PhysicalDivision.stepSum V j (PhysicalDivision.tgtF P.f (c :: c' :: rest) c)
                (PhysicalDivision.geo st.chart) +
              PhysicalDivision.stepSum V j (PhysicalDivision.testFun (fun _ => 1)
                (fun y => PhysicalDivision.seqTarget (c :: c' :: rest) (fun l => P.f l y) c)
                out.pick) (PhysicalDivision.geo L) - X.O j c|
            ≤ |PhysicalDivision.stepSum V j (PhysicalDivision.tgtF P.f (c :: c' :: rest) c)
                (PhysicalDivision.geo st.chart) - X.O j c| +
              |PhysicalDivision.stepSum V j (PhysicalDivision.testFun (fun _ => 1)
                (fun y => PhysicalDivision.seqTarget (c :: c' :: rest) (fun l => P.f l y) c)
                out.pick) (PhysicalDivision.geo L)| := by
              rw [show ∀ a b o : ℝ, a + b - o = (a - o) + b from fun a b o => by ring]
              exact abs_add_le _ _
          _ ≤ ((pre.map X.Bc).sum : ℝ) * P.tol j * P.tot j + (X.Bc c : ℝ) * (P.tol j * P.tot j) :=
              add_le_add hold htest
          _ = (((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ)) * P.tol j * P.tot j := by ring
  · show ∀ rec ∈ st.recs,
        PhysicalDivision.Aligned (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)) rec.set ∧ _
    rw [PhysicalDivision.geo_grantRec]
    exact PhysicalDivision.recs_after_longer hI (by simpa using hlen1)
      (fun rec hrec' => PhysicalDivision.aligned_map_grant c _ (hal rec hrec'))
  · show (PhysicalDivision.geo (PhysicalDivision.grantRec c _ L)).length +
        PhysicalDivision.pot P { st with waiting := c' :: rest } * _ ≤ _
    have hl := hI.len
    rw [PhysicalDivision.geo_grantRec, List.length_map]
    have hE : out.cuts.length ≤ X.ends X.Bmax P.Rmax := hcuts.trans (H.ends_mono _ _ _ _
      (hlenB.trans (H.Bc_le c)) ((PhysicalDivision.readers_card_le P st.rep).trans
        (by unfold PhysicalDivision.B1Params.Rmax; omega)))
    unfold PhysicalDivision.pot at hl ⊢
    rw [hw] at hl
    simp only [List.length_cons] at hl ⊢
    nlinarith
  · unfold PhysicalDivision.b1Cost; rw [hw]; simp only [List.map_cons, List.sum_cons]; ring
  · unfold PhysicalDivision.pot; rw [hw]; simp only [List.length_cons]; omega

private lemma inv_fail_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st)
    {c c' : Color} {rest : List Color} (hw : st.waiting = c :: c' :: rest)
    (hcap : PhysicalDivision.numClasses P.pos st.rep ≤ P.cap)
    {out : PhysicalDivision.RoundOut} {L : List (PhysicalDivision.RPiece k Color)}
    (hcuts : out.cuts.length ≤
      X.ends (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart)).length
        (P.readers st.rep).card)
    (hacc : ∀ ρ ∈ P.readers st.rep,
      ∀ g ∈ sel (c :: c' :: rest) (PhysicalDivision.geo st.chart),
        |PhysicalDivision.stepSum V ρ
          (PhysicalDivision.testFun g (P.target (c :: c' :: rest) c) out.pick)
          (PhysicalDivision.refineGeo (PhysicalDivision.geo st.chart) out.cuts)| ≤
        P.eF / 4 * (V ρ).val (PhysicalDivision.chartSet (PhysicalDivision.geo st.chart)))
    (hgeo : PhysicalDivision.geo L =
      PhysicalDivision.refineGeo (PhysicalDivision.geo st.chart) out.cuts)
    (hrec : ∀ s ∈ L, PhysicalDivision.RecOK V s)
    (hfail : ¬ P.AllPass (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
      (P.target (c :: c' :: rest) c) out.pick L) :
    PhysicalDivision.B1Inv V P X
      (PhysicalDivision.failStep P (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
        (P.target (c :: c' :: rest) c) out.pick L st) ∧
    PhysicalDivision.b1Cost P X
      (PhysicalDivision.failStep P (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
        (P.target (c :: c' :: rest) c) out.pick L st) +
      PhysicalDivision.iterCost P X X.Bmax ≤ PhysicalDivision.b1Cost P X st ∧
    PhysicalDivision.pot P
      (PhysicalDivision.failStep P (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
        (P.target (c :: c' :: rest) c) out.pick L st) + 1 ≤ PhysicalDivision.pot P st := by
  classical
  obtain ⟨hOK, hcov, hstep, horig, hown, htgt, hgr, hal, hlen1, hlen2⟩ :=
    PhysicalDivision.refine_facts hI hgeo hrec
  obtain ⟨hlenB, hgB, -⟩ := H.sel.1 c c' rest (PhysicalDivision.geo st.chart)
    (hw ▸ PhysicalDivision.waiting_suffix hI) hI.chartOK.1 hI.step
  set bs := sel (c :: c' :: rest) (PhysicalDivision.geo st.chart)
  set p := P.target (c :: c' :: rest) c
  have hex : ∃ x : Fin k × Fin bs.length, x.1 ∈ P.pos ∧ ¬ P.Passes bs p out.pick L x.1 x.2 := by
    by_contra hne
    exact hfail fun j hj b => by_contra fun hb => hne ⟨(j, b), hj, hb⟩
  have hbud : PhysicalDivision.numClasses P.pos st.rep ≤ P.bud := hcap.trans (min_le_left _ _)
  set i := (Classical.choose hex).1
  set b := (Classical.choose hex).2
  obtain ⟨hipos, hifail⟩ : i ∈ P.pos ∧ ¬ P.Passes bs p out.pick L i b := Classical.choose_spec hex
  set g := bs.get b
  set r := st.rep i
  have hrpos : r ∈ P.pos := hI.rep.mem i hipos
  have hgmem : g ∈ bs := List.get_mem bs b
  have htotU : ∀ j, (V j).val (PhysicalDivision.chartSet (PhysicalDivision.geo st.chart)) = P.tot j :=
    fun j => by rw [hI.cover, H.tot_eq]
  have hTstep : ∀ j, PhysicalDivision.rdSum j (PhysicalDivision.testFun g p out.pick) L =
      PhysicalDivision.stepSum V j (PhysicalDivision.testFun g p out.pick) (PhysicalDivision.geo L) :=
    fun j => PhysicalDivision.rdSum_eq_stepSum j _ hrec
  have hti := H.tot_pos i hipos
  have htr := H.tot_pos r hrpos
  have hrd : r ∈ P.readers st.rep := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hipos)
  have hTr : |PhysicalDivision.rdSum r (PhysicalDivision.testFun g p out.pick) L| ≤ P.eF / 4 * P.tot r := by
    rw [hTstep, hgeo, ← htotU]; exact hacc r hrd g hgmem
  have hinot : i ∉ P.readers st.rep := by
    intro hmem
    apply hifail
    unfold PhysicalDivision.B1Params.Passes
    have h1 := hacc i hmem g hgmem
    rw [← hgeo, htotU, ← hTstep] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hti.le)
    unfold PhysicalDivision.B1Params.tol
    split_ifs <;> linarith [H.eF_nonneg, H.eF_le]
  have hides : i ∉ P.des := fun h => hinot (Finset.mem_union_right _ h)
  have hTi : P.eO * P.tot i < |PhysicalDivision.rdSum i (PhysicalDivision.testFun g p out.pick) L| := by
    have := hifail; unfold PhysicalDivision.B1Params.Passes PhysicalDivision.B1Params.tol at this
    rw [ite_eq_right hides] at this; exact not_le.mp this
  set A := PhysicalDivision.rdSum i (PhysicalDivision.testFun g p out.pick) L / P.tot i
  set B := PhysicalDivision.rdSum r (PhysicalDivision.testFun g p out.pick) L / P.tot r
  have hAB : 3 * P.eO / 4 < |A - B| := by
    have h1 : P.eO < |A| := by
      dsimp only [A]; rw [abs_div, abs_of_pos hti, lt_div_iff₀ hti]; exact hTi
    have h2 : |B| ≤ P.eO / 4 := by
      dsimp only [B]; rw [abs_div, abs_of_pos htr, div_le_iff₀ htr]
      exact hTr.trans (mul_le_mul_of_nonneg_right (by linarith [H.eF_le]) htr.le)
    have := abs_sub_abs_le_abs_sub A B
    linarith
  set N := L.length
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero h0
      have : PhysicalDivision.rdSum i (PhysicalDivision.testFun g p out.pick) L = 0 := by rw [hL0]; rfl
      rw [this, abs_zero] at hTi
      exact absurd hTi (not_lt.mpr (mul_nonneg H.eO_pos.le hti.le))
    · exact h0
  set hs := PhysicalDivision.hseq g p out.pick L
  set d : ℕ → ℝ := fun t =>
    (L.getD t ((⟨0, 0, none⟩ : PhysicalDivision.Piece Color), fun _ => 0)).2 i / P.tot i -
      (L.getD t ((⟨0, 0, none⟩ : PhysicalDivision.Piece Color), fun _ => 0)).2 r / P.tot r
  have hsumAB : ∑ t ∈ Finset.range N, hs t * d t = A - B := by
    dsimp only [A, B]
    rw [PhysicalDivision.rdSum_eq_sum_range, PhysicalDivision.rdSum_eq_sum_range,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hs, PhysicalDivision.hseq, d]; ring
  have hD : ∀ u, ∑ t ∈ Finset.range u, d t = P.prefVal L i u - P.prefVal L r u := by
    intro u
    simp only [d, PhysicalDivision.B1Params.prefVal]
    rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
  have hhs1 : ∀ t < N, |hs t| ≤ 1 := fun t _ =>
    PhysicalDivision.abs_testFun_le (fun y => hgB g hgmem y)
      (fun y => ⟨PhysicalDivision.seqTarget_nonneg (fun l => H.f_nonneg l y) _,
        PhysicalDivision.seqTarget_le_one (fun l => H.f_nonneg l y) List.mem_cons_self⟩)
      out.pick _ _
  obtain ⟨u₀, hu₀1, hu₀N, hu₀e, hbound⟩ := PhysicalDivision.exists_atom_prefix hN1 hs d hhs1
  rw [hsumAB, hD] at hbound
  set Dfun : ℕ → ℝ := fun u => P.prefVal L i u - P.prefVal L r u
  have hQ := Classical.epsilon_spec (PhysicalDivision.exists_isAtomEnd_max hN1 hs Dfun)
  set u := Classical.epsilon (fun u : ℕ => PhysicalDivision.IsAtomEnd N hs u ∧
    ∀ u', PhysicalDivision.IsAtomEnd N hs u' → |Dfun u'| ≤ |Dfun u|)
  have huN : u ≤ N := hQ.1.2.1
  have hDu : |Dfun u₀| ≤ |Dfun u| := hQ.2 u₀ ⟨hu₀1, hu₀N, hu₀e⟩
  have hM : (PhysicalDivision.atomCount N hs : ℝ) ≤ N := by
    exact_mod_cast PhysicalDivision.atomCount_le hN1 hs
  have hbig : 3 * P.eO < 8 * (N : ℝ) * |Dfun u| := by
    have h1 : |A - B| ≤ 2 * (N : ℝ) * |Dfun u| :=
      hbound.trans (mul_le_mul (by linarith) hDu (abs_nonneg _) (by positivity))
    linarith
  set Pi := P.prefVal L i u
  set Pr := P.prefVal L r u
  set vals := P.pos.image (fun j => P.prefVal L j u)
  have hPi_mem : Pi ∈ vals := Finset.mem_image_of_mem _ hipos
  have hPr_mem : Pr ∈ vals := Finset.mem_image_of_mem _ hrpos
  have hne : Pi ≠ Pr := by
    intro h
    have : Dfun u = 0 := by dsimp [Dfun, Pi, Pr] at h ⊢; linarith
    rw [this, abs_zero, mul_zero] at hbig
    linarith [H.eO_pos]
  have hxy : min Pi Pr < max Pi Pr := min_lt_max.mpr hne
  have hgapex : ∃ lh : ℝ × ℝ, PhysicalDivision.IsEmptyGap vals (min Pi Pr) (max Pi Pr) lh := by
    obtain ⟨lo, hi', h⟩ := PhysicalDivision.pd2_exists_empty_gap vals.card vals rfl
      (min_rec' (· ∈ vals) hPi_mem hPr_mem) (max_rec' (· ∈ vals) hPi_mem hPr_mem) hxy
    exact ⟨(lo, hi'), h⟩
  have hgap := Classical.epsilon_spec hgapex
  set gap := Classical.epsilon (PhysicalDivision.IsEmptyGap vals (min Pi Pr) (max Pi Pr))
  obtain ⟨_, _, hxlo, hlohi, hhiy, hwidth, hempty⟩ := hgap
  set w := gap.2 - gap.1
  have hw0 : 0 < w := by dsimp [w]; linarith
  have hcardk : (vals.card : ℝ) ≤ k := by
    have h1 : vals.card ≤ P.pos.card := Finset.card_image_le
    have h2 : P.pos.card ≤ k := by simpa using Finset.card_le_univ P.pos
    exact_mod_cast h1.trans h2
  have hrecw : 3 * P.eO ≤ 8 * k * (N : ℝ) * w := by
    have h1 : max Pi Pr - min Pi Pr = |Dfun u| := by
      dsimp [Dfun, Pi, Pr]; rw [max_sub_min_eq_abs]; exact abs_sub_comm _ _
    have h2 : ((vals.card : ℝ) - 1) * w ≤ k * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0.le
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  set mid := (gap.1 + gap.2) / 2
  set side : Fin k → Bool := fun j => decide (P.prefVal L j u < mid)
  have hsplit : ∀ j ∈ P.pos, P.prefVal L j u ≤ gap.1 ∨ gap.2 ≤ P.prefVal L j u := by
    intro j hj
    have := hempty _ (Finset.mem_image_of_mem _ hj)
    by_contra hcon; push Not at hcon; exact this ⟨hcon.1, hcon.2⟩
  have hside_true : ∀ j ∈ P.pos, side j = true ↔ P.prefVal L j u ≤ gap.1 := by
    intro j hj
    simp only [side, decide_eq_true_eq]
    constructor
    · intro h; rcases hsplit j hj with h' | h'
      · exact h'
      · exfalso; dsimp [mid] at h; linarith
    · intro h; dsimp [mid]; linarith
  have hsep_new : ∀ j ∈ P.pos, ∀ j' ∈ P.pos, side j ≠ side j' →
      w ≤ |P.prefVal L j u - P.prefVal L j' u| := by
    intro j hj j' hj' hjj
    have hc : ∀ a ∈ P.pos, side a = false → gap.2 ≤ P.prefVal L a u := by
      intro a ha hfa
      rcases hsplit a ha with h' | h'
      · exact absurd ((hside_true a ha).mpr h') (by rw [hfa]; decide)
      · exact h'
    cases hsj : side j
    · have hj'1 : side j' = true := by
        cases hsj' : side j'
        · exact absurd (hsj.trans hsj'.symm) hjj
        · rfl
      have a1 := hc j hj hsj
      have a2 := (hside_true j' hj').mp hj'1
      rw [abs_of_nonneg (by linarith)]; dsimp [w]; linarith
    · have hj'0 : side j' = false := by
        cases hsj' : side j'
        · rfl
        · exact absurd (hsj.trans hsj'.symm) hjj
      have a1 := (hside_true j hj).mp hsj
      have a2 := hc j' hj' hj'0
      rw [abs_of_nonpos (by linarith)]; dsimp [w]; linarith
  have hside_ir : side i ≠ side r := by
    intro heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : side i = true := (hside_true i hipos).mpr (by
        have : min Pi Pr = Pi := min_eq_left hlt.le
        rw [this] at hxlo; exact hxlo)
      have h2 : side r = true := heq ▸ h1
      have h3 := (hside_true r hrpos).mp h2
      have : max Pi Pr = Pr := max_eq_right hlt.le
      rw [this] at hhiy; linarith
    · have h1 : side r = true := (hside_true r hrpos).mpr (by
        have : min Pi Pr = Pr := min_eq_right hgt.le
        rw [this] at hxlo; exact hxlo)
      have h2 : side i = true := heq.symm ▸ h1
      have h3 := (hside_true i hipos).mp h2
      have : max Pi Pr = Pi := max_eq_left hgt.le
      rw [this] at hhiy; linarith
  have hfs : PhysicalDivision.failStep P bs p out.pick L st =
      { chart := L, waiting := st.waiting, rep := PhysicalDivision.splitRep P.pos st.rep side,
        recs := ⟨PhysicalDivision.chartSet (PhysicalDivision.geo (L.take u)),
          fun j => P.prefVal L j u, w⟩ :: st.recs } := by
    unfold PhysicalDivision.failStep
    rw [dite_eq_left hex]
  rw [hfs]
  have hcls1 := PhysicalDivision.numClasses_splitRep_ge hI.rep side hipos hside_ir
  have hcls2 := PhysicalDivision.numClasses_splitRep_le P.pos st.rep side
  obtain ⟨pre, hord, h1, h2⟩ := hI.acc
  have hE : out.cuts.length ≤ X.ends X.Bmax P.Rmax := hcuts.trans (H.ends_mono _ _ _ _
    (hlenB.trans (H.Bc_le c)) ((PhysicalDivision.readers_card_le P st.rep).trans
      (by unfold PhysicalDivision.B1Params.Rmax; omega)))
  refine ⟨⟨hOK, hcov, hstep, horig, hown,
    fun h => absurd (hw.symm.trans h) (List.cons_ne_nil _ _), ?_,
    PhysicalDivision.repOK_splitRep hI.rep side, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨pre, hord, fun j hj c' hc' => (htgt j _ c').symm ▸ h1 j hj c' hc',
      fun j hj c' hc' => (hgr j c').symm ▸ h2 j hj c' hc'⟩
  · show PhysicalDivision.numClasses P.pos (PhysicalDivision.splitRep P.pos st.rep side) ≤ 2 * P.bud
    omega
  · show (_ :: st.recs).length + 1 ≤
        PhysicalDivision.numClasses P.pos (PhysicalDivision.splitRep P.pos st.rep side)
    simp only [List.length_cons]; have := hI.recCount; omega
  · intro rec hrec'
    rcases List.mem_cons.mp hrec' with rfl | hrec'
    · have hgt : PhysicalDivision.geo (L.take u) = (PhysicalDivision.geo L).take u := by
        simp [PhysicalDivision.geo, List.map_take]
      refine ⟨?_, ?_, PhysicalDivision.measurableSet_chartSet _,
        fun j _ => PhysicalDivision.prefVal_eq_val hOK huN j, hw0, ?_⟩
      · show PhysicalDivision.Aligned (PhysicalDivision.geo L)
            (PhysicalDivision.chartSet (PhysicalDivision.geo (L.take u)))
        rw [hgt]; exact PhysicalDivision.aligned_take hOK.1 u
      · show PhysicalDivision.chartSet (PhysicalDivision.geo (L.take u)) ⊆ X.U
        rw [hgt, ← hcov]
        intro x hx
        simp only [PhysicalDivision.chartSet, Set.mem_iUnion] at hx ⊢
        obtain ⟨t, ht, hx⟩ := hx
        exact ⟨t, List.mem_of_mem_take ht, hx⟩
      · simpa [PhysicalDivision.geo] using hrecw
    · exact PhysicalDivision.recs_after_longer hI hlen1 hal rec hrec'
  · intro j hj j' hj' hne'
    change PhysicalDivision.splitRep P.pos st.rep side j ≠
      PhysicalDivision.splitRep P.pos st.rep side j' at hne'
    by_cases hrj : st.rep j = st.rep j'
    · have hsd : side j ≠ side j' := by
        intro hsd
        apply hne'
        rw [PhysicalDivision.splitRep_eq, PhysicalDivision.splitRep_eq P.pos st.rep side j',
          hrj, hsd]
      exact ⟨_, List.mem_cons_self, hsep_new j hj j' hj' hsd⟩
    · obtain ⟨rec, hrec', hrw⟩ := hI.sep j hj j' hj' hrj
      exact ⟨rec, List.mem_cons_of_mem _ hrec', hrw⟩
  · intro j hj j' hj' heq
    exact hI.refinesRep j hj j' hj' (PhysicalDivision.splitRep_eq_imp hI.rep side hj hj' heq).1
  · have hl := hI.len
    unfold PhysicalDivision.pot at hl ⊢
    simp only at hl ⊢
    have hp1 : P.cap + 1 -
        PhysicalDivision.numClasses P.pos (PhysicalDivision.splitRep P.pos st.rep side) + 1 ≤
        P.cap + 1 - PhysicalDivision.numClasses P.pos st.rep := by omega
    nlinarith
  · unfold PhysicalDivision.b1Cost
    simp only
    have hp1 : P.cap + 1 -
        PhysicalDivision.numClasses P.pos (PhysicalDivision.splitRep P.pos st.rep side) + 1 ≤
        P.cap + 1 - PhysicalDivision.numClasses P.pos st.rep := by omega
    nlinarith
  · unfold PhysicalDivision.pot; simp only; omega

/-- **Step-Aware Section B.1 Loop Specification (`spec_b1Loop_step`)**:
executes `PhysicalDivision.b1Loop` using any `StepRoundingSpec` oracle (such as
`concreteStepRoundOracle` or `concreteGeneralRoundOracle`) and `StepSelOKOn` selector
(`PhysicalDivision.cramerSel`). -/
theorem spec_b1Loop_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.B1State k Color),
      PhysicalDivision.B1Inv V P X st → PhysicalDivision.pot P st < fuel →
      RWTree.Spec V (PhysicalDivision.B1Post V P X) (PhysicalDivision.b1Cost P X st)
        (PhysicalDivision.b1Loop P oracle sel fuel st)
  | 0, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, st, hI, hfuel => by
      show RWTree.Spec V (PhysicalDivision.B1Post V P X) (PhysicalDivision.b1Cost P X st)
        (PhysicalDivision.b1Body P oracle sel
          (PhysicalDivision.b1Loop P oracle sel fuel) st st.waiting)
      match hw : st.waiting with
      | [] =>
          simp only [PhysicalDivision.b1Body]
          exact RWTree.Spec.pure ⟨hI, hw⟩
      | [c] =>
          simp only [PhysicalDivision.b1Body]
          exact RWTree.Spec.pure ⟨inv_last_step H hI hw, rfl⟩
      | c :: c' :: rest =>
          simp only [PhysicalDivision.b1Body]
          split_ifs with hthr hbud
          · exact RWTree.Spec.pure ⟨hI, hthr⟩
          · exact RWTree.Spec.pure ⟨hI, hbud, not_le.mp hthr⟩
          · have hsuf : (c :: c' :: rest) <:+ X.order := hw ▸ PhysicalDivision.waiting_suffix hI
            obtain ⟨hlenB, hgB, -⟩ := H.sel.1 c c' rest (PhysicalDivision.geo st.chart)
              hsuf hI.chartOK.1 hI.step
            have hg_step := H.sel.2 c c' rest (PhysicalDivision.geo st.chart)
              hsuf hI.chartOK.1 hI.step
            let J := c :: c' :: rest
            let bs := sel J (PhysicalDivision.geo st.chart)
            have hcap : PhysicalDivision.numClasses P.pos st.rep ≤ P.cap := by
              have h1 := not_lt.mp hbud
              have h2 := PhysicalDivision.numClasses_le_card P.pos st.rep
              have h3 := not_le.mp hthr
              unfold PhysicalDivision.B1Params.cap; omega
            have hRle : (P.readers st.rep).card ≤ P.Rmax :=
              (PhysicalDivision.readers_card_le P st.rep).trans
                (by unfold PhysicalDivision.B1Params.Rmax; omega)
            have hadm : Adm (P.readers st.rep).card :=
              H.adm _ (lt_of_le_of_lt (PhysicalDivision.readers_card_le P st.rep) (not_le.mp hthr))
            have hp01 : ∀ y, 0 ≤ P.target J c y ∧ P.target J c y ≤ 1 := fun y =>
              ⟨PhysicalDivision.seqTarget_nonneg (fun l => H.f_nonneg l y) _,
                PhysicalDivision.seqTarget_le_one (fun l => H.f_nonneg l y) List.mem_cons_self⟩
            have hor := H.oracle ⟨st.chart, P.target J c, bs, P.readers st.rep⟩
              hI.chartOK hadm (hlenB.trans (H.Bc_le c))
              (stepOn_b1Target P J c hI.step) hg_step hp01 hgB
            have hcostc : X.cost bs.length (P.readers st.rep).card +
                k * X.ends bs.length (P.readers st.rep).card ≤
                PhysicalDivision.iterCost P X (X.Bc c) :=
              add_le_add (H.cost_mono _ _ _ _ hlenB hRle)
                (Nat.mul_le_mul_left _ (H.ends_mono _ _ _ _ hlenB hRle))
            have hcost_split : PhysicalDivision.b1Cost P X st =
                PhysicalDivision.iterCost P X (X.Bc c) +
                (((c' :: rest).map fun c => PhysicalDivision.iterCost P X (X.Bc c)).sum +
                  (P.cap + 1 - PhysicalDivision.numClasses P.pos st.rep) *
                    PhysicalDivision.iterCost P X X.Bmax) := by
              unfold PhysicalDivision.b1Cost; rw [hw]; simp only [List.map_cons, List.sum_cons]; ring
            have hIC : PhysicalDivision.iterCost P X (X.Bc c) ≤
                PhysicalDivision.iterCost P X X.Bmax :=
              add_le_add (H.cost_mono _ _ _ _ (H.Bc_le c) le_rfl)
                (Nat.mul_le_mul_left _ (H.ends_mono _ _ _ _ (H.Bc_le c) le_rfl))
            refine (RWTree.Spec.bind hor (q₂ := k * X.ends bs.length (P.readers st.rep).card +
                (PhysicalDivision.b1Cost P X st - PhysicalDivision.iterCost P X (X.Bc c)))
                fun out hout => ?_).mono_budget ?_
            · obtain ⟨hcuts, hacc⟩ := hout
              refine (RWTree.Spec.bind (PhysicalDivision.spec_refineRec V out.cuts st.chart
                hI.chartOK.1 hI.chartOK.2)
                (q₂ := PhysicalDivision.b1Cost P X st - PhysicalDivision.iterCost P X (X.Bc c))
                fun L hL => ?_).mono_budget
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcuts) _)
              obtain ⟨hgeo, hrec⟩ := hL
              split_ifs with hpass
              · obtain ⟨hI', hcost', hpot'⟩ := inv_success_step H hI hw hcap hcuts hgeo hrec hpass
                exact (spec_b1Loop_step H fuel _ hI' (by omega)).mono_budget (by omega)
              · obtain ⟨hI', hcost', hpot'⟩ :=
                  inv_fail_step H hI hw hcap hcuts hacc hgeo hrec hpass
                exact (spec_b1Loop_step H fuel _ hI' (by omega)).mono_budget (by omega)
            · show X.cost bs.length (P.readers st.rep).card +
                  (k * X.ends bs.length (P.readers st.rep).card +
                    (PhysicalDivision.b1Cost P X st - PhysicalDivision.iterCost P X (X.Bc c))) ≤
                PhysicalDivision.b1Cost P X st
              have : PhysicalDivision.iterCost P X (X.Bc c) ≤ PhysicalDivision.b1Cost P X st := by
                rw [hcost_split]; omega
              omega

theorem spec_b1Attempt_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st) :
    RWTree.Spec V (PhysicalDivision.B1Post V P X) (PhysicalDivision.b1Cost P X st)
      (PhysicalDivision.b1Loop P oracle sel (PhysicalDivision.pot P st + 1) st) :=
  spec_b1Loop_step H _ st hI (Nat.lt_succ_self _)

/-- **Step-Aware Bounded-Population Rounding (`small_population_rounding_step`)**:
when `P.des = P.pos`, `P.bud = k`, and `P.thr = 2 * k + 2`, every positive buyer is designated,
so `b1Loop` completes with `st'.waiting = []` in one attempt using at most `b1Cost P X st` queries. -/
theorem small_population_rounding_step {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} {P : PhysicalDivision.B1Params k Color}
    {X : PhysicalDivision.B1Ctx k Color}
    {oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut}
    {sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)}
    {Adm : ℕ → Prop}
    (H : StepB1Hyp V P X oracle sel Adm)
    (hdes : P.des = P.pos) (hbud : P.bud = k) (hthr : P.thr = 2 * k + 2)
    {st : PhysicalDivision.B1State k Color} (hI : PhysicalDivision.B1Inv V P X st) :
    RWTree.Spec V
      (fun res => ∃ st', res = .done st' ∧ PhysicalDivision.B1Inv V P X st' ∧ st'.waiting = [])
      (PhysicalDivision.b1Cost P X st)
      (PhysicalDivision.b1Loop P oracle sel (PhysicalDivision.pot P st + 1) st) := by
  have hposk : P.pos.card ≤ k := by simpa using Finset.card_le_univ P.pos
  refine (spec_b1Attempt_step H hI).mono_post fun res hres => ?_
  cases res with
  | done st' => exact ⟨st', rfl, hres⟩
  | stopThr st' =>
      exfalso
      have h1 := hres.2
      have h2 := PhysicalDivision.numClasses_le_card P.pos st'.rep
      rw [hthr, hdes] at h1
      omega
  | stopBud st' =>
      exfalso
      have h1 := hres.2.1
      have h2 := PhysicalDivision.numClasses_le_card P.pos st'.rep
      rw [hbud] at h1
      omega
  | fuelOut _ => exact absurd hres id

/-- Step-aware hypotheses of a Section B.4 division: identical to `PhysicalDivision.DivHyp`
except using `StepRoundingSpec`, `StepSelOKOn`, and `StepB3Spec`. -/
structure StepDivHyp {k : ℕ} {Base Out : Type}
    (V : Fin k → CakeValuation)
    (D : PhysicalDivision.DivData k Base)
    (E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p))
    (oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut)
    (sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ))
    (b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out)
    (Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop)
    (ePlus : Out → ℕ) (Adm : ℕ → Prop) : Prop where
  k_pos : 1 ≤ k
  tot_eq : ∀ j, D.tot j = (V j).val E.U
  tot_pos : ∀ j ∈ D.pos, 0 < D.tot j
  C_sub : D.C ⊆ D.pos
  ordB_nodup : D.ordB.Nodup
  ordB_ne : D.ordB ≠ []
  f₀_nonneg : ∀ b y, 0 ≤ D.f₀ b y
  f₁_nonneg : ∀ b y, 0 ≤ D.f₁ b y
  Λ_nonneg : 0 ≤ D.Λ
  f₁_shift : ∃ κ' : Base → ℝ, ∀ b y, D.f₁ b y = D.f₀ b y - κ' b
  sum₀ : ∀ y, (D.ordB.map fun b => D.f₀ b y).sum = 1
  sum₁ : ∀ y, (D.ordB.map fun b => D.f₁ b y).sum + 2 * D.p * D.Λ = 1
  eF_nonneg : 0 ≤ D.eF
  eF_le : D.eF ≤ D.eO
  eO_pos : 0 < D.eO
  Bc_le : ∀ c, E.Bc c ≤ E.Bmax
  cost_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → E.cost B R ≤ E.cost B' R'
  ends_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → E.ends B R ≤ E.ends B' R'
  adm : ∀ R : ℕ, R < D.thr → Adm R
  oracle : StepRoundingSpec V oracle Adm E.Bmax E.cost E.ends D.eF
  sel : ∀ opt,
    (∀ Q c₀, opt = some (Q, c₀) → (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1) →
    StepSelOKOn (D.order opt) (D.rates opt) (sel (D.rates opt)) E.Bc
  iter : ∀ B R, E.cost B R + k * E.ends B R ≤ E.κ * B * R
  sumBc : ∀ opt, ((D.order opt).map E.Bc).sum ≤ E.σ
  Bmax_thr : E.Bmax * (D.thr + 1) ≤ E.σ
  L₀_ge : 2 ≤ E.L₀
  η_pos : 0 < E.η
  G_eq : D.G = (E.L₀ * (k + 2)) ^ 6
  d_eq : D.d = E.η / PhysicalDivision.P0 E.L₀ k ^ (E.a₀ + 7)
  width : E.η / PhysicalDivision.P0 E.L₀ k ^ E.a₀ ≤ 3 * D.eO / (8 * k * E.Nglob)
  thr_ge : 4 ≤ D.thr
  b3 : StepB3Spec V E.U D.pos (D.d / ((k : ℝ) + 1)) D.f₀ b3 Post3 ePlus E.c₃ E.L₃

private lemma stepB1Hyp_of_div {k : ℕ} {Base Out : Type}
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p))
    (hdes : st.des ⊆ D.pos)
    (hopt : ∀ Q c₀, st.opt = some (Q, c₀) → (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1) :
    StepB1Hyp V (D.attP st) (D.attX V E st) oracle (sel (D.rates st.opt)) Adm where
  nodup := D.order_nodup H.ordB_nodup st.opt
  f_nonneg := D.rates_nonneg H.f₀_nonneg H.f₁_nonneg H.Λ_nonneg hopt
  tot_eq := H.tot_eq
  tot_pos := H.tot_pos
  des_sub := hdes
  eF_nonneg := H.eF_nonneg
  eF_le := H.eF_le
  eO_pos := H.eO_pos
  Bc_le := H.Bc_le
  cost_mono := H.cost_mono
  ends_mono := H.ends_mono
  adm := H.adm
  oracle := H.oracle
  sel := H.sel st.opt hopt

/-- Convert `StepDivHyp` into a dummy `PhysicalDivision.DivHyp` at a dummy oracle/b3 when
`D.thr = 0` is NOT needed: wait — `PhysicalDivision.DivHyp` requires `4 ≤ D.thr`, so instead we
prove the 4 short controller helper lemmas directly using `PhysicalDivision`'s public algebra! -/
private lemma pot_mul_ends_le_step {k : ℕ} {Base Out : Type}
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)) :
    PhysicalDivision.pot (D.attP st) (D.attSt st) * E.ends E.Bmax (D.attP st).Rmax ≤ D.W E := by
  unfold PhysicalDivision.pot PhysicalDivision.DivData.W
  have h1 := PhysicalDivision.order_length_le D st.opt
  have h2 : (D.attP st).cap ≤ D.thr := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : st.des.card ≤ k := by simpa using Finset.card_le_univ st.des
  have h4 : (D.attP st).Rmax ≤ D.thr + k := by
    unfold PhysicalDivision.B1Params.Rmax; exact Nat.add_le_add h2 h3
  refine Nat.mul_le_mul ?_ (H.ends_mono _ _ _ _ le_rfl h4)
  show (D.order st.opt).length + ((D.attP st).cap + 1 - PhysicalDivision.numClasses D.pos st.rep) ≤ _
  omega

private lemma goodCoef_exists_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)}
    {s1 : PhysicalDivision.B1State k (PhysicalDivision.DColor Base D.p)}
    (hI : PhysicalDivision.B1Inv V (D.attP st) (D.attX V E st) s1)
    (hlen : (PhysicalDivision.geo s1.chart).length ≤ E.Nglob)
    (hr : 2 ≤ PhysicalDivision.numClasses D.pos s1.rep) :
    ∃ c, PhysicalDivision.GoodCoef D.pos s1.rep s1.recs D.d D.G c := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (show 1 < (D.pos.image s1.rep).card by unfold PhysicalDivision.numClasses at hr; omega)
  obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨rec₀, hrec₀, -⟩ := hI.sep j₁ hj₁ j₂ hj₂ hab
  have hm : 1 ≤ s1.recs.length := List.length_pos_of_mem hrec₀
  have hmk : s1.recs.length ≤ k := by
    have h1 := hI.recCount
    have h2 := PhysicalDivision.numClasses_le_card D.pos s1.rep
    have h3 : D.pos.card ≤ k := by simpa using Finset.card_le_univ D.pos
    unfold PhysicalDivision.DivData.attP at h1 h2
    simp only at h1 h2; omega
  have hwidth : ∀ rec ∈ s1.recs,
      E.η / PhysicalDivision.P0 E.L₀ k ^ E.a₀ ≤ rec.width := by
    intro rec hrec
    obtain ⟨-, -, -, -, hw0, hwb⟩ := hI.recs rec hrec
    refine H.width.trans ?_
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast H.k_pos
    have hlenR : ((PhysicalDivision.geo s1.chart).length : ℝ) ≤ E.Nglob := by exact_mod_cast hlen
    have hN : (0 : ℝ) < E.Nglob := by
      by_contra hN; push Not at hN
      have : ((PhysicalDivision.geo s1.chart).length : ℝ) ≤ 0 := hlenR.trans hN
      have : (8 * k * ((PhysicalDivision.geo s1.chart).length : ℝ)) * rec.width ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) this) hw0.le
      have : 3 * (D.attP st).eO ≤ 0 := hwb.trans (by linarith)
      simp [PhysicalDivision.DivData.attP] at this; linarith [H.eO_pos]
    rw [div_le_iff₀ (by positivity)]
    have : 8 * k * ((PhysicalDivision.geo s1.chart).length : ℝ) * rec.width ≤
        rec.width * (8 * k * E.Nglob) := by
      have := mul_le_mul_of_nonneg_left hlenR (show (0 : ℝ) ≤ 8 * k * rec.width by positivity)
      nlinarith
    exact (show 3 * D.eO ≤ 8 * k * ((PhysicalDivision.geo s1.chart).length : ℝ) * rec.width
      from hwb).trans this
  set pairs := (D.pos ×ˢ D.pos).filter (fun x : Fin k × Fin k => s1.rep x.1 ≠ s1.rep x.2)
  have hpairs : pairs.card ≤ k ^ 2 := by
    calc pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = k ^ 2 := by simp [sq]
  have hsep : ∀ x ∈ pairs, ∃ m, E.η / PhysicalDivision.P0 E.L₀ k ^ E.a₀ ≤
      |PhysicalDivision.recMat s1.recs x.1 m - PhysicalDivision.recMat s1.recs x.2 m| := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx1
    obtain ⟨rec, hrec, hrw⟩ := hI.sep x.1 hp1 x.2 hp2 hx2
    obtain ⟨n, rfl⟩ := List.mem_iff_get.mp hrec
    exact ⟨n, (hwidth _ hrec).trans hrw⟩
  obtain ⟨c, hc⟩ := PhysicalDivision.exists_grid_separating_coeffs_P0 (Buyer := Fin k)
    H.k_pos H.L₀_ge hm hmk (PhysicalDivision.recMat s1.recs) pairs hpairs H.η_pos hsep
  refine ⟨fun m => Fin.cast H.G_eq.symm (c m), fun j hj j' hj' hne => ?_⟩
  rw [PhysicalDivision.gridMean_cast, PhysicalDivision.gridMean_cast, H.d_eq]
  exact hc (j, j') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj'⟩, hne⟩)

private lemma inv_restart_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)} {fuel : ℕ}
    (hC : PhysicalDivision.InvC V D E st (fuel + 1))
    {s1 : PhysicalDivision.B1State k (PhysicalDivision.DColor Base D.p)}
    (hI : PhysicalDivision.B1Inv V (D.attP st) (D.attX V E st) s1)
    (hbud : st.bud < PhysicalDivision.numClasses D.pos s1.rep)
    (hthr : PhysicalDivision.numClasses D.pos s1.rep + st.des.card < D.thr) :
    PhysicalDivision.InvC V D E (D.restart st s1) fuel := by
  classical
  set r := PhysicalDivision.numClasses D.pos s1.rep
  have hlen : (PhysicalDivision.geo s1.chart).length + fuel * D.W E ≤ E.Nglob := by
    have h1 := hI.len
    have h2 := hC.len
    have h3 := pot_mul_ends_le_step H st
    change (PhysicalDivision.geo s1.chart).length + _ ≤
      (PhysicalDivision.geo st.chart).length +
        PhysicalDivision.pot (D.attP st) (D.attSt st) * E.ends E.Bmax (D.attP st).Rmax at h1
    nlinarith
  have hr8 : 8 * (D.s + 1) < r := lt_of_le_of_lt hC.bud_ge hbud
  have hrpos : r ≤ D.pos.card := PhysicalDivision.numClasses_le_card _ _
  have hposk : D.pos.card ≤ k := by simpa using Finset.card_le_univ D.pos
  have hCk : D.C.card ≤ k := by simpa using Finset.card_le_univ D.C
  have hs : D.s = k - D.C.card := rfl
  have hgood := goodCoef_exists_step H hI (by nlinarith [Nat.zero_le (fuel * D.W E)]) (by omega)
  have hrecs1 : ∀ rec ∈ s1.recs, rec.set ⊆ E.U ∧ MeasurableSet rec.set ∧
      ∀ j ∈ D.pos, rec.val j = (V j).val rec.set / D.tot j := fun rec hrec =>
    ⟨(hI.recs rec hrec).2.1, (hI.recs rec hrec).2.2.1, (hI.recs rec hrec).2.2.2.1⟩
  obtain ⟨hQ01, hQint, hQsep⟩ := PhysicalDivision.statOf_spec D hgood hrecs1 H.tot_pos
  have hqmem : ∀ j ∈ D.pos, (D.statOf s1.rep s1.recs).2 j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    PhysicalDivision.statOf_mean_mem D
      (fun rec hrec => ⟨(hrecs1 rec hrec).1, (hrecs1 rec hrec).2.2⟩) H.tot_pos H.tot_eq hj
  obtain ⟨m, hmed, hmeq⟩ := PhysicalDivision.medianOf_spec D (D.statOf s1.rep s1.recs).2 (by omega)
  have hdes_inj : Set.InjOn s1.rep st.des := fun i hi j hj hij =>
    hC.des_inj hi hj (hI.refinesRep i (H.C_sub (hC.des_C hi)) j (H.C_sub (hC.des_C hj)) hij)
  have hcard_ge := PhysicalDivision.designate_card_ge (pos := D.pos) (C := D.C) (des := st.des) hI.rep
  have hcard_le := PhysicalDivision.designate_card_le (pos := D.pos) (rep := s1.rep)
    H.C_sub hC.des_C hdes_inj
  set des' := PhysicalDivision.designate D.pos D.C s1.rep st.des
  have hstepQ : PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart)
      (D.statOf s1.rep s1.recs).1 := by
    unfold PhysicalDivision.DivData.statOf; rw [dite_eq_left hgood]
    exact PhysicalDivision.stepOn_statQ hI.chartOK.1 _ _ _ fun rec hrec => (hI.recs rec hrec).1
  obtain ⟨hOKr, hnoner, hsetr, hlenr, hstepr, halr⟩ := PhysicalDivision.resetChart_facts hI.chartOK
  obtain ⟨κ', hκ⟩ := H.f₁_shift
  have hf0 : ∀ b, PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart) (D.f₀ b) := by
    intro b
    cases hopt : st.opt with
    | none =>
        have hst := hI.step (.inl b)
        simp only [PhysicalDivision.DivData.attP, hopt] at hst
        exact hst
    | some qc =>
        intro s hs' y hy
        have hst := hI.step (.inl b) s hs' y hy
        simp only [PhysicalDivision.DivData.attP, hopt, PhysicalDivision.DivData.rates, hκ] at hst
        linarith
  have hf1 : ∀ b, PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart) (D.f₁ b) :=
    fun b s hs' y hy => by rw [hκ, hκ, hf0 b s hs' y hy]
  set st' := D.restart st s1
  have hopt' : st'.opt =
      some ((D.statOf s1.rep s1.recs).1, D.medianOf (D.statOf s1.rep s1.recs).2) := rfl
  have hrates_step : ∀ c, PhysicalDivision.StepOn
      (PhysicalDivision.geo (PhysicalDivision.resetChart s1.chart)) (D.rates st'.opt c) :=
    D.rates_step (fun b => hstepr _ (hf0 b)) (fun b => hstepr _ (hf1 b)) (by
      intro Q c₀ h
      rw [hopt'] at h
      cases h
      exact hstepr _ hstepQ)
  refine ⟨?_, hnoner, PhysicalDivision.designate_subset hC.des_C,
    PhysicalDivision.designate_injOn hdes_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine PhysicalDivision.b1Inv_init (P := D.attP st') (X := D.attX V E st') hOKr hnoner
      (hsetr.trans hI.cover) hrates_step ?_ (fun _ _ => rfl) hI.rep
      ?_ hI.recCount ?_ hI.sep (fun _ _ _ _ h => h) le_rfl ?_
    · intro s _; exact D.sum_rates (H.sum₀ s.lo) (H.sum₁ s.lo) st'.opt
    · show r ≤ 2 * r; omega
    · intro rec hrec
      obtain ⟨hal, hsub, hmeas, hv, hw, hb⟩ := hI.recs rec hrec
      refine ⟨halr _ hal, hsub, hmeas, hv, hw, ?_⟩
      rw [hlenr]; exact hb
    · show D.order st'.opt ≠ []
      rw [hopt']; simp [PhysicalDivision.DivData.order, H.ordB_ne]
  · show 8 * (D.s + 1) ≤ 2 * r; omega
  · intro h; exact absurd h (by rw [hopt']; simp)
  · intro Q c₀ h
    rw [hopt'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hQ01, ?_, ?_⟩
    · show 7 * D.s + 8 < des'.card; omega
    · omega
    · show 2 * des'.card ≤ 2 * r; omega
    · show 7 * (2 * r) < 16 * des'.card; omega
    · show 2 * r ≤ 2 * D.thr; omega
    · show des'.card < D.thr; omega
    · rw [hmeq]; exact hqmem m.1 m.2
    · refine ⟨(D.statOf s1.rep s1.recs).2, fun j hj => by rw [hQint j hj],
        ⟨m, hmed, hmeq.symm⟩, ?_, hqmem⟩
      intro i hi j hj hij
      have hiC := PhysicalDivision.designate_subset hC.des_C hi
      have hjC := PhysicalDivision.designate_subset hC.des_C hj
      exact hQsep i (H.C_sub hiC) j (H.C_sub hjC)
        (fun h => hij (PhysicalDivision.designate_injOn hdes_inj hi hj h))
  · have := hC.fuel_bud; show 1 ≤ fuel; omega
  · have := hC.fuel_bud; show k + 2 ≤ fuel + 2 * r; omega
  · show (PhysicalDivision.geo (PhysicalDivision.resetChart s1.chart)).length +
        fuel * D.W E ≤ E.Nglob
    rw [hlenr]; exact hlen

private lemma attempt_cost_cases_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)} {fuel : ℕ}
    (hC : PhysicalDivision.InvC V D E st fuel) {acc m : ℕ}
    (hacc : PhysicalDivision.AccOK D E st acc)
    (hm : m ≤ PhysicalDivision.b1Cost (D.attP st) (D.attX V E st) (D.attSt st)) :
    acc + m ≤ D.firstCost E + 6 * E.σ * E.κ * (if st.opt.isSome then st.bud else 0) ∧
    (st.opt.isSome → acc + m ≤ D.firstCost E + 6 * E.σ * E.κ * st.bud) ∧
    (st.opt = none → acc + m ≤ D.firstCost E) := by
  have hc : m ≤ 2 * E.σ * E.κ * (D.attP st).Rmax := by
    refine hm.trans ?_
    unfold PhysicalDivision.b1Cost PhysicalDivision.iterCost
    set R := (D.attP st).Rmax
    have h1 : ((D.attSt st).waiting.map fun c =>
        (D.attX V E st).cost ((D.attX V E st).Bc c) R +
          k * (D.attX V E st).ends ((D.attX V E st).Bc c) R).sum ≤ E.κ * E.σ * R :=
      (PhysicalDivision.sum_map_le_mul _ _ E.Bc E.κ R fun _ => H.iter _ _).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (H.sumBc st.opt)))
    have h2 : ((D.attP st).cap + 1 - PhysicalDivision.numClasses (D.attP st).pos (D.attSt st).rep) *
        ((D.attX V E st).cost (D.attX V E st).Bmax R +
          k * (D.attX V E st).ends (D.attX V E st).Bmax R) ≤ E.σ * E.κ * R := by
      have hcap' : (D.attP st).cap + 1 -
          PhysicalDivision.numClasses (D.attP st).pos (D.attSt st).rep ≤ D.thr + 1 := by
        have : (D.attP st).cap ≤ D.thr := (min_le_right _ _).trans (min_le_right _ _)
        omega
      calc _ ≤ (D.thr + 1) * (E.κ * E.Bmax * R) := Nat.mul_le_mul hcap' (H.iter E.Bmax R)
        _ = E.κ * (E.Bmax * (D.thr + 1)) * R := by ring
        _ ≤ E.κ * E.σ * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ H.Bmax_thr)
        _ = E.σ * E.κ * R := by ring
    calc _ ≤ E.κ * E.σ * R + E.σ * E.κ * R := add_le_add h1 h2
      _ = 2 * E.σ * E.κ * R := by ring
  have hR : (D.attP st).Rmax = (D.attP st).cap + st.des.card := rfl
  have hcap : (D.attP st).cap ≤ st.bud := min_le_left _ _
  have hcapp : (D.attP st).cap ≤ D.p := (min_le_right _ _).trans (min_le_left _ _)
  cases hopt : st.opt with
  | none =>
      obtain ⟨hdes, hbud⟩ := hC.first hopt
      have hacc0 := hacc.1 hopt
      have hRle : (D.attP st).Rmax ≤ 8 * min (1 + min D.p D.s) D.thr := by
        rw [hR, hdes, Finset.card_empty]
        have : (D.attP st).cap ≤ 8 * (D.s + 1) := hbud ▸ hcap
        have hct : (D.attP st).cap ≤ D.thr := (min_le_right _ _).trans (min_le_right _ _)
        omega
      have hm' : m ≤ D.firstCost E := by
        unfold PhysicalDivision.DivData.firstCost
        calc m ≤ 2 * E.σ * E.κ * (D.attP st).Rmax := hc
          _ ≤ 2 * E.σ * E.κ * (8 * min (1 + min D.p D.s) D.thr) := Nat.mul_le_mul_left _ hRle
          _ = 16 * E.σ * E.κ * min (1 + min D.p D.s) D.thr := by ring
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
        IsEmpty.forall_iff, forall_const, true_and]
      constructor <;> omega
  | some qc =>
      obtain ⟨Q, c₀⟩ := qc
      have hRF := hC.restart Q c₀ hopt
      have hacc1 := hacc.2 (by simp [hopt])
      have hm' : m ≤ 3 * E.σ * E.κ * st.bud := by
        calc m ≤ 2 * E.σ * E.κ * (D.attP st).Rmax := hc
          _ ≤ 2 * E.σ * E.κ * (st.bud + st.des.card) := by
              rw [hR]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hcap _)
          _ ≤ 3 * E.σ * E.κ * st.bud := by
              have := hRF.des_le
              have h2 : 2 * (st.bud + st.des.card) ≤ 3 * st.bud := by omega
              nlinarith [Nat.mul_le_mul_left (E.σ * E.κ) h2]
      simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, IsEmpty.forall_iff, and_true,
        forall_const]
      constructor <;> nlinarith

private lemma b3_ready_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)} {fuel : ℕ}
    (hC : PhysicalDivision.InvC V D E st (fuel + 1))
    {s1 : PhysicalDivision.B1State k (PhysicalDivision.DColor Base D.p)}
    (hI : PhysicalDivision.B1Inv V (D.attP st) (D.attX V E st) s1)
    (hthr : D.thr ≤ PhysicalDivision.numClasses D.pos s1.rep + st.des.card) :
    st.des.card ≤ PhysicalDivision.numClasses D.pos s1.rep ∧
    D.GapOK s1.rep (D.b3In s1).q ((D.b3In s1).lo, (D.b3In s1).hi) ∧
    PhysicalDivision.ChartOK V (D.b3In s1).chart ∧
    (∀ s ∈ PhysicalDivision.geo (D.b3In s1).chart, s.own = none) ∧
    PhysicalDivision.chartSet (PhysicalDivision.geo (D.b3In s1).chart) = E.U ∧
    (∀ b : Base, PhysicalDivision.StepOn (PhysicalDivision.geo (D.b3In s1).chart) (D.f₀ b)) ∧
    PhysicalDivision.StepOn (PhysicalDivision.geo (D.b3In s1).chart) (D.b3In s1).Q ∧
    (∀ y, (D.b3In s1).Q y ∈ Set.Icc (0 : ℝ) 1) ∧
    (D.b3In s1).hi - (D.b3In s1).lo ≤ 1 ∧
    (∀ j ∈ D.pos,
      (D.b3In s1).q j * (V j).val (PhysicalDivision.chartSet (PhysicalDivision.geo (D.b3In s1).chart)) =
        ∫ x in PhysicalDivision.chartSet (PhysicalDivision.geo (D.b3In s1).chart),
          (D.b3In s1).Q x ∂(V j).measure) := by
  classical
  have hdes_inj : Set.InjOn s1.rep st.des := fun i hi j hj hij =>
    hC.des_inj hi hj (hI.refinesRep i (H.C_sub (hC.des_C hi)) j (H.C_sub (hC.des_C hj)) hij)
  have ht : st.des.card ≤ PhysicalDivision.numClasses D.pos s1.rep := by
    unfold PhysicalDivision.numClasses
    rw [← Finset.card_image_of_injOn hdes_inj]
    exact Finset.card_le_card (Finset.image_subset_image (hC.des_C.trans H.C_sub))
  have hr2 : 2 ≤ PhysicalDivision.numClasses D.pos s1.rep := by have := H.thr_ge; omega
  have hlen : (PhysicalDivision.geo s1.chart).length + fuel * D.W E ≤ E.Nglob := by
    have h1 := hI.len; have h2 := hC.len; have h3 := pot_mul_ends_le_step H st
    change (PhysicalDivision.geo s1.chart).length + _ ≤
      (PhysicalDivision.geo st.chart).length +
        PhysicalDivision.pot (D.attP st) (D.attSt st) * E.ends E.Bmax (D.attP st).Rmax at h1
    nlinarith
  have hgood := goodCoef_exists_step H hI (by nlinarith [Nat.zero_le (fuel * D.W E)]) hr2
  have hrecs1 : ∀ rec ∈ s1.recs, rec.set ⊆ E.U ∧ MeasurableSet rec.set ∧
      ∀ j ∈ D.pos, rec.val j = (V j).val rec.set / D.tot j := fun rec hrec =>
    ⟨(hI.recs rec hrec).2.1, (hI.recs rec hrec).2.2.1, (hI.recs rec hrec).2.2.2.1⟩
  obtain ⟨hQ01, hQint, hQsep⟩ := PhysicalDivision.statOf_spec D hgood hrecs1 H.tot_pos
  have hqmem : ∀ j ∈ D.pos, (D.statOf s1.rep s1.recs).2 j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    PhysicalDivision.statOf_mean_mem D
      (fun rec hrec => ⟨(hrecs1 rec hrec).1, (hrecs1 rec hrec).2.2⟩) H.tot_pos H.tot_eq hj
  have hd : 0 < D.d := by
    rw [H.d_eq]
    have : (0 : ℝ) < PhysicalDivision.P0 E.L₀ k := by
      unfold PhysicalDivision.P0; have : (2 : ℝ) ≤ E.L₀ := by exact_mod_cast H.L₀_ge
      positivity
    exact div_pos H.η_pos (pow_pos this _)
  have hgap : ∃ lh, D.GapOK s1.rep (D.statOf s1.rep s1.recs).2 lh := by
    obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := PhysicalDivision.exists_central_subgap (Buyer := Fin k)
      (D.statOf s1.rep s1.recs).2 (D.pos.image s1.rep)
      (by unfold PhysicalDivision.numClasses at hr2; exact hr2) hd
      (fun a ha b hb hab => by
        obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.mp hb
        refine hQsep _ (hI.rep.mem ja hja) _ (hI.rep.mem jb hjb) ?_
        rw [hI.rep.idem ja hja, hI.rep.idem jb hjb]; exact hab)
    exact ⟨(lo, hi), h1, by simpa using h2, h3, h4, h5⟩
  have hgap_spec : D.GapOK s1.rep (D.b3In s1).q ((D.b3In s1).lo, (D.b3In s1).hi) :=
    Classical.epsilon_spec hgap
  have hstepQ : PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart)
      (D.statOf s1.rep s1.recs).1 := by
    unfold PhysicalDivision.DivData.statOf; rw [dite_eq_left hgood]
    exact PhysicalDivision.stepOn_statQ hI.chartOK.1 _ _ _ fun rec hrec => (hI.recs rec hrec).1
  obtain ⟨hOKr, hnoner, hsetr, -, hstepr, -⟩ := PhysicalDivision.resetChart_facts hI.chartOK
  obtain ⟨κ', hκ⟩ := H.f₁_shift
  have hf0 : ∀ b, PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart) (D.f₀ b) := by
    intro b
    cases hopt : st.opt with
    | none =>
        have hst := hI.step (.inl b)
        simp only [PhysicalDivision.DivData.attP, hopt] at hst
        exact hst
    | some _ =>
        intro s hs' y hy
        have hst := hI.step (.inl b) s hs' y hy
        simp only [PhysicalDivision.DivData.attP, hopt, PhysicalDivision.DivData.rates, hκ] at hst
        linarith
  have hΓ_le1 : (D.b3In s1).hi - (D.b3In s1).lo ≤ 1 := by
    have hc1 := hgap_spec.2.2.2.1
    have hc2 := hgap_spec.2.2.2.2
    dsimp only at hc1 hc2
    have hne1 : ((D.pos.image s1.rep).filter (fun a => (D.b3In s1).q a ≤ (D.b3In s1).lo)).Nonempty :=
      Finset.card_pos.mp (by unfold PhysicalDivision.numClasses at hr2; omega)
    have hne2 : ((D.pos.image s1.rep).filter (fun a => (D.b3In s1).hi ≤ (D.b3In s1).q a)).Nonempty :=
      Finset.card_pos.mp (by unfold PhysicalDivision.numClasses at hr2; omega)
    obtain ⟨a₁, ha₁⟩ := hne1
    obtain ⟨ha₁_im, ha₁_le⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha₁_im
    have hq₁ := (hqmem _ (hI.rep.mem j₁ hj₁)).1
    obtain ⟨a₂, ha₂⟩ := hne2
    obtain ⟨ha₂_im, ha₂_ge⟩ := Finset.mem_filter.mp ha₂
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp ha₂_im
    have hq₂ := (hqmem _ (hI.rep.mem j₂ hj₂)).2
    change (D.statOf s1.rep s1.recs).2 (s1.rep j₁) ≤ (D.b3In s1).lo at ha₁_le
    change (D.b3In s1).hi ≤ (D.statOf s1.rep s1.recs).2 (s1.rep j₂) at ha₂_ge
    linarith
  refine ⟨ht, hgap_spec, hOKr, hnoner, hsetr.trans hI.cover, fun b => hstepr _ (hf0 b),
    hstepr _ hstepQ, hQ01, hΓ_le1, fun j hj => ?_⟩
  show (D.statOf s1.rep s1.recs).2 j *
      (V j).val (PhysicalDivision.chartSet (PhysicalDivision.geo (PhysicalDivision.resetChart s1.chart))) =
    ∫ x in PhysicalDivision.chartSet (PhysicalDivision.geo (PhysicalDivision.resetChart s1.chart)),
      (D.statOf s1.rep s1.recs).1 x ∂(V j).measure
  rw [hsetr, hI.cover]
  show _ * (V j).val E.U = ∫ x in E.U, _ ∂(V j).measure
  rw [← H.tot_eq, hQint j hj]

/-- **Step-Aware Section B.4 Controller Specification (`spec_divLoop_step`)**:
produces literal `PhysicalDivision.DivPost` and `PhysicalDivision.DivCost` so that
`PhysicalDivision.divCost_charge` and `PhysicalDivision.amortized_division_cost` apply directly. -/
theorem spec_divLoop_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)) (acc : ℕ),
      PhysicalDivision.InvC V D E st fuel →
      PhysicalDivision.AccOK D E st acc →
      PhysicalDivision.SpecN V
        (fun out m =>
          PhysicalDivision.DivPost V D E Post3 out ∧ acc + m ≤ PhysicalDivision.DivCost D E ePlus out)
        (PhysicalDivision.divLoop D oracle sel b3 fuel st)
  | 0, _, _, hC, _ => absurd hC.fuel_pos (by omega)
  | fuel + 1, st, acc, hC, hacc => by
      have hopt01 : ∀ Q c₀, st.opt = some (Q, c₀) →
          (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1 :=
        fun Q c₀ h => ⟨(hC.restart Q c₀ h).Q01, (hC.restart Q c₀ h).c01⟩
      have hH := stepB1Hyp_of_div H st (hC.des_C.trans H.C_sub) hopt01
      have hspec := PhysicalDivision.SpecN.of_spec (spec_b1Attempt_step hH hC.b1)
      unfold PhysicalDivision.divLoop
      refine PhysicalDivision.SpecN.bind hspec fun res m₁ ⟨hpost, hm₁⟩ => ?_
      obtain ⟨hcost, hcost_some, hcost_none⟩ := attempt_cost_cases_step H hC hacc hm₁
      cases res with
      | done s1 =>
          obtain ⟨hI, hw⟩ := hpost
          refine PhysicalDivision.SpecN.pure ⟨⟨hI, hw, hC.des_C, ?_, hC.first, hC.restart⟩,
            by simp only [PhysicalDivision.DivCost]; omega⟩
          intro i hi j hj hij
          exact hC.des_inj hi hj (hI.refinesRep i (H.C_sub (hC.des_C hi)) j
            (H.C_sub (hC.des_C hj)) hij)
      | stopBud s1 =>
          obtain ⟨hI, hbud, hthr⟩ := hpost
          have hC' := inv_restart_step H hC hI hbud hthr
          have hacc' : PhysicalDivision.AccOK D E (D.restart st s1) (acc + m₁) := by
            refine ⟨fun h => absurd h (by simp [PhysicalDivision.DivData.restart]), fun _ => ?_⟩
            show acc + m₁ ≤ D.firstCost E +
              3 * E.σ * E.κ * (2 * PhysicalDivision.numClasses D.pos s1.rep)
            cases hopt : st.opt with
            | none =>
                have := hcost_none hopt
                nlinarith [Nat.zero_le (3 * E.σ * E.κ *
                  (2 * PhysicalDivision.numClasses D.pos s1.rep))]
            | some _ =>
                have h1 := hcost_some (by simp [hopt])
                have h2 : st.bud ≤ PhysicalDivision.numClasses D.pos s1.rep := hbud.le
                nlinarith [Nat.mul_le_mul_left (6 * E.σ * E.κ) h2]
          exact (spec_divLoop_step H fuel _ _ hC' hacc').mono fun out m h =>
            ⟨h.1, by rw [← Nat.add_assoc]; exact h.2⟩
      | stopThr s1 =>
          obtain ⟨hI, hthr⟩ := hpost
          obtain ⟨ht, hgap, hOK, hnone, hU, hf0_step, hQstep, hQ01, hΓ1, hint⟩ :=
            b3_ready_step H hC hI hthr
          refine PhysicalDivision.SpecN.bind
            (H.b3 (D.b3In s1) hOK hnone hU hf0_step hQstep hQ01 hint
              ⟨hgap.1, hΓ1, hgap.2.1⟩ fun j _ => hgap.2.2.1 j)
            fun out m₂ hout =>
              PhysicalDivision.SpecN.pure ⟨⟨hout.1, rfl, hI.rep, hgap, hthr, ht, hC.first,
                fun h => ?_⟩, ?_⟩
          · obtain ⟨⟨Q, c₀⟩, hqc⟩ := Option.isSome_iff_exists.mp h
            exact (hC.restart Q c₀ hqc).bud_thr
          · simp only [PhysicalDivision.DivCost]
            have := hout.2
            omega
      | fuelOut _ => exact absurd hpost id

/-- **Step-Aware Section B.4 Division Theorem (`spec_division_step`)**:
starting from the initial recorded bank `L`, `divLoop` terminates with literal
`PhysicalDivision.DivPost` using at most `PhysicalDivision.DivCost` queries. -/
theorem spec_division_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {L : List (PhysicalDivision.RPiece k (PhysicalDivision.DColor Base D.p))}
    (hOK : PhysicalDivision.ChartOK V L)
    (hnone : ∀ s ∈ PhysicalDivision.geo L, s.own = none)
    (hU : PhysicalDivision.chartSet (PhysicalDivision.geo L) = E.U)
    (hstep : ∀ b, PhysicalDivision.StepOn (PhysicalDivision.geo L) (D.f₀ b))
    {r₀ : Fin k} (hr₀ : r₀ ∈ D.pos)
    (hN : (PhysicalDivision.geo L).length + (k + 2) * D.W E ≤ E.Nglob) :
    PhysicalDivision.SpecN V
      (fun out m =>
        PhysicalDivision.DivPost V D E Post3 out ∧ m ≤ PhysicalDivision.DivCost D E ePlus out)
      (PhysicalDivision.divLoop D oracle sel b3 (k + 2) (D.initState L r₀)) := by
  classical
  have hcls : PhysicalDivision.numClasses D.pos (fun _ : Fin k => r₀) = 1 := by
    unfold PhysicalDivision.numClasses
    rw [Finset.image_const ⟨r₀, hr₀⟩, Finset.card_singleton]
  obtain ⟨κ', hκ⟩ := H.f₁_shift
  have hf1 : ∀ b, PhysicalDivision.StepOn (PhysicalDivision.geo L) (D.f₁ b) :=
    fun b s hs y hy => by rw [hκ, hκ, hstep b s hs y hy]
  have hinvC : PhysicalDivision.InvC V D E (D.initState L r₀) (k + 2) := by
    refine ⟨?_, hnone, by simp [PhysicalDivision.DivData.initState],
      by simp [PhysicalDivision.DivData.initState],
      by simp [PhysicalDivision.DivData.initState],
      fun _ => ⟨rfl, rfl⟩,
      fun Q c₀ h => absurd h (by simp [PhysicalDivision.DivData.initState]),
      by omega, by simp [PhysicalDivision.DivData.initState], hN⟩
    refine PhysicalDivision.b1Inv_init
      (P := D.attP (D.initState L r₀)) (X := D.attX V E (D.initState L r₀))
      hOK hnone hU (D.rates_step hstep hf1 (by simp [PhysicalDivision.DivData.initState]))
      (fun s _ => D.sum_rates (H.sum₀ s.lo) (H.sum₁ s.lo) none) (fun _ _ => rfl)
      ⟨fun _ _ => hr₀, fun _ _ => rfl⟩
      (show PhysicalDivision.numClasses D.pos (fun _ : Fin k => r₀) ≤ 8 * (D.s + 1) by omega)
      (show 0 + 1 ≤ PhysicalDivision.numClasses D.pos (fun _ : Fin k => r₀) by omega)
      (by simp [PhysicalDivision.DivData.initState])
      (fun _ _ _ _ h => absurd rfl h) (fun _ _ _ _ h => h) le_rfl
      (show D.order none ≠ [] by simp [PhysicalDivision.DivData.order, H.ordB_ne])
  exact (spec_divLoop_step H (k + 2) _ 0 hinvC
    ⟨fun _ => rfl, fun h => absurd h (by simp [PhysicalDivision.DivData.initState])⟩).mono
    fun out m h => ⟨h.1, by simpa using h.2⟩

/-- Step-aware analogue of `PhysicalDivision.optionData_valid` after a successful restart. -/
theorem optionData_valid_step {k : ℕ} {Base Out : Type} [DecidableEq Base]
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)}
    {s1 : PhysicalDivision.B1State k (PhysicalDivision.DColor Base D.p)}
    (hpost : PhysicalDivision.DivPost V D E Post3 (.rounded st s1)) {Q : ℝ → ℝ} {c₀ : ℝ}
    (hopt : st.opt = some (Q, c₀)) {q : Fin k → ℝ}
    (hq : ∀ j ∈ D.pos, q j * D.tot j = ∫ x in E.U, Q x ∂(V j).measure)
    (hmed : ∃ m, PhysicalDivision.IsRankMedian D.pos q m ∧ q m = c₀)
    (hsep : ∀ i ∈ st.des, ∀ j ∈ st.des, i ≠ j → D.d ≤ |q i - q j|)
    {η δ : ℝ} (hδ0 : 0 ≤ δ) (hδη : δ ≤ η) (hΛ : 0 < D.Λ)
    (hηacc : (((D.order st.opt).map E.Bc).sum : ℝ) * D.eO ≤ η)
    (hδacc : (((D.order st.opt).map E.Bc).sum : ℝ) * D.eF ≤ δ)
    (hpsep : 4 * δ < 3 * D.Λ * D.d / 8) (hpg : D.Λ * D.d / 8 ≤ η) :
    (D.optionData V s1 q c₀ η δ st.des).Valid := by
  classical
  obtain ⟨hI, hw, hdesC, -, -, hRF⟩ := hpost
  have hRF' := hRF Q c₀ hopt
  have hopt01 : ∀ Q' c₀', st.opt = some (Q', c₀') →
      (∀ y, Q' y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀' ∈ Set.Icc (0 : ℝ) 1 := by
    intro Q' c₀' h
    rw [hopt] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hRF'.Q01, hRF'.c01⟩
  have H1 := stepB1Hyp_of_div H st (hdesC.trans H.C_sub) hopt01
  obtain ⟨hacc, haccD⟩ := b1_done_accuracy_step H1 hI hw hηacc hδacc
  have hdes_pos : st.des ⊆ D.pos := hdesC.trans H.C_sub
  have hcard : 1 ≤ Fintype.card D.pos := by
    have := hRF'.many
    rw [Fintype.card_coe]
    have := Finset.card_le_card hdes_pos
    omega
  have hQint : ∀ j, IntegrableOn Q E.U (V j).measure := by
    intro j
    have hst := hI.step (D.optColor true ⟨0, hcard⟩)
    have hst' : PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart)
        (D.rates (some (Q, c₀)) (D.optColor true ⟨0, hcard⟩)) := by
      simp only [PhysicalDivision.DivData.attP] at hst; rwa [hopt] at hst
    have hQstep : PhysicalDivision.StepOn (PhysicalDivision.geo s1.chart) Q := by
      intro s hs y hy
      have h : D.optRate Q c₀ true y = D.optRate Q c₀ true s.lo := hst' s hs y hy
      simp only [PhysicalDivision.DivData.optRate, ↓reduceIte, one_mul] at h
      have h' := mul_left_cancel₀ hΛ.ne' h
      linarith
    have := (PhysicalDivision.integral_eq_stepSum (F := Q) V j hI.chartOK.1 hQstep).1
    rwa [hI.cover] at this
  have hval : ∀ (x : Bool) (i : D.pos) (a : Fin (Fintype.card D.pos)),
      |(V i).val (PhysicalDivision.grantOf s1 (D.optColor x a)) / D.tot i -
          D.Λ * (1 + (if x then 1 else -1) * (q i - c₀) / 4)| ≤
        (D.optionData V s1 q c₀ η δ st.des).err i := by
    intro x i a
    have hi := i.2
    have ht := H.tot_pos i hi
    have hO : (D.attX V E st).O i (D.optColor x a) =
        D.Λ * D.tot i * (1 + (if x then 1 else -1) * (q i - c₀) / 4) := by
      show ∫ y in E.U, D.rates st.opt (D.optColor x a) y ∂(V i).measure = _
      rw [hopt]
      exact PhysicalDivision.integral_optRate D i (hQint i) x (hq i hi) (H.tot_eq i)
    have hbound : |(V i).val (PhysicalDivision.grantOf s1 (D.optColor x a)) -
        (D.attX V E st).O i (D.optColor x a)| ≤
        (D.optionData V s1 q c₀ η δ st.des).err i * D.tot i := by
      unfold PhysicalDivision.OptionData.err PhysicalDivision.DivData.optionData
      simp only [Finset.mem_subtype]
      rw [H.tot_eq]
      split_ifs with hid
      · exact haccD i hid _ (by
          show D.optColor x a ∈ D.order st.opt; rw [hopt]
          exact PhysicalDivision.optColor_mem_order D Q c₀ x a)
      · exact hacc i hi _ (by
          show D.optColor x a ∈ D.order st.opt; rw [hopt]
          exact PhysicalDivision.optColor_mem_order D Q c₀ x a)
    rw [hO] at hbound
    rw [show (V i).val (PhysicalDivision.grantOf s1 (D.optColor x a)) / D.tot i -
        D.Λ * (1 + (if x then 1 else -1) * (q i - c₀) / 4) =
        ((V i).val (PhysicalDivision.grantOf s1 (D.optColor x a)) -
          D.Λ * D.tot i * (1 + (if x then 1 else -1) * (q i - c₀) / 4)) / D.tot i by
      field_simp, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact hbound
  obtain ⟨m, hm, hmq⟩ := hmed
  refine ⟨hcard, hδ0, hδη, hΛ, ?_, fun i a => ?_, fun i a => ?_, ?_, ?_, ?_, hpsep, hpg⟩
  · show 0 < D.d
    rw [H.d_eq]
    have : (0 : ℝ) < PhysicalDivision.P0 E.L₀ k := by
      unfold PhysicalDivision.P0; have : (2 : ℝ) ≤ E.L₀ := by exact_mod_cast H.L₀_ge
      positivity
    exact div_pos H.η_pos (pow_pos this _)
  · have := hval true i a
    simp only [↓reduceIte, one_mul] at this
    exact this
  · have := hval false i a
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    show |(V i).val (PhysicalDivision.grantOf s1 (D.optColor false a)) / D.tot i -
      D.Λ * (1 - (q i - c₀) / 4)| ≤ _
    rw [show D.Λ * (1 - (q i - c₀) / 4) = D.Λ * (1 + -1 * (q i - c₀) / 4) by ring]
    exact this
  · show (Finset.univ.filter (fun i : D.pos => q i < c₀)).card < (Fintype.card D.pos + 1) / 2
    rw [← hmq]; exact hm.1
  · show (Fintype.card D.pos + 1) / 2 ≤ (Finset.univ.filter (fun i : D.pos => q i ≤ c₀)).card
    rw [← hmq]; exact hm.2
  · intro i hi j hj hij
    simp only [PhysicalDivision.DivData.optionData, Finset.mem_subtype] at hi hj
    exact hsep i hi j hj (fun h => hij (Subtype.ext h))

end StepPhysicalDivision

/-! ## Section 4: Unconditional Appendix B Physical Division Compiler (`compilePhysicalDivision`) -/

section UnconditionalPhysicalDivision

/-! ### 4.1 Universal Appendix B.4–B.5 Constants, Refund-Enabled B.3 Callback, and Chart Lifters -/

/-- Universal Section B.4 base scale `L₀ = 1000` (`P₀ = 1000 (k + 2)`). -/
def divL0 : ℕ := 1000

/-- Universal Section B.4 separating-width exponent `a₀ = 25`. -/
def divA0 : ℕ := 25

/-- Universal Section B.4 option-rate exponent `D₀ = 21002` (`Λ = P₀^{-21002}`, so `2 p Λ < P₀^{-21000} / 4`). -/
@[irreducible] def divD0 : ℕ := 21002

/-- Universal bounded-population cutoff `K₀ = 16` (`4 ≤ ⌈k^{0.95}⌉₊` for all `k ≥ 16`). -/
def divCutoffK0 : ℕ := 16

/-- Universal polynomial degree exponent `B_deg = 12` for `concreteStepRoundOracle` (`2 Bmax k ≤ k^{12}`). -/
def divBDeg : ℝ := 12

/-- Universal polynomial inverse-error exponent `B_err = 12000000` for `concreteStepRoundOracle`
(`8 / eF ≤ k^{12000000}` whenever `β ≥ Λ^{30}`). -/
def divBErr : ℝ := 12000000

/-- Universal inverse-gap exponent `d_Γ = 12000000` for Section B.3 at `stopThr`
(`1 / (d / (k + 1)) ≤ k^{12000000}` whenever `β ≥ Λ^{30}`). -/
@[irreducible] def divDGamma : ℕ := 12000000

/-- Universal inverse-tolerance exponent `d_τ = 132` for Section B.3 (`1 / τ_k ≤ k^{132}`). -/
@[irreducible] def divDTau : ℕ := 132

/-- Universal inverse-residual-floor exponent `d_r = 84` (`r_* ≥ (1000 k)^{-84}`). -/
@[irreducible] def divDRstar : ℕ := 84

/-- Universal linear coefficient `σ₀ = 200000` bounding `E.σ ≤ σ₀ * k` for `d₀ ≤ 4` and
`h ≤ 100 * ⌈k^{1/20}⌉₊`. -/
def divSigma0 : ℕ := 200000

/-- Universal per-reader basis-query factor `κ₀ = concreteStepRoundKappa0 12 400000`. -/
noncomputable def divKappa0 : ℕ :=
  concreteStepRoundKappa0 divBDeg divBErr

/-- Log-exponent `cL` for Section B.3 with residual density floor `1 / rstar ≤ k^{d_r}`. -/
def divB3RefundCL (d_Γ d_τ d_r : ℕ) : ℕ :=
  divB3CL d_Γ d_τ + d_r + 2

/-- Extra `k² ⌈k^{0.95}⌉₊` coefficient paying Round 1's refund rounding `b3CostRes k e rstar H`
when `H ≤ 100 * ⌈k^{1/20}⌉₊`. -/
noncomputable def b3RefundExtraCL (cL : ℕ) : ℕ :=
  ⌈1024 * (204 * (generalMomentConstant : ℝ) *
    ((2 / Real.log 2 + 21 + (cL : ℝ)) / Real.log 4))⌉₊

/-- Total `cL` factor for refund-enabled Section B.3 at `stopThr`. -/
noncomputable def b3RefundPolyCL (cL cR : ℕ) : ℕ :=
  b3PolyCL cL cR + b3RefundExtraCL cL

private lemma divB3Refund_log_bounds {k d_Γ d_τ d_r : ℕ} {Γ τnext d_min rstar : ℝ}
    (hk2 : 2 ≤ k) (hd0 : 0 < d_min) (hτ0 : 0 < τnext) (hr0 : 0 < rstar)
    (hd_le : d_min ≤ Γ) (hΓ1 : Γ ≤ 1)
    (hd_pow : 1 / d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / τnext ≤ (k : ℝ) ^ d_τ)
    (hr_pow : 1 / rstar ≤ (k : ℝ) ^ d_r) :
    Real.log (1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR rstar)) ≤
      (divB3RefundCL d_Γ d_τ d_r : ℝ) * Real.log (k : ℝ) ∧
    Real.log (2 / MeasuredGap.rhoR k Γ) ≤
      (divB3CR d_Γ : ℝ) * Real.log (k : ℝ) := by
  obtain ⟨hlog1, hlog_ρ⟩ := divB3_log_bounds hk2 hd0 hτ0 hd_le hΓ1 hd_pow hτ_pow
  refine ⟨?_, hlog_ρ⟩
  have hk1 : 1 ≤ k := by omega
  have hΓ0 : 0 < Γ := lt_of_lt_of_le hd0 hd_le
  have hkR2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have he_pos : 0 < defaultB3Tol k Γ τnext :=
    (defaultB3Tol_admissible hk1 hΓ0 hΓ1 hτ0).e_pos
  have hlam1_pos : 0 < MeasuredGap.lamR 1 := by unfold MeasuredGap.lamR; norm_num
  have hlam_eq : 1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR rstar) =
      (1 / (defaultB3Tol k Γ τnext * MeasuredGap.lamR 1)) * (1 / rstar) := by
    unfold MeasuredGap.lamR
    field_simp [he_pos.ne', hr0.ne']
  have h4_le : (1 : ℝ) / rstar ≤ (k : ℝ) ^ (d_r + 2) := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact hr_pow.trans (pow_le_pow_right₀ hk1R (by omega))
  have hlog_r : Real.log (1 / rstar) ≤ ((d_r + 2 : ℕ) : ℝ) * Real.log (k : ℝ) := by
    calc Real.log (1 / rstar)
        ≤ Real.log ((k : ℝ) ^ (d_r + 2)) := Real.log_le_log (one_div_pos.mpr hr0) h4_le
      _ = ((d_r + 2 : ℕ) : ℝ) * Real.log (k : ℝ) := Real.log_pow _ _
  rw [hlam_eq, Real.log_mul (one_div_pos.mpr (mul_pos he_pos hlam1_pos)).ne'
    (one_div_pos.mpr hr0).ne']
  unfold divB3RefundCL
  push_cast at hlog_r ⊢
  linarith

private lemma b3CostRes_refund_le {k H cL : ℕ} {e rstar : ℝ}
    (hk2 : 2 ≤ k) (he_pos : 0 < e) (he_half : e < 1 / 2)
    (hr_pos : 0 < rstar) (hr_le1 : rstar ≤ 1)
    (hH : H ≤ 100 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊)
    (heLam : Real.log (1 / (e * MeasuredGap.lamR rstar)) ≤ (cL : ℝ) * Real.log (k : ℝ)) :
    b3CostRes k e rstar H ≤ b3RefundExtraCL cL * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log 4
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  set L2 := Real.log (2 * (k : ℝ))
  have hL2_ge_ℓ : ℓ ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2_ge_log2 : Real.log 2 ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2_pos : 0 < L2 := lt_of_lt_of_le hℓ hL2_ge_ℓ
  have hlogk_le_L2 : Real.log (k : ℝ) ≤ L2 := Real.log_le_log hkpos (by linarith)
  have hrpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := by
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hceil_rpow : (⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20))).le
    linarith
  have hHR_rpow : (H : ℝ) ≤ 200 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 : (H : ℝ) ≤ 100 * (⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℝ) := by exact_mod_cast hH
    linarith
  have hrpow_le_k : (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) := by
    calc (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  have hH4_rpow : (H : ℝ) + 4 ≤ 204 * (k : ℝ) ^ ((1 : ℝ) / 20) := by linarith
  have hH4_k : (H : ℝ) + 4 ≤ 204 * (k : ℝ) := by nlinarith
  have hH1_k : (H : ℝ) + 1 ≤ 201 * (k : ℝ) := by nlinarith
  have hlam_pos : 0 < MeasuredGap.lamR rstar := by unfold MeasuredGap.lamR; linarith
  have hlam_le : MeasuredGap.lamR rstar ≤ 1 := by unfold MeasuredGap.lamR; linarith
  have helam_pos : 0 < e * MeasuredGap.lamR rstar := mul_pos he_pos hlam_pos
  have hH1_ge1 : (1 : ℝ) ≤ (H : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith
  have hemom_le_half : e * MeasuredGap.lamR rstar / ((H : ℝ) + 1) ≤ 1 / 2 := by
    calc e * MeasuredGap.lamR rstar / ((H : ℝ) + 1)
        ≤ e * MeasuredGap.lamR rstar / 1 :=
          div_le_div_of_nonneg_left helam_pos.le zero_lt_one hH1_ge1
      _ = e * MeasuredGap.lamR rstar := div_one _
      _ ≤ 1 / 2 := by nlinarith
  have hmin_eq : min (1 / 2) (e * MeasuredGap.lamR rstar / ((H : ℝ) + 1)) =
      e * MeasuredGap.lamR rstar / ((H : ℝ) + 1) := min_eq_right hemom_le_half
  unfold b3CostRes
  dsimp only
  set arg := 2 * (k : ℝ) * ((k * (H + 4) : ℕ) : ℝ) /
    min (1 / 2) (e * MeasuredGap.lamR rstar / ((H : ℝ) + 1))
  have harg_le : arg ≤ ((2 * (k : ℝ)) ^ 21) * (1 / (e * MeasuredGap.lamR rstar)) := by
    dsimp only [arg]
    rw [hmin_eq]
    have hD_cast : ((k * (H + 4) : ℕ) : ℝ) = (k : ℝ) * ((H : ℝ) + 4) := by push_cast; ring
    rw [hD_cast]
    have heq : 2 * (k : ℝ) * ((k : ℝ) * ((H : ℝ) + 4)) /
        (e * MeasuredGap.lamR rstar / ((H : ℝ) + 1)) =
        (2 * (k : ℝ) ^ 2 * ((H : ℝ) + 4) * ((H : ℝ) + 1)) *
          (1 / (e * MeasuredGap.lamR rstar)) := by
      field_simp [helam_pos.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.mpr helam_pos).le
    have h1 : 2 * (k : ℝ) ^ 2 * ((H : ℝ) + 4) * ((H : ℝ) + 1) ≤ 82008 * (k : ℝ) ^ 4 := by
      have : ((H : ℝ) + 4) * ((H : ℝ) + 1) ≤ (204 * (k : ℝ)) * (201 * (k : ℝ)) :=
        mul_le_mul hH4_k hH1_k (by positivity) (by positivity)
      nlinarith [sq_nonneg (k : ℝ)]
    have h2 : 82008 * (k : ℝ) ^ 4 ≤ (2 * (k : ℝ)) ^ 21 := by
      have hk4_21 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 21 := pow_le_pow_right₀ hk1R (by omega)
      have h82 : (82008 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
      calc 82008 * (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ 21 * (k : ℝ) ^ 21 :=
            mul_le_mul h82 hk4_21 (by positivity) (by positivity)
        _ = (2 * (k : ℝ)) ^ 21 := (mul_pow _ _ _).symm
    exact h1.trans h2
  have harg_pos : 0 < arg := by
    dsimp only [arg]
    rw [hmin_eq]
    exact div_pos (by positivity) (div_pos helam_pos (by positivity))
  have hlog_arg : Real.log arg ≤ (21 + (cL : ℝ)) * L2 := by
    calc Real.log arg
        ≤ Real.log (((2 * (k : ℝ)) ^ 21) * (1 / (e * MeasuredGap.lamR rstar))) :=
          Real.log_le_log harg_pos harg_le
      _ = Real.log ((2 * (k : ℝ)) ^ 21) + Real.log (1 / (e * MeasuredGap.lamR rstar)) :=
          Real.log_mul (by positivity) (one_div_pos.mpr helam_pos).ne'
      _ ≤ 21 * L2 + (cL : ℝ) * L2 := by
          rw [Real.log_pow]
          have := heLam.trans (mul_le_mul_of_nonneg_left hlogk_le_L2 (Nat.cast_nonneg cL))
          push_cast; linarith
      _ = (21 + (cL : ℝ)) * L2 := by ring
  have hceil : (⌈Real.log arg⌉₊ : ℝ) ≤ (21 + (cL : ℝ)) * L2 + 1 := by
    calc (⌈Real.log arg⌉₊ : ℝ)
        ≤ (⌈(21 + (cL : ℝ)) * L2⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono hlog_arg
      _ ≤ (21 + (cL : ℝ)) * L2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * L2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
  have hfactor : (1 : ℝ) + (⌈Real.log arg⌉₊ : ℝ) ≤ (2 / Real.log 2 + 21 + (cL : ℝ)) * L2 := by
    linarith
  have hkD_rpow : (k : ℝ) * ((k * (H + 4) : ℕ) : ℝ) ≤ 204 * (k : ℝ) ^ ((45 : ℝ) / 16) := by
    have hD_cast : ((k * (H + 4) : ℕ) : ℝ) = (k : ℝ) * ((H : ℝ) + 4) := by push_cast; ring
    rw [hD_cast]
    calc (k : ℝ) * ((k : ℝ) * ((H : ℝ) + 4))
        = (k : ℝ) ^ 2 * ((H : ℝ) + 4) := by ring
      _ ≤ (k : ℝ) ^ 2 * (204 * (k : ℝ) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left hH4_rpow (by positivity)
      _ = 204 * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 20)) := by
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = 204 * (k : ℝ) ^ ((41 : ℝ) / 20) := by
          rw [← Real.rpow_add hkpos]; norm_num
      _ ≤ 204 * (k : ℝ) ^ ((45 : ℝ) / 16) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)) (by norm_num)
  have hL2_sq : L2 ≤ (1 / ℓ) * L2 ^ 2 := by
    have h1 : 1 ≤ L2 / ℓ := (le_div_iff₀ hℓ).mpr (by linarith [hL2_ge_ℓ])
    calc L2 = L2 * 1 := (mul_one L2).symm
      _ ≤ L2 * (L2 / ℓ) := mul_le_mul_of_nonneg_left h1 hL2_pos.le
      _ = (1 / ℓ) * L2 ^ 2 := by ring
  have hK_le :
      (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2 ≤
        1024 * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ)) :=
    (PhysicalDivision.rpow_mul_log_sq_le hk1R).trans
      (mul_le_mul_of_nonneg_left (PhysicalDivision.rpow_295_le k) (by norm_num))
  have hreal :
      ((generalMomentConstant * k * (k * (H + 4)) * (1 + ⌈Real.log arg⌉₊) : ℕ) : ℝ) ≤
        (b3RefundExtraCL cL : ℝ) * (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := by
    push_cast
    calc (generalMomentConstant : ℝ) * (k : ℝ) * ((k : ℝ) * ((H : ℝ) + 4)) *
            (1 + (⌈Real.log arg⌉₊ : ℝ))
        = (generalMomentConstant : ℝ) * ((k : ℝ) * ((k * (H + 4) : ℕ) : ℝ)) *
            (1 + (⌈Real.log arg⌉₊ : ℝ)) := by push_cast; ring
      _ ≤ (generalMomentConstant : ℝ) * (204 * (k : ℝ) ^ ((45 : ℝ) / 16)) *
            ((2 / Real.log 2 + 21 + (cL : ℝ)) * L2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hkD_rpow (Nat.cast_nonneg _)) hfactor
            (by positivity) (by positivity)
      _ ≤ (generalMomentConstant : ℝ) * (204 * (k : ℝ) ^ ((45 : ℝ) / 16)) *
            ((2 / Real.log 2 + 21 + (cL : ℝ)) * ((1 / ℓ) * L2 ^ 2)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL2_sq (by positivity)) (by positivity)
      _ = (204 * (generalMomentConstant : ℝ) *
            ((2 / Real.log 2 + 21 + (cL : ℝ)) / ℓ)) *
            ((k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2) := by ring
      _ ≤ (204 * (generalMomentConstant : ℝ) *
            ((2 / Real.log 2 + 21 + (cL : ℝ)) / ℓ)) *
            (1024 * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = (1024 * (204 * (generalMomentConstant : ℝ) *
            ((2 / Real.log 2 + 21 + (cL : ℝ)) / ℓ))) *
            ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ)) := by ring
      _ ≤ (b3RefundExtraCL cL : ℝ) * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      _ = (b3RefundExtraCL cL : ℝ) * (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := by ring
  exact_mod_cast hreal

/-- Polynomial Big-O query bound for `concreteB3Tree` allowing up to `100 * ⌈k^{1/20}⌉₊` active
refund titles in Round 1. -/
theorem concreteB3Tree_queries_poly_with_refunds {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {out : MeasuredGap.B3Out k} {u : ℕ}
    (hpost : MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
      (PriceGrid.b1Budget k) out u)
    (href_card : inp.refundTitles.card ≤ 100 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊)
    {cL cR : ℕ}
    (heLam : Real.log (1 / (inp.e * MeasuredGap.lamR inp.rstar)) ≤ (cL : ℝ) * Real.log (k : ℝ))
    (hρ : Real.log (2 / MeasuredGap.rhoR k inp.Γ) ≤ (cR : ℝ) * Real.log (k : ℝ)) :
    u ≤ b3PolyC3 cL cR * (k * MeasuredGap.eCl inp out) +
      b3RefundPolyCL cL cR * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ := by
  have hk2 : 2 ≤ k := hyp.k_ge
  have hk1 : 1 ≤ k := by omega
  have he_half : inp.e < 1 / 2 := by
    have h1 := hyp.adm.e_lt_alpha_div
    have h2 := MeasuredGap.alphaR_le_one hk1
    linarith
  set qRef := b3CostRes k inp.e inp.rstar inp.refundTitles.card
  set u' := u - qRef
  have hu_le : u ≤ qRef + u' := by omega
  have hqRef_le : qRef ≤ b3RefundExtraCL cL * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ :=
    b3CostRes_refund_le hk2 hyp.adm.e_pos he_half hyp.rstar_pos hyp.rstar_le href_card heLam
  -- Bound `u'` directly via `MeasuredGap.b3_queries_bigO` with `costRes := fun _ => b3CostRes ... 0`
  have hpost' : MeasuredGap.B3Post V inp (fun _ => b3CostRes k inp.e inp.rstar 0)
      (b3COpt k inp.Γ) (PriceGrid.b1Budget k) out u' :=
    { phys := hpost.phys
      S_eq := hpost.S_eq
      M_fix := hpost.M_fix
      M_open := hpost.M_open
      G_sub := hpost.G_sub
      not_mixed := hpost.not_mixed
      rows := hpost.rows
      null_rows := hpost.null_rows
      rounds_sq := hpost.rounds_sq
      rounds_log := hpost.rounds_log
      triples := hpost.triples
      queries := by
        have hq := hpost.queries
        dsimp only [u', qRef]
        omega }
  -- Reuse the exact `CR` / `b3_queries_bigO` step on `hpost'`
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log 4
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  set L2 := Real.log (2 * (k : ℝ))
  have hL2_ge_ℓ : ℓ ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2_ge_log2 : Real.log 2 ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2_pos : 0 < L2 := lt_of_lt_of_le hℓ hL2_ge_ℓ
  have hlogk_le_L2 : Real.log (k : ℝ) ≤ L2 := Real.log_le_log hkpos (by linarith)
  set CR0 := 4 * (generalMomentConstant : ℝ) * (2 / Real.log 2 + 3 + (cL : ℝ))
  set CR := CR0 * max 1 (1 / ℓ)
  have hCR_nn : 0 ≤ CR := by positivity
  have hRes0_raw : (b3CostRes k inp.e inp.rstar 0 : ℝ) ≤ CR0 * (k : ℝ) ^ 2 * L2 := by
    have helam_pos : 0 < inp.e * MeasuredGap.lamR inp.rstar :=
      mul_pos hyp.adm.e_pos hyp.lam_pos
    have hlam_le1 : MeasuredGap.lamR inp.rstar ≤ 1 := by
      unfold MeasuredGap.lamR; have := hyp.rstar_le; linarith
    have helam_le_half : inp.e * MeasuredGap.lamR inp.rstar / (0 + 1 : ℝ) ≤ 1 / 2 := by
      rw [zero_add, div_one]; nlinarith [hyp.lam_pos.le, hyp.adm.e_pos.le]
    have hmin_eq : min (1 / 2) (inp.e * MeasuredGap.lamR inp.rstar / ((0 : ℕ) + 1 : ℝ)) =
        inp.e * MeasuredGap.lamR inp.rstar := by
      push_cast; rw [min_eq_right helam_le_half, zero_add, div_one]
    unfold b3CostRes
    dsimp only
    set arg := 2 * (k : ℝ) * ((k * (0 + 4) : ℕ) : ℝ) /
      min (1 / 2) (inp.e * MeasuredGap.lamR inp.rstar / ((0 : ℕ) + 1 : ℝ))
    have harg_eq : arg = (8 * (k : ℝ) ^ 2) * (1 / (inp.e * MeasuredGap.lamR inp.rstar)) := by
      dsimp only [arg]; rw [hmin_eq]; push_cast; ring
    have h8k2 : 8 * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 3 := by
      have : (8 : ℝ) * (k : ℝ) ^ 2 ≤ 8 * (k : ℝ) ^ 3 := by nlinarith
      linarith [show (2 * (k : ℝ)) ^ 3 = 8 * (k : ℝ) ^ 3 by ring]
    have hlog_arg : Real.log arg ≤ (3 + (cL : ℝ)) * L2 := by
      rw [harg_eq, Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log (8 * (k : ℝ) ^ 2) ≤ 3 * L2 := by
        calc Real.log (8 * (k : ℝ) ^ 2)
            ≤ Real.log ((2 * (k : ℝ)) ^ 3) := Real.log_le_log (by positivity) h8k2
          _ = 3 * L2 := by rw [Real.log_pow]; ring
      have h2 := heLam.trans (mul_le_mul_of_nonneg_left hlogk_le_L2 (Nat.cast_nonneg cL))
      linarith
    have hceil : (⌈Real.log arg⌉₊ : ℝ) ≤ (3 + (cL : ℝ)) * L2 + 1 := by
      calc (⌈Real.log arg⌉₊ : ℝ)
          ≤ (⌈(3 + (cL : ℝ)) * L2⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono hlog_arg
        _ ≤ (3 + (cL : ℝ)) * L2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * L2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hfactor : (1 : ℝ) + (⌈Real.log arg⌉₊ : ℝ) ≤ (2 / Real.log 2 + 3 + (cL : ℝ)) * L2 := by
      linarith
    push_cast
    calc (generalMomentConstant : ℝ) * (k : ℝ) * ((k : ℝ) * 4) * (1 + (⌈Real.log arg⌉₊ : ℝ))
        = 4 * (generalMomentConstant : ℝ) * (k : ℝ) ^ 2 * (1 + (⌈Real.log arg⌉₊ : ℝ)) := by ring
      _ ≤ 4 * (generalMomentConstant : ℝ) * (k : ℝ) ^ 2 *
          ((2 / Real.log 2 + 3 + (cL : ℝ)) * L2) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = CR0 * (k : ℝ) ^ 2 * L2 := by dsimp only [CR0]; ring
  have hRes0 : (b3CostRes k inp.e inp.rstar 0 : ℝ) ≤ CR * (k : ℝ) ^ 2 * L2 := by
    calc (b3CostRes k inp.e inp.rstar 0 : ℝ)
        ≤ CR0 * (k : ℝ) ^ 2 * L2 := hRes0_raw
      _ = CR0 * 1 * ((k : ℝ) ^ 2 * L2) := by ring
      _ ≤ CR0 * max 1 (1 / ℓ) * ((k : ℝ) ^ 2 * L2) := by gcongr; exact le_max_left 1 (1 / ℓ)
      _ = CR * (k : ℝ) ^ 2 * L2 := by dsimp only [CR]; ring
  have hRes1 : (b3CostRes k inp.e inp.rstar 0 : ℝ) ≤ CR * (k : ℝ) ^ 2 * L2 ^ 2 := by
    have hL2_sq : L2 ≤ (1 / ℓ) * L2 ^ 2 := by
      have h1 : 1 ≤ L2 / ℓ := (le_div_iff₀ hℓ).mpr (by linarith [hL2_ge_ℓ])
      calc L2 = L2 * 1 := (mul_one L2).symm
        _ ≤ L2 * (L2 / ℓ) := mul_le_mul_of_nonneg_left h1 hL2_pos.le
        _ = (1 / ℓ) * L2 ^ 2 := by ring
    calc (b3CostRes k inp.e inp.rstar 0 : ℝ)
        ≤ CR0 * (k : ℝ) ^ 2 * L2 := hRes0_raw
      _ ≤ CR0 * (k : ℝ) ^ 2 * ((1 / ℓ) * L2 ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_sq (by positivity)
      _ = CR0 * (1 / ℓ) * ((k : ℝ) ^ 2 * L2 ^ 2) := by ring
      _ ≤ CR0 * max 1 (1 / ℓ) * ((k : ℝ) ^ 2 * L2 ^ 2) := by
          gcongr; exact le_max_right 1 (1 / ℓ)
      _ = CR * (k : ℝ) ^ 2 * L2 ^ 2 := by dsimp only [CR]; ring
  have hbigO := MeasuredGap.b3_queries_bigO hyp hpost'
    hCR_nn b1UnivConst_pos.le (Nat.cast_nonneg cL) (Nat.cast_nonneg cR)
    hRes1 hRes0 (fun b hb => b1UnivConst_spec k hk1 b hb) heLam hρ
  dsimp only at hbigO
  have hcOpt_le : (b3COpt k inp.Γ : ℝ) ≤ (b3COptBound cR : ℝ) := by
    exact_mod_cast b3COpt_le_bound hk2 hyp.adm.Γ_pos hρ
  set τ0 := 4 / Real.log 2 + 4 / ℓ
  have hτ0_nn : 0 ≤ τ0 := by positivity
  set C_real := CR + τ0 * CR + τ0 * b1UnivConst * ((cL : ℝ) + 1) +
    2 * (b3COptBound cR : ℝ) + (b3COptBound cR : ℝ) * τ0 / ℓ +
    b1UnivConst * (((cL : ℝ) + 1) / ℓ + τ0 * (cR : ℝ)) + 1 / ℓ ^ 2
  have hC_mono :
      CR + τ0 * CR + τ0 * b1UnivConst * ((cL : ℝ) + 1) +
        2 * (b3COpt k inp.Γ : ℝ) + (b3COpt k inp.Γ : ℝ) * τ0 / ℓ +
        b1UnivConst * (((cL : ℝ) + 1) / ℓ + τ0 * (cR : ℝ)) + 1 / ℓ ^ 2 ≤ C_real := by
    dsimp only [C_real]
    have hterm2 : (b3COpt k inp.Γ : ℝ) * τ0 / ℓ ≤ (b3COptBound cR : ℝ) * τ0 / ℓ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcOpt_le hτ0_nn) hℓ.le
    linarith
  have hC_ceil : C_real ≤ (b3PolyC3 cL cR : ℝ) := Nat.le_ceil C_real
  have hK_le :
      (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2 ≤
        1024 * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ)) :=
    (PhysicalDivision.rpow_mul_log_sq_le hk1R).trans
      (mul_le_mul_of_nonneg_left (PhysicalDivision.rpow_295_le k) (by norm_num))
  have hRHS_nn :
      0 ≤ (k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
        (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2 := by positivity
  have hu'_real :
      (u' : ℝ) ≤ (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ)) +
        (b3PolyCL cL cR : ℝ) * (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := by
    calc (u' : ℝ)
        ≤ C_real * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
            (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2) :=
          hbigO.trans (mul_le_mul_of_nonneg_right hC_mono hRHS_nn)
      _ ≤ (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
            (k : ℝ) ^ ((45 : ℝ) / 16) * L2 ^ 2) :=
          mul_le_mul_of_nonneg_right hC_ceil hRHS_nn
      _ ≤ (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ) +
            1024 * ((k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hK_le) (Nat.cast_nonneg _)
      _ = (b3PolyC3 cL cR : ℝ) * ((k : ℝ) * (MeasuredGap.eCl inp out : ℝ)) +
          (b3PolyCL cL cR : ℝ) * (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := by
          unfold b3PolyCL; push_cast; ring
  have hu'_nat : u' ≤ b3PolyC3 cL cR * (k * MeasuredGap.eCl inp out) +
      b3PolyCL cL cR * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ := by exact_mod_cast hu'_real
  calc u ≤ qRef + u' := hu_le
    _ ≤ b3RefundExtraCL cL * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ +
          (b3PolyC3 cL cR * (k * MeasuredGap.eCl inp out) +
            b3PolyCL cL cR * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) := add_le_add hqRef_le hu'_nat
    _ = b3PolyC3 cL cR * (k * MeasuredGap.eCl inp out) +
          b3RefundPolyCL cL cR * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ := by
        unfold b3RefundPolyCL; ring

/-- Recorded integral of a step function `g` on `recU : PriceGrid.RChart (Fin k)` (`V`-free). -/
def rchartStepInt {k : ℕ} (recU : PriceGrid.RChart (Fin k)) (g : ℝ → ℝ) (i : Fin k) : ℝ :=
  (recU.map fun r => g r.seg.a * r.rv i).sum

private lemma rchartStepInt_integrable {k : ℕ} {V : Fin k → CakeValuation} :
    ∀ {recU : PriceGrid.RChart (Fin k)},
      PriceGrid.RChart.OK V id recU →
      ∀ {g : ℝ → ℝ}, (∀ r ∈ recU, StepConstOn g r.seg) →
      ∀ i : Fin k, IntegrableOn g (PriceGrid.RChart.toSet recU) (V i).measure
  | [], _, _, _, _ => by simp [PriceGrid.RChart.toSet, IntegrableOn]
  | r :: rest, hok, g, hg, i => by
      have hok_rest : PriceGrid.RChart.OK V id rest :=
        ⟨fun s hs => hok.valid s (List.mem_cons_of_mem r hs),
         (List.pairwise_cons.mp hok.disj).2,
         fun s hs => hok.recd s (List.mem_cons_of_mem r hs)⟩
      have heq_r : Set.EqOn g (fun _ => g r.seg.a) r.seg.toSet :=
        fun x hx => hg r List.mem_cons_self x hx
      have hInt_r : IntegrableOn g r.seg.toSet (V i).measure :=
        (integrableOn_const (C := g r.seg.a) (measure_ne_top _ _)).congr_fun
          heq_r.symm r.seg.measurableSet_toSet
      rw [PriceGrid.RChart.toSet_cons]
      exact hInt_r.union (rchartStepInt_integrable hok_rest
        (fun s hs => hg s (List.mem_cons_of_mem r hs)) i)

lemma rchartStepInt_eq_setIntegral {k : ℕ} {V : Fin k → CakeValuation} :
    ∀ {recU : PriceGrid.RChart (Fin k)},
      PriceGrid.RChart.OK V id recU →
      ∀ {g : ℝ → ℝ}, (∀ r ∈ recU, StepConstOn g r.seg) →
      ∀ i : Fin k, rchartStepInt recU g i = ∫ x in recU.toSet, g x ∂(V i).measure
  | [], _, _, _, _ => by simp [rchartStepInt, PriceGrid.RChart.toSet]
  | r :: rest, hok, g, hg, i => by
      have hok_rest : PriceGrid.RChart.OK V id rest :=
        ⟨fun s hs => hok.valid s (List.mem_cons_of_mem r hs),
         (List.pairwise_cons.mp hok.disj).2,
         fun s hs => hok.recd s (List.mem_cons_of_mem r hs)⟩
      have ih := rchartStepInt_eq_setIntegral hok_rest
        (fun s hs => hg s (List.mem_cons_of_mem r hs)) i
      have hdisj : Disjoint r.seg.toSet (PriceGrid.RChart.toSet rest) := by
        simp only [PriceGrid.RChart.toSet, Set.disjoint_iUnion_right]
        intro s hs
        exact (List.pairwise_cons.mp hok.disj).1 s hs
      have hmeas_r : MeasurableSet r.seg.toSet := r.seg.measurableSet_toSet
      have hmeas_rest : MeasurableSet (PriceGrid.RChart.toSet rest) :=
        PriceGrid.RChart.measurableSet_toSet rest
      have heqOn_r : Set.EqOn g (fun _ => g r.seg.a) r.seg.toSet :=
        fun x hx => hg r List.mem_cons_self x hx
      have hInt_r : IntegrableOn g r.seg.toSet (V i).measure :=
        (integrableOn_const (C := g r.seg.a) (measure_ne_top _ _)).congr_fun heqOn_r.symm hmeas_r
      have hInt_rest : IntegrableOn g (PriceGrid.RChart.toSet rest) (V i).measure :=
        rchartStepInt_integrable hok_rest (fun s hs => hg s (List.mem_cons_of_mem r hs)) i
      rw [PriceGrid.RChart.toSet_cons, setIntegral_union hdisj hmeas_rest hInt_r hInt_rest,
        ← ih, setIntegral_congr_fun hmeas_r heqOn_r, setIntegral_const]
      have hrv : r.rv i = (V i).val r.seg.toSet := by
        rw [hok.recd r List.mem_cons_self i]
        simp [id]
      simp [rchartStepInt, CakeValuation.val, hrv, smul_eq_mul, mul_comm]

/-- Refund-enabled Section B.3 entrance context for `divLoop` at `stopThr`. -/
structure DivB3RefundCtx (k : ℕ) where
  U : Set ℝ
  pos : Finset (Fin k)
  A₀ : Fin k → Fin k → ℝ
  M₀ : Fin k ≃ Fin k
  G_pos : BipOpenGraph (Fin k) (Fin k)
  refundTitles : Finset (Fin k)
  refund : Fin k → ℝ → ℝ
  rstar : ℝ
  τnext : ℝ
  d_min : ℝ

/-- Validity of `DivB3RefundCtx`. -/
structure DivB3RefundCtx.Valid {k : ℕ} (V : Fin k → CakeValuation) (ctx : DivB3RefundCtx k) : Prop where
  k_ge : 2 ≤ k
  τ_pos : 0 < ctx.τnext
  d_pos : 0 < ctx.d_min
  rstar_pos : 0 < ctx.rstar
  rstar_le : ctx.rstar ≤ 1
  refund_nonneg : ∀ l y, 0 ≤ ctx.refund l y
  refund_zero : ∀ l, l ∉ ctx.refundTitles → ∀ y, ctx.refund l y = 0
  refund_card_le : ctx.refundTitles.card ≤ 100 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊
  residual_ge : ∀ y ∈ ctx.U, ctx.rstar ≤ 1 - ∑ l : Fin k, ctx.refund l y
  pos_ne : ctx.pos.Nonempty
  pos_iff : ∀ i, i ∈ ctx.pos ↔ 0 < (V i).val ctx.U
  G_pos_ok : ∀ e ∈ ctx.G_pos.edges, e.1 ∈ ctx.pos ∧ ctx.M₀.symm e.2 ∈ ctx.pos
  M_open : ∀ i ∈ ctx.pos, (i, ctx.M₀ i) ∈ ctx.G_pos.edges
  entry : ∀ i ∈ ctx.pos,
    ctx.G_pos.rowShortfall
      (fun i' l' => ctx.A₀ i' l' + ∫ x in ctx.U, ctx.refund l' x ∂(V i').measure) ctx.M₀ i ≤
      ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
        ((V i).val ctx.U - ∑ l' : Fin k, ∫ x in ctx.U, ctx.refund l' x ∂(V i).measure)

open Classical in
/-- Build `MeasuredGap.B3Input k` from `DivB3RefundCtx k` and `PhysicalDivision.B3In k Color`. -/
noncomputable def divB3RefundToMGInput {k : ℕ} {Color : Type}
    (ctx : DivB3RefundCtx k) (inp : PhysicalDivision.B3In k Color) : MeasuredGap.B3Input k :=
  let recU := rpieceListToRChart inp.chart
  let segs := recU.map PriceGrid.RSeg.seg
  let valU : Fin k → ℝ := fun i => PriceGrid.RChart.rval recU i
  let refFn : Fin k → ℝ → ℝ := fun l =>
    if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0
  let refInt : Fin k → Fin k → ℝ := fun i l => rchartStepInt recU (refFn l) i
  let resVal : Fin k → ℝ := fun i => valU i - ∑ l : Fin k, refInt i l
  let Γ := inp.hi - inp.lo
  { U := rchartToMGChart recU
    valU := valU
    A₀ := fun i l =>
      if ctx.M₀.symm l ∈ ctx.pos then ctx.A₀ i l
      else min (ctx.A₀ i l)
        (ctx.A₀ i (ctx.M₀ i) + refInt i (ctx.M₀ i) - refInt i l +
          ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * resVal i)
    M₀ := ctx.M₀
    G₀ := ctx.G_pos
    pos := ctx.pos
    side := fun j => decide (inp.hi ≤ inp.q j)
    refundTitles := ctx.refundTitles
    refund := refFn
    rstar := ctx.rstar
    Q := canonStepFn segs inp.Q
    Γ := Γ
    τnext := ctx.τnext
    e := defaultB3Tol k Γ ctx.τnext }

/-- Distinct endpoint set of a `PhysicalDivision.Piece` list. -/
noncomputable def pieceListEnds {Color : Type} (L : List (PhysicalDivision.Piece Color)) :
    Finset ℝ :=
  (L.map (fun p => p.lo)).toFinset ∪ (L.map (fun p => p.hi)).toFinset

@[simp]
lemma rchartEnds_rpieceListToRChart {k : ℕ} {Color : Type}
    (L : List (PhysicalDivision.RPiece k Color)) :
    rchartEnds (rpieceListToRChart L) = pieceListEnds (PhysicalDivision.geo L) := by
  ext x
  simp [rchartEnds, pieceListEnds, rpieceListToRChart, PhysicalDivision.geo]

/-- Pure syntactic leaf predicate on `RWTree`. -/
private def treeAllLeaves {n : ℕ} {α : Type} (P : α → Prop) : RWTree n α → Prop
  | .pure x => P x
  | .eval _ _ _ next => ∀ r, treeAllLeaves P (next r)
  | .cut _ _ _ next => ∀ b, treeAllLeaves P (next b)

private lemma treeAllLeaves_bind {n : ℕ} {α β : Type} {Q : β → Prop}
    (t : RWTree n α) (f : α → RWTree n β) (hf : ∀ x, treeAllLeaves Q (f x)) :
    treeAllLeaves Q (t.bind f) := by
  induction t with
  | pure x => exact hf x
  | eval _ _ _ _ ih => intro r; exact ih r
  | cut _ _ _ _ ih => intro b; exact ih b

private lemma treeAllLeaves_bind_of {n : ℕ} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {t : RWTree n α} (ht : treeAllLeaves P t) {f : α → RWTree n β}
    (hf : ∀ x, P x → treeAllLeaves Q (f x)) :
    treeAllLeaves Q (t.bind f) := by
  induction t with
  | pure x => exact hf x ht
  | eval _ _ _ _ ih => intro r; exact ih r (ht r)
  | cut _ _ _ _ ih => intro b; exact ih b (ht b)

private lemma spec_and_allLeaves {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → Prop} {P : α → Prop} {q : ℕ} {t : RWTree n α}
    (hs : RWTree.Spec V post q t) (hp : treeAllLeaves P t) :
    RWTree.Spec V (fun x => post x ∧ P x) q t := by
  induction hs with
  | pure h => exact .pure ⟨h, hp⟩
  | eval ha hab hb _ ih => exact .eval ha hab hb (ih (hp _))
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hp b)

private lemma mgChartEnds_append (C₁ C₂ : MeasuredGap.Chart) :
    mgChartEnds (C₁ ++ C₂) = mgChartEnds C₁ ∪ mgChartEnds C₂ := by
  ext x
  simp only [mgChartEnds, List.map_append, List.toFinset_append, Finset.mem_union]
  tauto

private lemma mgChartEnds_cons (s : MeasuredGap.Seg) (C : MeasuredGap.Chart) :
    mgChartEnds (s :: C) = {s.a, s.b} ∪ mgChartEnds C := by
  ext z
  simp only [mgChartEnds, List.map_cons, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma mgChartEnds_cutPre :
    ∀ (C : MeasuredGap.Chart) (r : ℕ) (y : ℝ),
      mgChartEnds (MeasuredGap.cutPre C r y) ⊆ insert y (mgChartEnds C)
  | [], _, _ => by simp [MeasuredGap.cutPre, mgChartEnds]
  | s :: C, 0, y => by
      intro x hx
      have h1 : mgChartEnds [s.leftOf y] = {s.a, y} := by
        ext z; simp [mgChartEnds, MeasuredGap.Seg.leftOf]
      change x ∈ mgChartEnds [s.leftOf y] at hx
      rw [h1] at hx
      rw [Finset.mem_insert, mgChartEnds_cons]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Finset.mem_union_left _ (by simp))
      · exact Or.inl rfl
  | s :: C, r + 1, y => by
      intro x hx
      change x ∈ mgChartEnds (s :: MeasuredGap.cutPre C r y) at hx
      rw [mgChartEnds_cons] at hx
      rw [Finset.mem_insert, mgChartEnds_cons]
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inr (Finset.mem_union_left _ h)
      · rcases Finset.mem_insert.mp (mgChartEnds_cutPre C r y h) with rfl | hc
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_union_right _ hc)

private lemma mgChartEnds_cutSuf :
    ∀ (C : MeasuredGap.Chart) (r : ℕ) (y : ℝ),
      mgChartEnds (MeasuredGap.cutSuf C r y) ⊆ insert y (mgChartEnds C)
  | [], _, _ => by simp [MeasuredGap.cutSuf, mgChartEnds]
  | s :: C, 0, y => by
      intro x hx
      change x ∈ mgChartEnds (s.rightOf y :: C) at hx
      rw [mgChartEnds_cons] at hx
      dsimp only [MeasuredGap.Seg.rightOf] at hx
      rw [Finset.mem_insert, mgChartEnds_cons]
      rcases Finset.mem_union.mp hx with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_union_left _ (by simp))
      · exact Or.inr (Finset.mem_union_right _ h)
  | _ :: C, r + 1, y => by
      intro x hx
      change x ∈ mgChartEnds (MeasuredGap.cutSuf C r y) at hx
      rw [Finset.mem_insert, mgChartEnds_cons]
      rcases Finset.mem_insert.mp (mgChartEnds_cutSuf C r y hx) with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_union_right _ hc)

private lemma mgChartEnds_flatMap {α : Type*} (xs : List α) (f : α → MeasuredGap.Chart)
    {S : Finset ℝ} (hf : ∀ a ∈ xs, mgChartEnds (f a) ⊆ S) :
    mgChartEnds (xs.flatMap f) ⊆ S := by
  induction xs with
  | nil => simp [mgChartEnds]
  | cons a xs ih =>
      rw [List.flatMap_cons, mgChartEnds_append]
      exact Finset.union_subset (hf a List.mem_cons_self)
        (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private lemma propDivAux_allLeaves_ends {n : ℕ} :
    ∀ (fuel : ℕ) (B : List (Fin n)) (C : MeasuredGap.Chart) (vals : Fin n → List ℝ),
      treeAllLeaves
        (fun shares =>
          ∃ cuts : Finset ℝ, cuts.card ≤ fuel ∧
            ∀ i : Fin n, mgChartEnds (shares i) ⊆ mgChartEnds C ∪ cuts)
        (MeasuredGap.propDivAux fuel B C vals)
  | 0, _, _, _ => ⟨∅, le_rfl, fun _ => by simp [mgChartEnds]⟩
  | _ + 1, [], _, _ => ⟨∅, Nat.zero_le _, fun _ => by simp [mgChartEnds]⟩
  | _ + 1, [i], C, _ =>
      ⟨∅, Nat.zero_le _, fun j => by
        dsimp only
        split_ifs <;> simp [mgChartEnds]⟩
  | fuel + 1, i₁ :: i₂ :: B, [], _ =>
      ⟨∅, Nat.zero_le _, fun _ => by simp [mgChartEnds]⟩
  | fuel + 1, i₁ :: i₂ :: B, s :: C', vals => by
      simp only [MeasuredGap.propDivAux]
      refine treeAllLeaves_bind _ _ fun ms => ?_
      cases earliest_eq : MeasuredGap.earliest ms with
      | none => exact ⟨∅, Nat.zero_le _, fun _ => by simp [mgChartEnds]⟩
      | some w =>
          dsimp only
          refine treeAllLeaves_bind _ _ fun vals' => ?_
          refine treeAllLeaves_bind_of
            (propDivAux_allLeaves_ends fuel ((i₁ :: i₂ :: B).erase w.1)
              (MeasuredGap.cutSuf (s :: C') w.2.1 w.2.2) vals') ?_
          rintro shares ⟨cuts', hcard', hsub'⟩
          refine ⟨insert w.2.2 cuts', (Finset.card_insert_le _ _).trans (by omega), fun j => ?_⟩
          by_cases hj : j = w.1
          · subst hj
            rw [Function.update_self]
            exact (mgChartEnds_cutPre (s :: C') w.2.1 w.2.2).trans fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | h
              · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_left _ h
          · rw [Function.update_of_ne hj]
            exact (hsub' j).trans fun x hx => by
              rcases Finset.mem_union.mp hx with h | h
              · rcases Finset.mem_insert.mp (mgChartEnds_cutSuf (s :: C') w.2.1 w.2.2 h) with rfl | hc
                · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_left _ hc
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)

/-- Allocate `Z` in Section B.3 while also returning the exact recorded `Z`-grant values. -/
noncomputable def concreteB3ZStepScores {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k) (recZ : PriceGrid.RChart (Fin k)) :
    RWTree k ((Fin k → MeasuredGap.Chart) × (Fin k → Fin k → ℝ)) :=
  let PZ := inp.pos.filter (fun i => 0 < st.valZ i)
  if PZ.Nonempty then
    (concreteB3Alloc (MeasuredGap.zReq inp st PZ) recZ).map fun out =>
      (fun l => out.grant (out.M' (st.M.symm l)),
       fun i l => out.val i (out.M' (st.M.symm l)))
  else
    .pure
      (fun l => if MeasuredGap.zDefault inp st = some l then st.Z else [],
       fun i l => if MeasuredGap.zDefault inp st = some l then st.valZ i else 0)

private lemma concreteB3ZStepScores_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {st : MeasuredGap.B3St k} (hA : MeasuredGap.InvA V inp st)
    {recZ : PriceGrid.RChart (Fin k)} (hokZ : PriceGrid.RChart.OK V id recZ)
    (hZ_eq : rchartToMGChart recZ = st.Z) (u : ℕ) :
    MeasuredGap.SpecQ V
      (fun (zg, zVal) u' =>
        MeasuredGap.ZFacts V inp st zg ∧
        (∀ i l : Fin k, zVal i l = (V i).val (MeasuredGap.chartSet (zg l))) ∧
        u' ≤ u + PriceGrid.b1Budget k (MeasuredGap.bZ inp st.rounds))
      u (concreteB3ZStepScores inp st recZ) := by
  have hC := hA.common
  unfold concreteB3ZStepScores
  dsimp only
  split_ifs with hPZ
  · have hnull_Z : ∀ i, i ∉ inp.pos.filter (fun i => 0 < st.valZ i) →
        (V i).val (MeasuredGap.chartSet (MeasuredGap.zReq inp st
          (inp.pos.filter (fun i => 0 < st.valZ i))).bank) = 0 := by
      intro i hi
      dsimp [MeasuredGap.zReq]
      by_cases hipos : i ∈ inp.pos
      · have hnot : ¬ 0 < st.valZ i := fun h => hi (Finset.mem_filter.mpr ⟨hipos, h⟩)
        rw [hC.valZ] at hnot
        exact le_antisymm (not_lt.mp hnot) ((V i).val_nonneg _)
      · have hU0 : (V i).val (MeasuredGap.chartSet inp.U) = 0 :=
          le_antisymm (not_lt.mp (fun h => hipos ((hyp.pos_iff i).mpr h))) ((V i).val_nonneg _)
        exact le_antisymm (((V i).val_mono (hC.phys.isPart.subset (.inr 0))).trans_eq hU0)
          ((V i).val_nonneg _)
    have hz_spec := concreteB3Alloc_spec (MeasuredGap.z_pre hyp hA hPZ) hnull_Z hokZ hZ_eq
    dsimp only [RWTree.map]
    refine (MeasuredGap.SpecQ.of_spec hz_spec u).bind fun out u' ⟨hb, hu'⟩ =>
      .pure ⟨⟨?_, ?_, ?_⟩, fun i l => hb.2.2.2.2.1 i _, hu'⟩
    · have hpart := hb.1
      simp only [MeasuredGap.zReq] at hpart
      let σ : Fin k ≃ Fin k := st.M.symm.trans out.M'
      refine ⟨fun l => hpart.1 _, fun l l' hne => hpart.2.1 _ _ (fun h => hne (σ.injective h)), ?_⟩
      rw [← hpart.2.2]
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨_, hx⟩ => ⟨_, hx⟩, fun ⟨l', hx⟩ =>
        ⟨σ.symm l', by show x ∈ MeasuredGap.chartSet (out.grant (σ (σ.symm l')));
                       rw [Equiv.apply_symm_apply]; exact hx⟩⟩
    · intro f hf
      have hj : st.M.symm f ∉ inp.pos.filter (fun i => 0 < st.valZ i) := fun h =>
        hf ((MeasuredGap.symm_mem_pos_iff hC f).mp (Finset.mem_filter.mp h).1)
      have hM' : out.M' (st.M.symm f) = f := by
        rw [hb.2.2.1 _ hj]; simp [MeasuredGap.zReq]
      show out.grant (out.M' (st.M.symm f)) = []
      rw [hM']
      exact hb.2.1 f (by simpa [MeasuredGap.zReq] using hj)
    · intro i hi l
      by_cases hiZ : i ∈ inp.pos.filter (fun i => 0 < st.valZ i)
      · have hacc := MeasuredGap.z_accuracy_units hyp hA hi
        have hsf := hb.2.2.2.2.2.1 i hiZ
        simp only [MeasuredGap.zReq] at hsf
        show (V i).val (MeasuredGap.chartSet (out.grant (out.M' (st.M.symm l)))) ≤
          (V i).val (MeasuredGap.chartSet (out.grant (out.M' (st.M.symm (st.M i))))) + _
        rw [Equiv.symm_apply_apply]
        by_cases hjZ : st.M.symm l ∈ inp.pos.filter (fun i => 0 < st.valZ i)
        · have hedge := hb.2.2.2.1 _ hjZ
          simp only [MeasuredGap.zReq, MeasuredGap.zGraph] at hedge
          obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hedge
          have hp2 := (Finset.mem_product.mp hp).2
          have hopen : (i, out.M' (st.M.symm l)) ∈ (MeasuredGap.zGraph st (inp.pos.filter
              (fun i => 0 < st.valZ i))).edges := by
            refine Finset.mem_image.mpr ⟨(i, p.2), Finset.mem_product.mpr ⟨hiZ, hp2⟩, ?_⟩
            show (i, st.M p.2) = (i, out.M' (st.M.symm l))
            rw [show st.M p.2 = out.M' (st.M.symm l) from congrArg Prod.snd hpe]
          have h1 := BipOpenGraph.sub_le_rowShortfall
            (fun i' l' => (0 : ℝ) + out.val i' l') out.M' hopen
          simp only [zero_add] at h1 hsf
          rw [hb.2.2.2.2.1, hb.2.2.2.2.1] at h1
          linarith
        · have hM' : out.M' (st.M.symm l) = l := by
            rw [hb.2.2.1 _ hjZ]; simp [MeasuredGap.zReq]
          rw [hM', hb.2.1 l (by simpa [MeasuredGap.zReq] using hjZ)]
          simp only [MeasuredGap.chartSet_nil, CakeValuation.val_empty]
          have := (V i).val_nonneg (MeasuredGap.chartSet (out.grant (out.M' i)))
          have := (V i).val_nonneg (MeasuredGap.chartSet st.R)
          have := hyp.adm.e_pos
          positivity
      · have hZ0 : (V i).val (MeasuredGap.chartSet st.Z) = 0 := by
          have h1 : ¬ 0 < st.valZ i := fun h => hiZ (Finset.mem_filter.mpr ⟨hi, h⟩)
          rw [hC.valZ] at h1
          exact le_antisymm (not_lt.mp h1) ((V i).val_nonneg _)
        have hsub : ∀ l', MeasuredGap.chartSet (out.grant l') ⊆ MeasuredGap.chartSet st.Z :=
          fun l' => by have := hb.1.isPart.subset l'; simpa [MeasuredGap.zReq] using this
        have h1 := (V i).val_mono (hsub (out.M' (st.M.symm l)))
        have h2 := (V i).val_nonneg
          (MeasuredGap.chartSet (out.grant (out.M' (st.M.symm (st.M i)))))
        have h3 := mul_nonneg hyp.adm.e_pos.le ((V i).val_nonneg (MeasuredGap.chartSet st.R))
        linarith
  · have hnull : ∀ i ∈ inp.pos, (V i).val (MeasuredGap.chartSet st.Z) = 0 := by
      intro i hi
      have h1 : ¬ 0 < st.valZ i := fun h => hPZ ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      rw [hC.valZ] at h1
      exact le_antisymm (not_lt.mp h1) ((V i).val_nonneg _)
    have hdef : MeasuredGap.zDefault inp st = some (st.M (inp.pos.min' hyp.pos_ne)) := by
      simp [MeasuredGap.zDefault, hyp.pos_ne]
    refine .pure ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, Nat.le_add_right _ _⟩
    · intro l; dsimp only; split_ifs
      · exact hC.phys.1 (.inr 0)
      · exact MeasuredGap.chartValid_nil
    · intro l l' hne
      dsimp only
      split_ifs with h1 h2
      · rw [h1] at h2; exact absurd (Option.some.inj h2) hne
      · simp
      · simp
      · simp
    · ext x; simp only [mem_iUnion]
      constructor
      · rintro ⟨l, hx⟩
        split_ifs at hx
        · exact hx
        · simp at hx
      · intro hx
        refine ⟨st.M (inp.pos.min' hyp.pos_ne), ?_⟩
        simp only [hdef, ite_true]; exact hx
    · intro f hf
      dsimp only
      rw [hdef]
      have hne : st.M (inp.pos.min' hyp.pos_ne) ≠ f := by
        intro h
        apply hf
        rw [← MeasuredGap.symm_mem_pos_iff hC f, ← h, Equiv.symm_apply_apply]
        exact Finset.min'_mem _ _
      simp [hne]
    · intro i hi l
      have hsub : ∀ l', MeasuredGap.chartSet
          (if MeasuredGap.zDefault inp st = some l' then st.Z else []) ⊆
          MeasuredGap.chartSet st.Z := fun l' => by split_ifs <;> simp
      have h1 := (V i).val_mono (hsub l)
      have h2 := (V i).val_nonneg
        (MeasuredGap.chartSet (if MeasuredGap.zDefault inp st = some (st.M i) then st.Z else []))
      have h3 := mul_nonneg hyp.adm.e_pos.le ((V i).val_nonneg (MeasuredGap.chartSet st.R))
      rw [hnull i hi] at h1
      linarith
    · intro i l
      dsimp only
      split_ifs
      · exact hC.valZ i
      · simp

/-- Finish Section B.3 while also returning the exact recorded final score table. -/
noncomputable def concreteB3FinishScores {k : ℕ} (inp : MeasuredGap.B3Input k)
    (st : MeasuredGap.B3St k) (recZ : PriceGrid.RChart (Fin k)) :
    RWTree k (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ)) :=
  (concreteB3ZStepScores inp st recZ).bind fun (zg, zVal) =>
    (MeasuredGap.propDivAux (MeasuredGap.srt inp.pos).length (MeasuredGap.srt inp.pos)
      st.R st.valRsegs).map fun shares =>
      (MeasuredGap.finalOut inp st zg shares, fun i l => st.A i l + zVal i l)

/-- Later rounds of Section B.3 returning `(out, finScores)`. -/
noncomputable def concreteB3LoopScores {k : ℕ} (inp : MeasuredGap.B3Input k) :
    ℕ → MeasuredGap.B3St k → PriceGrid.RChart (Fin k) → PriceGrid.RChart (Fin k) →
      RWTree k (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ))
  | 0, st, recZ, _ => concreteB3FinishScores inp st recZ
  | fuel + 1, st, recZ, recR =>
      if MeasuredGap.AnyMixed inp st then
        (concreteB3Res (MeasuredGap.laterReq inp st) recR).bind fun (res, recT', recR', recL') =>
          (concreteB3Round inp (MeasuredGap.withReserves st res st.valR)
            recZ recT' recR' recL').bind fun (st', recZ', recR'') =>
            concreteB3LoopScores inp fuel st' recZ' recR''
      else
        concreteB3FinishScores inp st recZ

/-- Full concrete Section B.3 tree returning `(out, finScores)`. -/
noncomputable def concreteB3TreeScores {k : ℕ} (inp : MeasuredGap.B3Input k)
    (recU : PriceGrid.RChart (Fin k)) :
    RWTree k (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ)) :=
  (concreteB3Res (MeasuredGap.prepReq inp) recU).bind fun (res, recT, recR, recL) =>
    (concreteB3Round inp
      (MeasuredGap.withReserves (MeasuredGap.initSt inp) res
        (fun i => MeasuredGap.lamR inp.rstar * inp.valU i))
      [] recT recR recL).bind fun (st1, recZ1, recR1) =>
      concreteB3LoopScores inp (4 * Nat.log 2 k + 4) st1 recZ1 recR1

private lemma concreteB3FinishScores_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {st : MeasuredGap.B3St k} (hA : MeasuredGap.InvA V inp st)
    (hnm : ¬ MeasuredGap.AnyMixed inp st)
    {recZ : PriceGrid.RChart (Fin k)} (hokZ : PriceGrid.RChart.OK V id recZ)
    (hZ_eq : rchartToMGChart recZ = st.Z)
    {origEnds : Finset ℝ}
    (hnb_R : ∃ nb : Finset ℝ, mgChartEnds st.R ⊆ origEnds ∪ nb ∧
      k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
        (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0)
    (u : ℕ)
    (hu : u ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
      (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0 +
      st.rounds * PriceGrid.b1Budget k (MeasuredGap.bL inp) +
      b3COpt k inp.Γ * k * (st.trip + st.rounds)) :
    MeasuredGap.SpecQ V
      (fun (out, finScores) u' =>
        MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
          (PriceGrid.b1Budget k) out u' ∧
        (∀ i l : Fin k, finScores i l = MeasuredGap.finalScore V inp out i l) ∧
        ∃ nb : Finset ℝ,
          mgChartEnds out.Cplus ⊆ origEnds ∪ nb ∧
          mgChartEnds out.Cminus ⊆ origEnds ∪ nb ∧
          k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
            (out.rounds - 1) * b3CostRes k inp.e inp.rstar 0 + k * k)
      u (concreteB3FinishScores inp st recZ) := by
  unfold concreteB3FinishScores
  refine (concreteB3ZStepScores_specQ hyp hA hokZ hZ_eq u).bind fun ⟨zg, zVal⟩ u1 ⟨hz, hzVal, hu1⟩ => ?_
  have hR : MeasuredGap.ChartValid st.R := hA.common.phys.1 (.inr 2)
  have hne : MeasuredGap.srt inp.pos ≠ [] := by
    intro h
    have h1' := MeasuredGap.length_srt inp.pos
    rw [h, List.length_nil] at h1'
    have h2' := Finset.card_pos.mpr hyp.pos_ne
    omega
  have hspec0 := MeasuredGap.propDivAux_spec V (MeasuredGap.srt inp.pos).length
    (MeasuredGap.srt inp.pos) st.R st.valRsegs
    (fun i => (V i).val (MeasuredGap.chartSet st.R) / (MeasuredGap.srt inp.pos).length)
    le_rfl (MeasuredGap.srt_nodup _) hne hR
    (fun i _ => hA.valRsegs i)
    (fun i _ => by
      have hpos : (0 : ℝ) < (MeasuredGap.srt inp.pos).length := by
        have := List.length_pos_of_ne_nil hne; exact_mod_cast this
      rw [mul_div_cancel₀ _ hpos.ne'])
  have hspec := spec_and_allLeaves hspec0
    (propDivAux_allLeaves_ends (MeasuredGap.srt inp.pos).length (MeasuredGap.srt inp.pos)
      st.R st.valRsegs)
  dsimp only [RWTree.map]
  refine (MeasuredGap.SpecQ.of_spec hspec u1).bind fun shares u2 ⟨⟨hsh, hcuts⟩, hu2⟩ => .pure ?_
  have hlen : (MeasuredGap.srt inp.pos).length ≤ k := by
    rw [MeasuredGap.length_srt]; exact (Finset.card_le_univ _).trans (by simp)
  have hlen_sq : (MeasuredGap.srt inp.pos).length * (MeasuredGap.srt inp.pos).length ≤ k * k :=
    Nat.mul_le_mul hlen hlen
  obtain ⟨nb0, hsub0, hcost0⟩ := hnb_R
  obtain ⟨cuts, hcuts_le, hshares_sub⟩ := hcuts
  have hHZ : ∀ l : Fin k, Disjoint (MeasuredGap.chartSet (st.H l)) (MeasuredGap.chartSet (zg l)) :=
    fun l => (hA.common.phys.2.1 (.inl l) (.inr 0) (by simp)).mono_right (hz.1.isPart.subset l)
  refine ⟨MeasuredGap.finish_post hyp hA hnm hz hsh (by omega), ?_, ?_⟩
  · intro i l
    simp only [MeasuredGap.finalScore, MeasuredGap.finalOut, MeasuredGap.chartSet_append]
    rw [(V i).val_union_disjoint (hHZ l) (MeasuredGap.measurableSet_chartSet _),
      hA.common.A_eq i l, hzVal i l]
    ring
  · refine ⟨nb0 ∪ cuts, ?_, ?_, ?_⟩
    · refine mgChartEnds_flatMap _ _ fun i _ => (hshares_sub i).trans fun x hx => ?_
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp (hsub0 h) with ho | hn
        · exact Finset.mem_union_left _ ho
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hn)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
    · refine mgChartEnds_flatMap _ _ fun i _ => (hshares_sub i).trans fun x hx => ?_
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp (hsub0 h) with ho | hn
        · exact Finset.mem_union_left _ ho
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hn)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
    · have hcard_u : (nb0 ∪ cuts).card ≤ nb0.card + cuts.card := Finset.card_union_le _ _
      have hkc : k * cuts.card ≤ k * k := Nat.mul_le_mul_left k (hcuts_le.trans hlen)
      have hmul_u : k * (nb0 ∪ cuts).card ≤ k * nb0.card + k * cuts.card := by
        calc k * (nb0 ∪ cuts).card ≤ k * (nb0.card + cuts.card) := Nat.mul_le_mul_left k hcard_u
          _ = k * nb0.card + k * cuts.card := Nat.mul_add _ _ _
      dsimp only [MeasuredGap.finalOut]
      omega

private lemma concreteB3LoopScores_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    (origEnds : Finset ℝ) :
    ∀ (fuel : ℕ) (st : MeasuredGap.B3St k) (recZ recR : PriceGrid.RChart (Fin k)) (u : ℕ),
      MeasuredGap.InvA V inp st →
      PriceGrid.RChart.OK V id recZ → rchartToMGChart recZ = st.Z →
      PriceGrid.RChart.OK V id recR → rchartToMGChart recR = st.R →
      (∀ r ∈ recR, StepConstOn inp.Q r.seg) →
      (∃ nb : Finset ℝ, rchartEnds recR ⊆ origEnds ∪ nb ∧
        k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
          (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0) →
      st.rounds + fuel = 4 * Nat.log 2 k + 5 →
      u ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
        (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0 +
        st.rounds * PriceGrid.b1Budget k (MeasuredGap.bL inp) +
        b3COpt k inp.Γ * k * (st.trip + st.rounds) →
      MeasuredGap.SpecQ V
        (fun (out, finScores) u' =>
          MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
            (PriceGrid.b1Budget k) out u' ∧
          (∀ i l : Fin k, finScores i l = MeasuredGap.finalScore V inp out i l) ∧
          ∃ nb : Finset ℝ,
            mgChartEnds out.Cplus ⊆ origEnds ∪ nb ∧
            mgChartEnds out.Cminus ⊆ origEnds ∪ nb ∧
            k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
              (out.rounds - 1) * b3CostRes k inp.e inp.rstar 0 + k * k)
        u (concreteB3LoopScores inp fuel st recZ recR)
  | 0, st, _recZ, _recR, _u, hA, _, _, _, _, _, _, hr, _ => by
      have := hA.common.rounds_log
      omega
  | fuel + 1, st, recZ, recR, u, hA, hokZ, hZ_eq, hokR, hR_eq, hQ_R, hnb_R, hr, hu => by
      unfold concreteB3LoopScores
      split_ifs with hmix
      · have hlam1 : MeasuredGap.lamR inp.rstar ≤ (MeasuredGap.laterReq inp st).scale := by
          dsimp [MeasuredGap.laterReq]
          exact hyp.lam_le.trans (by norm_num)
        have hres_spec := concreteB3Res_spec hyp.k_pos (MeasuredGap.later_pre hyp hA.common)
          hokR hR_eq hQ_R (fun _ hl => by simp [MeasuredGap.laterReq] at hl) hyp.rstar_pos hlam1
        refine (MeasuredGap.SpecQ.of_spec hres_spec u).bind
          fun ⟨res, recT', recR', recL'⟩ u1 ⟨⟨hres, hokT', hT'_eq, hokR', hR'_eq, hokL', hL'_eq,
            hQ_T', hQ_R', _, hnb_step⟩, hu1⟩ => ?_
        have hB := MeasuredGap.later_invB hyp hA hmix hres
        refine (concreteB3Round_specQ hyp hB hokZ hZ_eq hokT' hT'_eq hokR' hR'_eq
          hokL' hL'_eq hQ_T' u1).bind
          fun ⟨st', recZ', recR''⟩ u2 ⟨hA', hr', ht', hokZ', hZ'_eq, hrecR_eq, hR''_eq, hu2⟩ => ?_
        have hr'' : st'.rounds = st.rounds + 1 := hr'
        have ht'' : st'.trip = st.trip +
            (MeasuredGap.optReqOf inp (MeasuredGap.withReserves st res st.valR)).M := ht'
        have hpos := hA.rounds_pos
        have e1 : (st.rounds + 1 - 1) * b3CostRes k inp.e inp.rstar 0 =
            (st.rounds - 1) * b3CostRes k inp.e inp.rstar 0 +
              b3CostRes k inp.e inp.rstar 0 := by
          rw [Nat.add_sub_cancel, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        have hnb_next : ∃ nb : Finset ℝ, rchartEnds recR'' ⊆ origEnds ∪ nb ∧
            k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
              (st'.rounds - 1) * b3CostRes k inp.e inp.rstar 0 := by
          obtain ⟨nb0, hsub0, hcost0⟩ := hnb_R
          obtain ⟨nb1, hsub1, hcost1⟩ := hnb_step
          have hcost1' : k * nb1.card ≤ b3CostRes k inp.e inp.rstar 0 := by
            simpa [MeasuredGap.laterReq] using hcost1
          refine ⟨nb0 ∪ nb1, ?_, ?_⟩
          · rw [hrecR_eq]
            exact hsub1.trans fun x hx => by
              rcases Finset.mem_union.mp hx with h | h
              · rcases Finset.mem_union.mp (hsub0 h) with ho | hn
                · exact Finset.mem_union_left _ ho
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ hn)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
          · have hcu : (nb0 ∪ nb1).card ≤ nb0.card + nb1.card := Finset.card_union_le _ _
            have hmu : k * (nb0 ∪ nb1).card ≤ k * nb0.card + k * nb1.card := by
              calc k * (nb0 ∪ nb1).card ≤ k * (nb0.card + nb1.card) := Nat.mul_le_mul_left k hcu
                _ = k * nb0.card + k * nb1.card := Nat.mul_add _ _ _
            rw [hr'', e1]
            omega
        refine concreteB3LoopScores_specQ hyp origEnds fuel st' recZ' recR'' u2 hA' hokZ' hZ'_eq
          (hrecR_eq ▸ hokR') hR''_eq (hrecR_eq ▸ hQ_R') hnb_next (by omega) ?_
        have hu1' : u1 ≤ u + b3CostRes k inp.e inp.rstar 0 := by
          simpa [MeasuredGap.laterReq] using hu1
        rw [hr'', ht'', e1]
        have e2 : (st.rounds + 1) * PriceGrid.b1Budget k (MeasuredGap.bL inp) =
            st.rounds * PriceGrid.b1Budget k (MeasuredGap.bL inp) +
              PriceGrid.b1Budget k (MeasuredGap.bL inp) := by ring
        have e3 : b3COpt k inp.Γ * k *
            (st.trip + (MeasuredGap.optReqOf inp (MeasuredGap.withReserves st res st.valR)).M +
              (st.rounds + 1)) =
            b3COpt k inp.Γ * k * (st.trip + st.rounds) +
              b3COpt k inp.Γ * k *
                ((MeasuredGap.optReqOf inp (MeasuredGap.withReserves st res st.valR)).M + 1) := by
          ring
        omega
      · refine concreteB3FinishScores_specQ hyp hA hmix hokZ hZ_eq ?_ u hu
        obtain ⟨nb0, hsub0, hcost0⟩ := hnb_R
        refine ⟨nb0, ?_, hcost0⟩
        rw [← hR_eq, mgChartEnds_rchartToMGChart]
        exact hsub0

private theorem concreteB3TreeScores_specQ {k : ℕ} {V : Fin k → CakeValuation}
    {inp : MeasuredGap.B3Input k} (hyp : MeasuredGap.B3Hyp V inp)
    {recU : PriceGrid.RChart (Fin k)} (hokU : PriceGrid.RChart.OK V id recU)
    (hU_eq : rchartToMGChart recU = inp.U)
    (hQ_U : ∀ r ∈ recU, StepConstOn inp.Q r.seg)
    (href_U : ∀ l ∈ inp.refundTitles, ∀ r ∈ recU, StepConstOn (inp.refund l) r.seg) :
    MeasuredGap.SpecQ V
      (fun (out, finScores) u =>
        MeasuredGap.B3Post V inp (b3CostRes k inp.e inp.rstar) (b3COpt k inp.Γ)
          (PriceGrid.b1Budget k) out u ∧
        (∀ i l : Fin k, finScores i l = MeasuredGap.finalScore V inp out i l) ∧
        ∃ nb : Finset ℝ,
          mgChartEnds out.Cplus ⊆ rchartEnds recU ∪ nb ∧
          mgChartEnds out.Cminus ⊆ rchartEnds recU ∪ nb ∧
          k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
            (out.rounds - 1) * b3CostRes k inp.e inp.rstar 0 + k * k)
      0 (concreteB3TreeScores inp recU) := by
  unfold concreteB3TreeScores
  have hres_spec := concreteB3Res_spec hyp.k_pos (MeasuredGap.prep_pre hyp)
    hokU hU_eq hQ_U href_U hyp.rstar_pos (by dsimp [MeasuredGap.prepReq]; exact le_rfl)
  refine (MeasuredGap.SpecQ.of_spec hres_spec 0).bind
    fun ⟨res, recT, recR, recL⟩ u1 ⟨⟨hres, hokT, hT_eq, hokR, hR_eq, hokL, hL_eq,
      hQ_T, hQ_R, _, hnb_init⟩, hu1⟩ => ?_
  have hB := MeasuredGap.prep_invB hyp hres
  refine (concreteB3Round_specQ hyp hB PriceGrid.RChart.ok_nil rfl
    hokT hT_eq hokR hR_eq hokL hL_eq hQ_T u1).bind
    fun ⟨st1, recZ1, recR1⟩ u2 ⟨hA1, hr1, ht1, hokZ1, hZ1_eq, hrecR_eq, hR1_eq, hu2⟩ => ?_
  have hr1' : st1.rounds = 1 := by rw [hr1]; rfl
  have ht1' : st1.trip = (MeasuredGap.optReqOf inp
      (MeasuredGap.withReserves (MeasuredGap.initSt inp) res
        (fun i => MeasuredGap.lamR inp.rstar * inp.valU i))).M := by
    rw [ht1]; simp [MeasuredGap.withReserves, MeasuredGap.initSt]
  have hnb1 : ∃ nb : Finset ℝ, rchartEnds recR1 ⊆ rchartEnds recU ∪ nb ∧
      k * nb.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card +
        (st1.rounds - 1) * b3CostRes k inp.e inp.rstar 0 := by
    obtain ⟨nb0, hsub0, hcost0⟩ := hnb_init
    refine ⟨nb0, hrecR_eq ▸ hsub0, ?_⟩
    have hc : k * nb0.card ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card := by
      simpa [MeasuredGap.prepReq] using hcost0
    rw [hr1']; omega
  refine concreteB3LoopScores_specQ hyp (rchartEnds recU) (4 * Nat.log 2 k + 4) st1 recZ1 recR1 u2
    hA1 hokZ1 hZ1_eq (hrecR_eq ▸ hokR) hR1_eq (hrecR_eq ▸ hQ_R) hnb1 (by omega) ?_
  have hu1' : u1 ≤ b3CostRes k inp.e inp.rstar inp.refundTitles.card := by
    simpa [MeasuredGap.prepReq] using hu1
  rw [hr1', ht1']
  simp only [Nat.sub_self, zero_mul, add_zero, one_mul]
  omega

/-- Concrete refund-enabled Section B.3 callback for `PhysicalDivision.divLoop`,
returning both `MeasuredGap.B3Out k` and the exact recorded final score table. -/
noncomputable def concreteDivB3Refund {k : ℕ} {Color : Type}
    (ctx : DivB3RefundCtx k) (inp : PhysicalDivision.B3In k Color) :
    RWTree k (Option (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ))) :=
  (concreteB3TreeScores (divB3RefundToMGInput ctx inp) (rpieceListToRChart inp.chart)).map some

/-- Number `e_+` of positive comparisons closed by `concreteDivB3Refund`. -/
def divB3RefundEPlus {k : ℕ} (ctx : DivB3RefundCtx k) :
    Option (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ)) → ℕ
  | some (out, _) => ctx.G_pos.edges.card - out.G.edges.card
  | none => 0

lemma divB3RefundEPlus_le_sq {k : ℕ} (ctx : DivB3RefundCtx k)
    (optOut : Option (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ))) :
    divB3RefundEPlus ctx optOut ≤ k ^ 2 := by
  cases optOut with
  | none => exact Nat.zero_le _
  | some p =>
      dsimp only [divB3RefundEPlus]
      have hcard : ctx.G_pos.edges.card ≤ k ^ 2 := by
        calc ctx.G_pos.edges.card
            ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = k ^ 2 := by simp [sq]
      omega

/-- Postcondition produced by `concreteDivB3Refund` at `stopThr`. -/
def ConcreteDivB3RefundPost {k : ℕ} (d_Γ d_τ d_r : ℕ) {Color : Type}
    (V : Fin k → CakeValuation) (ctx : DivB3RefundCtx k)
    (inp : PhysicalDivision.B3In k Color)
    (optOut : Option (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ))) : Prop :=
  let b3Inp := divB3RefundToMGInput ctx inp
  ∃ out finScores u,
    optOut = some (out, finScores) ∧
    MeasuredGap.B3Hyp V b3Inp ∧
    MeasuredGap.B3Post V b3Inp (b3CostRes k b3Inp.e b3Inp.rstar) (b3COpt k b3Inp.Γ)
      (PriceGrid.b1Budget k) out u ∧
    (∀ i l : Fin k, finScores i l = MeasuredGap.finalScore V b3Inp out i l) ∧
    ∃ nb : Finset ℝ,
      mgChartEnds out.Cplus ⊆ pieceListEnds (PhysicalDivision.geo inp.chart) ∪ nb ∧
      mgChartEnds out.Cminus ⊆ pieceListEnds (PhysicalDivision.geo inp.chart) ∪ nb ∧
      k * nb.card ≤
        b3PolyC3 (divB3RefundCL d_Γ d_τ d_r) (divB3CR d_Γ) * (k * MeasuredGap.eCl b3Inp out) +
          b3RefundPolyCL (divB3RefundCL d_Γ d_τ d_r) (divB3CR d_Γ) * k ^ 2 *
            ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊

/-- **Unconditional `StepB3Spec` for `concreteDivB3Refund`**:
whenever every active refund rate `ctx.refund l` (`l ∈ ctx.refundTitles`) is carried by some
base color `b : Base` (`f₀ b = ctx.refund l`), `concreteDivB3Refund` satisfies `StepB3Spec` with
`c₃ = b3PolyC3` and `L₃ = b3RefundPolyCL * k² * ⌈k^{0.95}⌉₊`. -/
theorem concreteDivB3Refund_step_spec {k : ℕ} {Base Color : Type}
    {V : Fin k → CakeValuation} {ctx : DivB3RefundCtx k} (hctx : ctx.Valid V)
    (f₀ : Base → ℝ → ℝ)
    (href_in_f₀ : ∀ l ∈ ctx.refundTitles, ∃ b : Base, f₀ b = ctx.refund l)
    {d_Γ d_τ d_r : ℕ}
    (hd_pow : 1 / ctx.d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / ctx.τnext ≤ (k : ℝ) ^ d_τ)
    (hr_pow : 1 / ctx.rstar ≤ (k : ℝ) ^ d_r) :
    StepB3Spec V ctx.U ctx.pos ctx.d_min f₀
      (concreteDivB3Refund (Color := Color) ctx)
      (ConcreteDivB3RefundPost (Color := Color) d_Γ d_τ d_r V ctx)
      (divB3RefundEPlus ctx)
      (b3PolyC3 (divB3RefundCL d_Γ d_τ d_r) (divB3CR d_Γ))
      (b3RefundPolyCL (divB3RefundCL d_Γ d_τ d_r) (divB3CR d_Γ) * k ^ 2 *
        ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) := by
  intro inp hOK _ hU_set hf0_step hQ_step hQ_01 hq_int ⟨hlohi, hΓ1, hd_le⟩ hsplit
  let recU := rpieceListToRChart inp.chart
  let segs := recU.map PriceGrid.RSeg.seg
  let b3Inp := divB3RefundToMGInput ctx inp
  obtain ⟨hokU, hrecU_set⟩ := rpieceListToRChart_ok_and_set hOK
  have hU_chartSet : MeasuredGap.chartSet b3Inp.U = ctx.U := by
    change MeasuredGap.chartSet (rchartToMGChart recU) = ctx.U
    rw [rchartToMGChart_chartSet, hrecU_set, hU_set]
  have hmeas_U : MeasurableSet ctx.U := by
    rw [← hU_set]; exact PhysicalDivision.measurableSet_chartSet _
  have hsegs_val : ∀ s ∈ segs, s.Valid := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hokU.valid r hr
  have hsegs_disj : segs.Pairwise (fun s t => Disjoint s.toSet t.toSet) := by
    rw [List.pairwise_map]; exact hokU.disj
  have hsegs_union : (⋃ s ∈ segs, s.toSet) = ctx.U := by
    rw [← hU_set, ← hrecU_set]
    ext x; simp [segs, recU, PriceGrid.RChart.toSet]
  have hQ_step_segs : ∀ s ∈ segs, StepConstOn inp.Q s := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    intro x hx
    exact hQ_step p.1 (List.mem_map_of_mem hp) x hx
  obtain ⟨hQ_in, hQ_out⟩ := canonStepFn_eq_on hsegs_disj hQ_step_segs
  have hQ_eqOn : Set.EqOn b3Inp.Q inp.Q ctx.U := by
    intro x hx
    rw [← hsegs_union] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    exact hQ_in s hs x hxs
  have href_step_segs : ∀ l ∈ ctx.refundTitles, ∀ s ∈ segs, StepConstOn (ctx.refund l) s := by
    intro l hl s hs
    obtain ⟨b, hb⟩ := href_in_f₀ l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    intro x hx
    rw [← hb]
    exact hf0_step b p.1 (List.mem_map_of_mem hp) x hx
  have href_eqOn : ∀ l : Fin k, Set.EqOn (b3Inp.refund l) (ctx.refund l) ctx.U := by
    intro l x hx
    by_cases hl : l ∈ ctx.refundTitles
    · have hdef : b3Inp.refund l = canonStepFn segs (ctx.refund l) := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_left hl
      rw [hdef]
      rw [← hsegs_union] at hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact (canonStepFn_eq_on hsegs_disj (href_step_segs l hl)).1 s hs x hxs
    · have hdef : b3Inp.refund l = fun _ => 0 := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_right hl
      rw [hdef, hctx.refund_zero l hl x]
  have href_recU_all : ∀ l : Fin k, ∀ r ∈ recU, StepConstOn (b3Inp.refund l) r.seg := by
    intro l r hr
    by_cases hl : l ∈ ctx.refundTitles
    · have hdef : b3Inp.refund l = canonStepFn segs (ctx.refund l) := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_left hl
      rw [hdef]
      exact canonStepFn_stepConstOn hsegs_val hsegs_disj (href_step_segs l hl) r.seg
        (List.mem_map_of_mem hr)
    · have hdef : b3Inp.refund l = fun _ => 0 := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_right hl
      rw [hdef]
      intro _ _; rfl
  have href_int_eq : ∀ (i l : Fin k),
      rchartStepInt recU (b3Inp.refund l) i = ∫ x in ctx.U, ctx.refund l x ∂(V i).measure := by
    intro i l
    rw [rchartStepInt_eq_setIntegral hokU (href_recU_all l) i, hrecU_set, hU_set,
      setIntegral_congr_fun hmeas_U (href_eqOn l)]
  have hvalU_eq : ∀ i : Fin k, PriceGrid.RChart.rval recU i = (V i).val ctx.U := by
    intro i; rw [← hokU.val_eq i, hrecU_set, hU_set]; rfl
  have hΓ0 : 0 < b3Inp.Γ := sub_pos.mpr hlohi
  have hk1 : 1 ≤ k := le_trans (by decide) hctx.k_ge
  have hyp : MeasuredGap.B3Hyp V b3Inp :=
    { k_ge := hctx.k_ge
      adm := defaultB3Tol_admissible hk1 hΓ0 hΓ1 hctx.τ_pos
      U_valid := rchartToMGChart_valid hokU
      valU := fun i => by
        change PriceGrid.RChart.rval recU i = (V i).val (MeasuredGap.chartSet (rchartToMGChart recU))
        rw [rchartToMGChart_chartSet]; exact (hokU.val_eq i).symm
      Q_stat := by
        have hQ_def : b3Inp.Q = canonStepFn segs inp.Q := rfl
        rw [hQ_def]
        refine ⟨measurable_canonStepFn segs inp.Q, fun x => ?_, fun x => ?_⟩
        · by_cases hx : x ∈ ⋃ s ∈ segs, s.toSet
          · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
            rw [hQ_in s hs x hxs]; exact (hQ_01 x).1
          · rw [hQ_out x hx]
        · by_cases hx : x ∈ ⋃ s ∈ segs, s.toSet
          · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
            rw [hQ_in s hs x hxs]; exact (hQ_01 x).2
          · rw [hQ_out x hx]; exact zero_le_one
      Q_step := isStepFn_canonStepFn segs inp.Q
      rstar_pos := hctx.rstar_pos
      rstar_le := hctx.rstar_le
      refund_ok := fun l => by
        by_cases hl : l ∈ ctx.refundTitles
        · have hdef : b3Inp.refund l = canonStepFn segs (ctx.refund l) := by
            change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
            exact ite_eq_left hl
          rw [hdef]
          refine ⟨measurable_canonStepFn segs (ctx.refund l),
            isStepFn_canonStepFn segs (ctx.refund l), fun x => ?_⟩
          by_cases hx : x ∈ ⋃ s ∈ segs, s.toSet
          · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
            rw [(canonStepFn_eq_on hsegs_disj (href_step_segs l hl)).1 s hs x hxs]
            exact hctx.refund_nonneg l x
          · rw [(canonStepFn_eq_on hsegs_disj (href_step_segs l hl)).2 x hx]
        · have hdef : b3Inp.refund l = fun _ => 0 := by
            change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
            exact ite_eq_right hl
          rw [hdef]
          exact ⟨measurable_const, MeasuredGap.isStepFn_zero, fun _ => le_rfl⟩
      refund_zero := fun l hl x => by
        have hdef : b3Inp.refund l = fun _ => 0 := by
          change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
          exact ite_eq_right hl
        rw [hdef]
      residual := fun x hx => by
        rw [hU_chartSet] at hx
        have hsum_eq : ∑ l : Fin k, b3Inp.refund l x = ∑ l : Fin k, ctx.refund l x :=
          Finset.sum_congr rfl fun l _ => href_eqOn l hx
        change ctx.rstar ≤ 1 - ∑ l : Fin k, b3Inp.refund l x
        rw [hsum_eq]
        exact hctx.residual_ge x hx
      pos_iff := fun i => by rw [hU_chartSet]; exact hctx.pos_iff i
      pos_ne := hctx.pos_ne
      gap := fun i hi j hj hsi hsj => by
        rw [hU_chartSet]
        have hmean_eq : ∀ m ∈ ctx.pos,
            MeasuredGap.qMean (V m) b3Inp.Q ctx.U = inp.q m := by
          intro m hm
          have hv_pos : 0 < (V m).val ctx.U := (hctx.pos_iff m).mp hm
          unfold MeasuredGap.qMean MeasuredGap.qInt
          rw [setIntegral_congr_fun hmeas_U hQ_eqOn, ← hU_set, ← hq_int m hm, hU_set]
          exact mul_div_cancel_right₀ (inp.q m) hv_pos.ne'
        rw [hmean_eq j hj, hmean_eq i hi]
        have hj_hi : inp.hi ≤ inp.q j := of_decide_eq_true hsj
        have hi_not : ¬ (inp.hi ≤ inp.q i) := of_decide_eq_false hsi
        have hi_lo : inp.q i ≤ inp.lo := (hsplit i hi).resolve_right hi_not
        change inp.hi - inp.lo ≤ inp.q j - inp.q i
        linarith
      G_pos := hctx.G_pos_ok
      M_open := hctx.M_open
      entry := fun i hi => by
        have hideal_pos : ∀ i' l', ctx.M₀.symm l' ∈ ctx.pos →
            MeasuredGap.idealTable V b3Inp i' l' =
              ctx.A₀ i' l' + ∫ x in ctx.U, ctx.refund l' x ∂(V i').measure := by
          intro i' l' hl'
          unfold MeasuredGap.idealTable
          rw [hU_chartSet, setIntegral_congr_fun hmeas_U (href_eqOn l')]
          have hA : b3Inp.A₀ i' l' = ctx.A₀ i' l' := by
            change (if ctx.M₀.symm l' ∈ ctx.pos then ctx.A₀ i' l' else _) = ctx.A₀ i' l'
            exact ite_eq_left hl'
          rw [hA]
        have hres_eq : MeasuredGap.residualVal V b3Inp i =
            (V i).val ctx.U - ∑ l' : Fin k, ∫ x in ctx.U, ctx.refund l' x ∂(V i).measure := by
          unfold MeasuredGap.residualVal
          rw [hU_chartSet]
          congr 1
          exact Finset.sum_congr rfl fun l' _ => setIntegral_congr_fun hmeas_U (href_eqOn l')
        rw [hres_eq]
        have hshort_eq : b3Inp.G₀.rowShortfall (MeasuredGap.idealTable V b3Inp) b3Inp.M₀ i =
            ctx.G_pos.rowShortfall
              (fun i' l' => ctx.A₀ i' l' + ∫ x in ctx.U, ctx.refund l' x ∂(V i').measure)
              ctx.M₀ i := by
          have hG0 : b3Inp.G₀ = ctx.G_pos := rfl
          have hM0 : b3Inp.M₀ = ctx.M₀ := rfl
          rw [hG0, hM0]
          unfold BipOpenGraph.rowShortfall
          by_cases hne : (ctx.G_pos.neighbors i).Nonempty
          · rw [dite_eq_left hne, dite_eq_left hne]
            refine Finset.sup'_congr hne rfl fun l hl => ?_
            have hl_edge := ctx.G_pos.mem_neighbors.mp hl
            have hl_pos := (hctx.G_pos_ok (i, l) hl_edge).2
            have hMi_pos := (hctx.G_pos_ok (i, ctx.M₀ i) (hctx.M_open i hi)).2
            rw [hideal_pos i l hl_pos, hideal_pos i (ctx.M₀ i) hMi_pos]
          · rw [dite_eq_right hne, dite_eq_right hne]
        rw [hshort_eq]
        exact hctx.entry i hi
      frozen_entry := fun i hi f hf => by
        unfold MeasuredGap.idealTable MeasuredGap.residualVal
        rw [hU_chartSet, setIntegral_congr_fun hmeas_U (href_eqOn f),
          setIntegral_congr_fun hmeas_U (href_eqOn (b3Inp.M₀ i))]
        have hsum_ref : ∑ l' : Fin k, ∫ x in ctx.U, b3Inp.refund l' x ∂(V i).measure =
            ∑ l' : Fin k, ∫ x in ctx.U, ctx.refund l' x ∂(V i).measure :=
          Finset.sum_congr rfl fun l' _ => setIntegral_congr_fun hmeas_U (href_eqOn l')
        rw [hsum_ref]
        have hMi_pos : ctx.M₀.symm (ctx.M₀ i) ∈ ctx.pos := by
          rw [Equiv.symm_apply_apply]; exact hi
        have hA_Mi : b3Inp.A₀ i (b3Inp.M₀ i) = ctx.A₀ i (ctx.M₀ i) := by
          change (if ctx.M₀.symm (ctx.M₀ i) ∈ ctx.pos then ctx.A₀ i (ctx.M₀ i) else _) = _
          exact ite_eq_left hMi_pos
        have hf' : ctx.M₀.symm f ∉ ctx.pos := hf
        have hA_f : b3Inp.A₀ i f ≤
            ctx.A₀ i (ctx.M₀ i) + ∫ x in ctx.U, ctx.refund (ctx.M₀ i) x ∂(V i).measure -
              ∫ x in ctx.U, ctx.refund f x ∂(V i).measure +
              ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
                ((V i).val ctx.U - ∑ l' : Fin k, ∫ x in ctx.U, ctx.refund l' x ∂(V i).measure) := by
          change (if ctx.M₀.symm f ∈ ctx.pos then ctx.A₀ i f else min (ctx.A₀ i f) _) ≤ _
          rw [ite_eq_right hf']
          refine (min_le_right _ _).trans_eq ?_
          dsimp only
          change ctx.A₀ i (ctx.M₀ i) + rchartStepInt recU (b3Inp.refund (ctx.M₀ i)) i -
              rchartStepInt recU (b3Inp.refund f) i +
              ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
                (PriceGrid.RChart.rval recU i -
                  ∑ l : Fin k, rchartStepInt recU (b3Inp.refund l) i) = _
          rw [href_int_eq i (ctx.M₀ i), href_int_eq i f, hvalU_eq i]
          congr 2
          congr 1
          exact Finset.sum_congr rfl fun l' _ => href_int_eq i l'
        have hM0_eq : b3Inp.M₀ = ctx.M₀ := rfl
        rw [hA_Mi, hM0_eq]
        linarith }
  have hQ_recU : ∀ r ∈ recU, StepConstOn b3Inp.Q r.seg :=
    fun r hr => canonStepFn_stepConstOn hsegs_val hsegs_disj hQ_step_segs r.seg
      (List.mem_map_of_mem hr)
  have href_recU : ∀ l ∈ b3Inp.refundTitles, ∀ r ∈ recU, StepConstOn (b3Inp.refund l) r.seg :=
    fun l _ r hr => href_recU_all l r hr
  have hspecQ := concreteB3TreeScores_specQ hyp hokU rfl hQ_recU href_recU
  have hspecN := (specN_of_specQ hspecQ).mono fun x m h => by simpa using h
  obtain ⟨heLam, hρ_log⟩ :=
    divB3Refund_log_bounds hctx.k_ge hctx.d_pos hctx.τ_pos hctx.rstar_pos
      hd_le hΓ1 hd_pow hτ_pow hr_pow
  unfold concreteDivB3Refund
  dsimp only [RWTree.map]
  refine hspecN.bind fun ⟨out, finScores⟩ m ⟨hpost, hfin, nb, hcp, hcm, hnb_le⟩ => .pure ?_
  dsimp only at hpost hfin hcp hcm hnb_le
  have hpoly := concreteB3Tree_queries_poly_with_refunds hyp hpost hctx.refund_card_le heLam hρ_log
  have hpost_nb : MeasuredGap.B3Post V b3Inp (b3CostRes k b3Inp.e b3Inp.rstar)
      (b3COpt k b3Inp.Γ) (PriceGrid.b1Budget k) out (k * nb.card) :=
    { hpost with
      queries := hnb_le.trans (by omega) }
  have hpoly_nb :=
    concreteB3Tree_queries_poly_with_refunds hyp hpost_nb hctx.refund_card_le heLam hρ_log
  have hrecU_ends : rchartEnds recU = pieceListEnds (PhysicalDivision.geo inp.chart) :=
    rchartEnds_rpieceListToRChart inp.chart
  refine ⟨⟨out, finScores, m, rfl, hyp, hpost, hfin,
    ⟨nb, hrecU_ends ▸ hcp, hrecU_ends ▸ hcm, hpoly_nb⟩⟩, ?_⟩
  simpa [Nat.add_zero, divB3RefundEPlus, MeasuredGap.eCl, b3Inp, divB3RefundToMGInput] using hpoly

/-- Relabeling preserves `PhysicalDivision.SpecN` with identical path query counts. -/
lemma specN_relabel {k n : ℕ} {α : Type} (f : Fin k → Fin n) {V : Fin n → CakeValuation}
    {post : α → ℕ → Prop} {t : RWTree k α} (h : PhysicalDivision.SpecN (V ∘ f) post t) :
    PhysicalDivision.SpecN V post (MeasuredGap.relabelTree f t) := by
  induction h with
  | pure hp => exact .pure hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 ih

private def divListAtZero : List ℝ → ℕ → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => divListAtZero xs i

private lemma divListAtZero_map_get {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (r : Fin l.length),
      divListAtZero (l.map f) r.1 = f (l.get r)
  | [], r => Fin.elim0 r
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: as, ⟨i + 1, h⟩ => divListAtZero_map_get f as ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Half-open interior `[s_r.a, s_r.b)` of segment `r` of chart `E`. -/
def segIcoSet (E : Chart) (r : Fin E.segs.length) : Set ℝ :=
  Set.Ico (E.segs.get r).a (E.segs.get r).b

/-- Union of half-open segment interiors `[s_r.a, s_r.b)` over `E`. -/
def unionSegIco (E : Chart) : Set ℝ :=
  ⋃ r : Fin E.segs.length, segIcoSet E r

private lemma segIcoSet_subset_toSet (E : Chart) (r : Fin E.segs.length) :
    segIcoSet E r ⊆ (E.segs.get r).toSet := by
  intro x hx
  unfold segIcoSet at hx
  unfold ChartSeg.toSet
  split_ifs
  · exact ⟨hx.1, hx.2.le⟩
  · exact hx

private lemma segs_pairwise_disjoint {E : Chart} (hE : E.Valid) :
    E.segs.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) :=
  hE.2.imp fun hp => ChartSeg.Precedes.disjoint hp

private lemma segIcoSet_disjoint {E : Chart} (hE : E.Valid)
    {r₁ r₂ : Fin E.segs.length} (hne : r₁ ≠ r₂) :
    Disjoint (segIcoSet E r₁) (segIcoSet E r₂) := by
  have hpw := List.pairwise_iff_get.mp (segs_pairwise_disjoint hE)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hpw r₁ r₂ hlt).mono (segIcoSet_subset_toSet E r₁) (segIcoSet_subset_toSet E r₂)
  · exact ((hpw r₂ r₁ hgt).symm).mono (segIcoSet_subset_toSet E r₁) (segIcoSet_subset_toSet E r₂)

/-- Lift a `StepFn E` (`Fin E.segs.length → ℝ`) to `ℝ → ℝ` with outside default `g_def`. -/
noncomputable def liftStepFn (E : Chart) (g : StepFn E) (g_def : ℝ) (y : ℝ) : ℝ :=
  (∑ r : Fin E.segs.length, (segIcoSet E r).indicator (fun _ => g r) y) +
    (unionSegIco E)ᶜ.indicator (fun _ => g_def) y

lemma liftStepFn_on_seg {E : Chart} (hE : E.Valid) (g : StepFn E) (g_def : ℝ)
    (r : Fin E.segs.length) {y : ℝ} (hy : y ∈ segIcoSet E r) :
    liftStepFn E g g_def y = g r := by
  unfold liftStepFn
  have hy_u : y ∈ unionSegIco E := Set.mem_iUnion.mpr ⟨r, hy⟩
  have hout : (unionSegIco E)ᶜ.indicator (fun _ => g_def) y = 0 :=
    Set.indicator_of_notMem (by simp [hy_u]) _
  rw [hout, add_zero, Finset.sum_eq_single r]
  · exact Set.indicator_of_mem hy _
  · intro r' _ hne
    exact Set.indicator_of_notMem
      (fun hy' => Set.disjoint_left.mp (segIcoSet_disjoint hE hne.symm) hy hy') _
  · intro h; exact absurd (Finset.mem_univ r) h

lemma liftStepFn_outside (E : Chart) (g : StepFn E) (g_def : ℝ)
    {y : ℝ} (hy : y ∉ unionSegIco E) :
    liftStepFn E g g_def y = g_def := by
  unfold liftStepFn
  have hsum0 : ∑ r : Fin E.segs.length, (segIcoSet E r).indicator (fun _ => g r) y = 0 :=
    Finset.sum_eq_zero fun r _ =>
      Set.indicator_of_notMem (fun hr => hy (Set.mem_iUnion.mpr ⟨r, hr⟩)) _
  rw [hsum0, zero_add, Set.indicator_of_mem (Set.mem_compl hy)]

/-- Indices of positive-width segments (`s.a < s.b`) of `E`. -/
noncomputable def posSegIndices (E : Chart) : List (Fin E.segs.length) :=
  (List.finRange E.segs.length).filter (fun r => decide ((E.segs.get r).a < (E.segs.get r).b))

/-- Initial `PhysicalDivision.RPiece` list for step-mode (`isConst = false`) built from `E` and
recorded `bvals` in `0` queries. -/
noncomputable def stepModeInitChart (k : ℕ) (Color : Type) (E : Chart)
    (bvals : Fin k → List ℝ) : List (PhysicalDivision.RPiece k Color) :=
  (posSegIndices E).map fun r =>
    (⟨(E.segs.get r).a, (E.segs.get r).b, none⟩, fun i => divListAtZero (bvals i) r.val)

/-- Right-closed endpoint singletons `⟨s.b, s.b, true⟩` of `E`, complementing `unionSegIco E`
inside `E.toSet`. -/
def remPtsList (E : Chart) : List ChartSeg :=
  (E.segs.filter (fun s => s.rc)).map (fun s => ⟨s.b, s.b, true⟩)

lemma stepModeInitChart_props {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {E : Chart} (hE : E.Valid)
    {bvals : Fin k → List ℝ}
    (hbvals : ∀ i : Fin k, bvals i = E.segs.map (fun s => (V i).val (Set.Icc s.a s.b))) :
    let L := stepModeInitChart k Color E bvals
    PhysicalDivision.ChartOK V L ∧
    (∀ s ∈ PhysicalDivision.geo L, s.own = none) ∧
    PhysicalDivision.chartSet (PhysicalDivision.geo L) = unionSegIco E ∧
    (PhysicalDivision.geo L).length ≤ E.segs.length ∧
    (∀ i : Fin k, (V i).val (unionSegIco E) = (V i).val E.toSet) ∧
    (∀ (g : StepFn E) (g_def : ℝ),
      PhysicalDivision.StepOn (PhysicalDivision.geo L) (liftStepFn E g g_def)) ∧
    (∀ (g : StepFn E) (g_def : ℝ) (i : Fin k),
      ∫ x in unionSegIco E, liftStepFn E g g_def x ∂(V i).measure =
        stepIntegral E g (V i)) ∧
    (∀ s ∈ remPtsList E, s.Valid) ∧
    (remPtsList E).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) ∧
    Disjoint (unionSegIco E) (segListSet (remPtsList E)) ∧
    unionSegIco E ∪ segListSet (remPtsList E) = E.toSet ∧
    (∀ i : Fin k, (V i).val (segListSet (remPtsList E)) = 0) := by
  intro L
  have hgeo_eq : PhysicalDivision.geo L =
      (posSegIndices E).map (fun r => (⟨(E.segs.get r).a, (E.segs.get r).b, none⟩ :
        PhysicalDivision.Piece Color)) := by
    simp [L, stepModeInitChart, PhysicalDivision.geo]
  have hnodup_pos : (posSegIndices E).Nodup :=
    (List.nodup_finRange E.segs.length).filter _
  have hgeo_ok : PhysicalDivision.GeoOK (PhysicalDivision.geo L) := by
    rw [hgeo_eq]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      have hlt : (E.segs.get r).a < (E.segs.get r).b :=
        of_decide_eq_true (List.mem_filter.mp hr).2
      have hsv := hE.1 _ (List.get_mem E.segs r)
      exact ⟨hsv.1, hlt, hsv.2.2⟩
    · rw [List.pairwise_map]
      exact hnodup_pos.pairwise_of_forall_ne fun r₁ _ r₂ _ hne =>
        segIcoSet_disjoint hE hne
  have hchart_ok : PhysicalDivision.ChartOK V L := by
    refine ⟨hgeo_ok, fun p hp i => ?_⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    dsimp only
    rw [hbvals i, divListAtZero_map_get]
    have hsv := hE.1 _ (List.get_mem E.segs r)
    change (V i).val (Set.Icc (E.segs.get r).a (E.segs.get r).b) =
      (V i).val (Set.Ico (E.segs.get r).a (E.segs.get r).b)
    have hsplit : Set.Icc (E.segs.get r).a (E.segs.get r).b =
        Set.Ico (E.segs.get r).a (E.segs.get r).b ∪ {(E.segs.get r).b} :=
      (Set.Ico_union_right hsv.2.1).symm
    rw [hsplit, (V i).val_union_disjoint (by simp) (measurableSet_singleton _),
      (V i).val_singleton, add_zero]
  have hnone : ∀ s ∈ PhysicalDivision.geo L, s.own = none := by
    rw [hgeo_eq]; intro s hs; obtain ⟨_, -, rfl⟩ := List.mem_map.mp hs; rfl
  have hset : PhysicalDivision.chartSet (PhysicalDivision.geo L) = unionSegIco E := by
    ext x
    rw [hgeo_eq]
    simp only [PhysicalDivision.chartSet, unionSegIco, segIcoSet, PhysicalDivision.Piece.set,
      posSegIndices, Set.mem_iUnion, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨r, _, rfl⟩, hx⟩; exact ⟨r, hx⟩
    · rintro ⟨r, hx⟩
      exact ⟨_, ⟨r, lt_of_le_of_lt hx.1 hx.2, rfl⟩, hx⟩
  have hlen : (PhysicalDivision.geo L).length ≤ E.segs.length := by
    rw [hgeo_eq, List.length_map]
    calc (posSegIndices E).length ≤ (List.finRange E.segs.length).length :=
          List.length_filter_le _ _
      _ = E.segs.length := List.length_finRange
  have hrem_val : ∀ s ∈ remPtsList E, s.Valid := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hsv := hE.1 s (List.mem_of_mem_filter hs)
    exact ⟨hsv.1.trans hsv.2.1, le_rfl, hsv.2.2⟩
  have hrem_disj : (remPtsList E).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) := by
    have haux : ∀ (M : List ChartSeg),
        (∀ s ∈ M, s.Valid) →
        M.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) →
        ((M.filter (fun s => s.rc)).map (fun s => (⟨s.b, s.b, true⟩ : ChartSeg))).Pairwise
          (fun t₁ t₂ => Disjoint t₁.toSet t₂.toSet) := by
      intro M
      induction M with
      | nil => intros; simp
      | cons s ms ih =>
          intro hvm hdm
          obtain ⟨hd_head, hd_tail⟩ := List.pairwise_cons.mp hdm
          have hs_val := hvm s List.mem_cons_self
          have hms_val : ∀ t ∈ ms, t.Valid := fun t ht => hvm t (List.mem_cons_of_mem s ht)
          by_cases hrc : s.rc = true
          · simp only [List.filter_cons_of_pos hrc, List.map_cons, List.pairwise_cons]
            refine ⟨?_, ih hms_val hd_tail⟩
            intro t' ht'
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
            obtain ⟨ht_ms, htrc⟩ := List.mem_filter.mp ht
            have ht_val := hms_val t ht_ms
            have hsb_sub : (⟨s.b, s.b, true⟩ : ChartSeg).toSet ⊆ s.toSet := by
              intro x hx
              simp only [ChartSeg.toSet, ↓reduceIte, Set.mem_Icc] at hx
              simp only [ChartSeg.toSet, hrc, ↓reduceIte, Set.mem_Icc]
              exact ⟨hs_val.2.1.trans hx.1, hx.2⟩
            have htb_sub : (⟨t.b, t.b, true⟩ : ChartSeg).toSet ⊆ t.toSet := by
              intro x hx
              simp only [ChartSeg.toSet, ↓reduceIte, Set.mem_Icc] at hx
              simp only [ChartSeg.toSet, htrc, ↓reduceIte, Set.mem_Icc]
              exact ⟨ht_val.2.1.trans hx.1, hx.2⟩
            exact (hd_head t ht_ms).mono hsb_sub htb_sub
          · have hrcf : ¬ (s.rc = true) := hrc
            simp only [List.filter_cons_of_neg hrcf]
            exact ih hms_val hd_tail
    exact haux E.segs hE.1 (segs_pairwise_disjoint hE)
  have hdisj_urem : Disjoint (unionSegIco E) (segListSet (remPtsList E)) := by
    rw [Set.disjoint_left]
    intro x hxU hxR
    obtain ⟨r₁, hxr₁⟩ := Set.mem_iUnion.mp hxU
    simp only [segListSet, remPtsList, Set.mem_iUnion, List.mem_map, List.mem_filter] at hxR
    obtain ⟨_, ⟨s₂, ⟨hs₂_mem, hs₂_rc⟩, rfl⟩, hxs₂⟩ := hxR
    obtain ⟨r₂, hr₂_eq⟩ := List.mem_iff_get.mp hs₂_mem
    simp only [ChartSeg.toSet, ↓reduceIte, Set.mem_Icc] at hxs₂
    have hxb : x = (E.segs.get r₂).b := by rw [hr₂_eq]; linarith [hxs₂.1, hxs₂.2]
    by_cases hr : r₁ = r₂
    · subst hr
      unfold segIcoSet at hxr₁
      exact (ne_of_lt hxr₁.2) hxb
    · have hs₂_val := hE.1 _ (List.get_mem E.segs r₂)
      have hx_in2 : x ∈ (E.segs.get r₂).toSet := by
        rw [hxb]
        have hrc2 : (E.segs.get r₂).rc = true := by rwa [hr₂_eq]
        unfold ChartSeg.toSet
        rw [ite_eq_left hrc2]
        exact ⟨hs₂_val.2.1, le_rfl⟩
      have hpw := List.pairwise_iff_get.mp (segs_pairwise_disjoint hE)
      have hdisj12 : Disjoint (E.segs.get r₁).toSet (E.segs.get r₂).toSet := by
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · exact hpw r₁ r₂ hlt
        · exact (hpw r₂ r₁ hgt).symm
      exact Set.disjoint_left.mp hdisj12 (segIcoSet_subset_toSet E r₁ hxr₁) hx_in2
  have hunion_eq : unionSegIco E ∪ segListSet (remPtsList E) = E.toSet := by
    ext x
    constructor
    · rintro (hxU | hxR)
      · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxU
        rw [chart_toSet_eq_segListSet]
        exact Set.mem_iUnion₂.mpr ⟨E.segs.get r, List.get_mem E.segs r,
          segIcoSet_subset_toSet E r hxr⟩
      · simp only [segListSet, remPtsList, Set.mem_iUnion, List.mem_map, List.mem_filter] at hxR
        obtain ⟨_, ⟨s, ⟨hs_mem, hs_rc⟩, rfl⟩, hxs⟩ := hxR
        have hsv := hE.1 s hs_mem
        simp only [ChartSeg.toSet, ↓reduceIte, Set.mem_Icc] at hxs
        have hxs' : x ∈ s.toSet := by
          simp only [ChartSeg.toSet, hs_rc, ↓reduceIte, Set.mem_Icc]
          exact ⟨hsv.2.1.trans hxs.1, hxs.2⟩
        rw [chart_toSet_eq_segListSet]
        exact Set.mem_iUnion₂.mpr ⟨s, hs_mem, hxs'⟩
    · intro hxE
      rw [chart_toSet_eq_segListSet] at hxE
      obtain ⟨s, hs_mem, hxs⟩ := Set.mem_iUnion₂.mp hxE
      obtain ⟨r, hr_eq⟩ := List.mem_iff_get.mp hs_mem
      by_cases hrc : s.rc = true
      · have hxs_icc : s.a ≤ x ∧ x ≤ s.b := by
          simpa [ChartSeg.toSet, hrc] using hxs
        rcases lt_or_eq_of_le hxs_icc.2 with hlt | heq
        · left
          refine Set.mem_iUnion.mpr ⟨r, ?_⟩
          unfold segIcoSet
          rw [hr_eq]
          exact ⟨hxs_icc.1, hlt⟩
        · right
          simp only [segListSet, remPtsList, Set.mem_iUnion, List.mem_map, List.mem_filter]
          refine ⟨⟨s.b, s.b, true⟩, ⟨s, ⟨hs_mem, hrc⟩, rfl⟩, ?_⟩
          simp [ChartSeg.toSet, heq]
      · have hrcf : s.rc = false := Bool.eq_false_iff.mpr hrc
        have hxs_ico : s.a ≤ x ∧ x < s.b := by
          simpa [ChartSeg.toSet, hrcf] using hxs
        left
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        unfold segIcoSet
        rw [hr_eq]
        exact hxs_ico
  have hrem_zero : ∀ i : Fin k, (V i).val (segListSet (remPtsList E)) = 0 := by
    intro i
    have haux : ∀ M : List ChartSeg, (∀ t ∈ M, t.a = t.b) → (V i).val (segListSet M) = 0 := by
      intro M
      induction M with
      | nil => intros; simp [segListSet]
      | cons t ms ih =>
          intro hpt
          have ht_eq := hpt t List.mem_cons_self
          have ht_sub : t.toSet ⊆ {t.a} := by
            intro x hx
            unfold ChartSeg.toSet at hx
            split_ifs at hx
            · rw [Set.mem_singleton_iff]; linarith [hx.1, hx.2, ht_eq]
            · exfalso; linarith [hx.1, hx.2, ht_eq]
          have ht0 : (V i).val t.toSet = 0 :=
            le_antisymm (((V i).val_mono ht_sub).trans_eq ((V i).val_singleton t.a))
              ((V i).val_nonneg _)
          have hms0 : (V i).val (segListSet ms) = 0 :=
            ih fun s hs => hpt s (List.mem_cons_of_mem t hs)
          rw [segListSet_cons]
          have hle : (V i).val (t.toSet ∪ segListSet ms) ≤
              (V i).val t.toSet + (V i).val (segListSet ms) :=
            MeasureTheory.measureReal_union_le t.toSet (segListSet ms)
          exact le_antisymm (hle.trans_eq (by rw [ht0, hms0, add_zero]))
            ((V i).val_nonneg _)
    refine haux (remPtsList E) fun t ht => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    rfl
  have hmeas_rem : MeasurableSet (segListSet (remPtsList E)) := by
    rw [← canonicalizeChart_toSet hrem_val]
    exact Chart.measurableSet_toSet _
  have hval_union : ∀ i : Fin k, (V i).val (unionSegIco E) = (V i).val E.toSet := by
    intro i
    rw [← hunion_eq, (V i).val_union_disjoint hdisj_urem hmeas_rem, hrem_zero i, add_zero]
  have hstep : ∀ (g : StepFn E) (g_def : ℝ),
      PhysicalDivision.StepOn (PhysicalDivision.geo L) (liftStepFn E g g_def) := by
    intro g g_def p hp y hy
    rw [hgeo_eq] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hlt : (E.segs.get r).a < (E.segs.get r).b :=
      of_decide_eq_true (List.mem_filter.mp hr).2
    have hlo : (E.segs.get r).a ∈ segIcoSet E r := ⟨le_rfl, hlt⟩
    rw [liftStepFn_on_seg hE g g_def r hy, liftStepFn_on_seg hE g g_def r hlo]
  have hint : ∀ (g : StepFn E) (g_def : ℝ) (i : Fin k),
      ∫ x in unionSegIco E, liftStepFn E g g_def x ∂(V i).measure = stepIntegral E g (V i) := by
    intro g g_def i
    rw [← hset, (PhysicalDivision.integral_eq_stepSum V i hgeo_ok (hstep g g_def)).2]
    unfold PhysicalDivision.stepSum
    rw [hgeo_eq, List.map_map]
    have hmap_eq : (posSegIndices E).map
        ((fun t : PhysicalDivision.Piece Color =>
            liftStepFn E g g_def t.lo * (V i).val t.set) ∘
          fun r : Fin E.segs.length => ⟨(E.segs.get r).a, (E.segs.get r).b, none⟩) =
        (posSegIndices E).map (fun r => g r * (V i).val (E.segs.get r).toSet) := by
      refine List.map_congr_left fun r hr => ?_
      dsimp only [Function.comp_apply]
      have hlt : (E.segs.get r).a < (E.segs.get r).b :=
        of_decide_eq_true (List.mem_filter.mp hr).2
      have hlo : (E.segs.get r).a ∈ segIcoSet E r := ⟨le_rfl, hlt⟩
      rw [liftStepFn_on_seg hE g g_def r hlo]
      congr 1
      have hsv := hE.1 _ (List.get_mem E.segs r)
      change (V i).val (Set.Ico (E.segs.get r).a (E.segs.get r).b) =
        (V i).val (E.segs.get r).toSet
      rw [(E.segs.get r).val_toSet (V i) hsv.2.1]
      have hsplit : Set.Icc (E.segs.get r).a (E.segs.get r).b =
          Set.Ico (E.segs.get r).a (E.segs.get r).b ∪ {(E.segs.get r).b} :=
        (Set.Ico_union_right hsv.2.1).symm
      rw [hsplit, (V i).val_union_disjoint (by simp) (measurableSet_singleton _),
        (V i).val_singleton, add_zero]
    rw [hmap_eq]
    unfold stepIntegral posSegIndices
    have hfin : ∀ (M : List (Fin E.segs.length)),
        ((M.filter (fun r => decide ((E.segs.get r).a < (E.segs.get r).b))).map
          (fun r => g r * (V i).val (E.segs.get r).toSet)).sum =
        (M.map (fun r => g r * (V i).val (E.segs.get r).toSet)).sum := by
      intro M
      induction M with
      | nil => simp
      | cons r rs ih =>
          by_cases hlt : (E.segs.get r).a < (E.segs.get r).b
          · have hdec : decide ((E.segs.get r).a < (E.segs.get r).b) = true :=
              decide_eq_true hlt
            simp only [List.filter_cons, hdec, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          · have hdec : decide ((E.segs.get r).a < (E.segs.get r).b) = false :=
              decide_eq_false hlt
            have hsv := hE.1 _ (List.get_mem E.segs r)
            have heq_ab : (E.segs.get r).a = (E.segs.get r).b :=
              le_antisymm hsv.2.1 (not_lt.mp hlt)
            have h0 : (V i).val (E.segs.get r).toSet = 0 := by
              rw [(E.segs.get r).val_toSet (V i) hsv.2.1, heq_ab, Set.Icc_self,
                (V i).val_singleton]
            simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte, ih,
              List.map_cons, List.sum_cons, h0, mul_zero, zero_add]
    rw [hfin (List.finRange E.segs.length), ← Fin.sum_univ_def]
  exact ⟨hchart_ok, hnone, hset, hlen, hval_union, hstep, hint, hrem_val, hrem_disj,
    hdisj_urem, hunion_eq, hrem_zero⟩

/-- Initial 1-piece `PhysicalDivision.RPiece` list for constant-rate mode (`isConst = true`) on the
restricted valuation profile `i ↦ restrictCakeVal (V (f i)) E.toSet`. -/
def constModeInitChart (k : ℕ) (Color : Type) (bvals : Fin k → List ℝ) :
    List (PhysicalDivision.RPiece k Color) :=
  [(⟨0, 1, none⟩, fun i => (bvals i).sum)]

lemma constModeInitChart_props {n k : ℕ} {Color : Type}
    (V : Fin n → CakeValuation) {E : Chart} (hE : E.Valid)
    (f : Fin k → Fin n) {bvals : Fin k → List ℝ}
    (hbvals : ∀ i : Fin k, bvals i = E.segs.map (fun s => (V (f i)).val (Set.Icc s.a s.b))) :
    let V_E : Fin k → CakeValuation :=
      fun i => restrictCakeVal (V (f i)) E.toSet E.measurableSet_toSet
    let L := constModeInitChart k Color bvals
    PhysicalDivision.ChartOK V_E L ∧
    (∀ s ∈ PhysicalDivision.geo L, s.own = none) ∧
    PhysicalDivision.chartSet (PhysicalDivision.geo L) = Set.Ico (0 : ℝ) 1 ∧
    (PhysicalDivision.geo L).length = 1 ∧
    (∀ i : Fin k, (V_E i).val (Set.Ico (0 : ℝ) 1) = (V (f i)).val E.toSet) ∧
    (∀ i : Fin k, (bvals i).sum = (V (f i)).val E.toSet) ∧
    (E.restrict ⟨1, 1, true⟩).Valid ∧
    Disjoint (E.toSet ∩ Set.Ico (0 : ℝ) 1) (E.restrict ⟨1, 1, true⟩).toSet ∧
    (E.toSet ∩ Set.Ico (0 : ℝ) 1) ∪ (E.restrict ⟨1, 1, true⟩).toSet = E.toSet ∧
    (∀ i : Fin k, (V (f i)).val (E.restrict ⟨1, 1, true⟩).toSet = 0) := by
  intro V_E L
  have hsum_eq : ∀ i : Fin k, (bvals i).sum = (V (f i)).val E.toSet := by
    intro i
    rw [hE.val_toSet_Icc (V (f i)), hbvals i]
  have hE_sub : E.toSet ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [chart_toSet_eq_segListSet] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    have hsv := hE.1 s hs
    unfold ChartSeg.toSet at hxs
    split_ifs at hxs
    · exact ⟨hsv.1.trans hxs.1, hxs.2.trans hsv.2.2⟩
    · exact ⟨hsv.1.trans hxs.1, hxs.2.le.trans hsv.2.2⟩
  have hrest1_val : (E.restrict ⟨1, 1, true⟩).Valid := E.restrict_valid hE ⟨1, 1, true⟩
  have hrest1_set : (E.restrict ⟨1, 1, true⟩).toSet = E.toSet ∩ {1} := by
    rw [E.restrict_toSet]
    simp [ChartSeg.toSet]
  have hdisj1 : Disjoint (E.toSet ∩ Set.Ico (0 : ℝ) 1) (E.restrict ⟨1, 1, true⟩).toSet := by
    rw [hrest1_set]
    exact (by simp : Disjoint (Set.Ico (0 : ℝ) 1) ({1} : Set ℝ)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hunion1 : (E.toSet ∩ Set.Ico (0 : ℝ) 1) ∪ (E.restrict ⟨1, 1, true⟩).toSet = E.toSet := by
    rw [hrest1_set, ← Set.inter_union_distrib_left, Set.Ico_union_right zero_le_one]
    exact Set.inter_eq_left.mpr hE_sub
  have hrest1_zero : ∀ i : Fin k, (V (f i)).val (E.restrict ⟨1, 1, true⟩).toSet = 0 := by
    intro i
    rw [hrest1_set]
    exact le_antisymm
      (((V (f i)).val_mono Set.inter_subset_right).trans_eq ((V (f i)).val_singleton 1))
      ((V (f i)).val_nonneg _)
  have hVE_ico : ∀ i : Fin k, (V_E i).val (Set.Ico (0 : ℝ) 1) = (V (f i)).val E.toSet := by
    intro i
    dsimp only [V_E]
    rw [restrictCakeVal_val _ E.measurableSet_toSet, Set.inter_comm]
    have hval_split : (V (f i)).val E.toSet = (V (f i)).val (E.toSet ∩ Set.Ico (0 : ℝ) 1) := by
      conv_lhs => rw [← hunion1]
      rw [(V (f i)).val_union_disjoint hdisj1 (E.restrict ⟨1, 1, true⟩).measurableSet_toSet,
        hrest1_zero i, add_zero]
    exact hval_split.symm
  have hgeo_ok : PhysicalDivision.GeoOK (PhysicalDivision.geo L) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [L, constModeInitChart, PhysicalDivision.geo, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      subst hp
      exact ⟨le_rfl, zero_lt_one, le_rfl⟩
    · simp [L, constModeInitChart, PhysicalDivision.geo]
  have hchart_ok : PhysicalDivision.ChartOK V_E L := by
    refine ⟨hgeo_ok, fun p hp i => ?_⟩
    simp only [L, constModeInitChart, List.mem_singleton] at hp
    subst hp
    dsimp only [PhysicalDivision.Piece.set]
    rw [hsum_eq i, hVE_ico i]
  refine ⟨hchart_ok, ?_, ?_, rfl, hVE_ico, hsum_eq, hrest1_val, hdisj1, hunion1, hrest1_zero⟩
  · intro s hs
    simp only [L, constModeInitChart, PhysicalDivision.geo, List.map_cons, List.map_nil,
      List.mem_singleton] at hs
    subst hs; rfl
  · simp [L, constModeInitChart, PhysicalDivision.geo, PhysicalDivision.Piece.set]

/-- Intersect a pairwise-disjoint list of valid `ChartSeg`s with `E : Chart` and canonicalize. -/
noncomputable def restrictSegsToChart (E : Chart) (L : List ChartSeg) : Chart :=
  canonicalizeChart (L.flatMap fun t => (E.restrict t).segs)

lemma restrictSegsToChart_props {E : Chart} (hE : E.Valid)
    {L : List ChartSeg} (_hv : ∀ t ∈ L, t.Valid)
    (hd : L.Pairwise (fun t₁ t₂ => Disjoint t₁.toSet t₂.toSet)) :
    (restrictSegsToChart E L).Valid ∧
    (restrictSegsToChart E L).toSet = E.toSet ∩ segListSet L := by
  have hflat_val : ∀ s ∈ L.flatMap (fun t => (E.restrict t).segs), s.Valid := by
    intro s hs
    obtain ⟨t, _, hst⟩ := List.mem_flatMap.mp hs
    exact (E.restrict_valid hE t).1 s hst
  have hflat_disj :
      (L.flatMap (fun t => (E.restrict t).segs)).Pairwise
        (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => segs_pairwise_disjoint (E.restrict_valid hE t), ?_⟩
    refine hd.imp ?_
    intro t₁ t₂ hdisj12 s₁ hs₁ s₂ hs₂
    have hsub1 : s₁.toSet ⊆ E.toSet ∩ t₁.toSet := by
      rw [← E.restrict_toSet t₁, chart_toSet_eq_segListSet]
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hx⟩
    have hsub2 : s₂.toSet ⊆ E.toSet ∩ t₂.toSet := by
      rw [← E.restrict_toSet t₂, chart_toSet_eq_segListSet]
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hx⟩
    exact (hdisj12.mono Set.inter_subset_right Set.inter_subset_right).mono hsub1 hsub2
  refine ⟨canonicalizeChart_valid hflat_val hflat_disj, ?_⟩
  unfold restrictSegsToChart
  rw [canonicalizeChart_toSet hflat_val]
  ext x
  simp only [segListSet, List.mem_flatMap, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨s, ⟨t, htL, hst⟩, hxs⟩
    have hx_rest : x ∈ (E.restrict t).toSet := by
      rw [chart_toSet_eq_segListSet]
      exact Set.mem_iUnion₂.mpr ⟨s, hst, hxs⟩
    rw [E.restrict_toSet] at hx_rest
    exact ⟨hx_rest.1, t, htL, hx_rest.2⟩
  · rintro ⟨hxE, t, htL, hxt⟩
    have hx_rest : x ∈ (E.restrict t).toSet := by
      rw [E.restrict_toSet]; exact ⟨hxE, hxt⟩
    rw [chart_toSet_eq_segListSet] at hx_rest
    obtain ⟨s, hst, hxs⟩ := Set.mem_iUnion₂.mp hx_rest
    exact ⟨s, ⟨t, htL, hst⟩, hxs⟩

/-- Universal inverse-residual-floor `k`-power exponent `11 * 84 = 924`
(`1 / r_* ≤ (1000 k)^{84} ≤ k^{924}` for `2 ≤ k`). -/
@[irreducible] def divDRstarExp : ℕ := 11 * divDRstar

/-- Floor on `D.eF` across all `2 ≤ k < 16` and `β ≥ Λ^{30}`, used to bound the bounded-population
general rounding budget by a single constant `divSmallPopBudget : ℕ`. -/
noncomputable def divSmallEFFloor : ℝ :=
  PhysicalDivision.deltaTol divL0 divD0 15 ((PhysicalDivision.Lam divL0 divD0 15) ^ 30) /
    ((divSigma0 * 15 : ℕ) : ℝ)

/-- Universal constant query bound for the bounded-population branch `2 ≤ k < 16`. -/
noncomputable def divSmallPopBudget : ℕ :=
  (32 + divCutoffK0 + 1) *
    (concreteGeneralRoundCost divSmallEFFloor 15 500 (2 * divCutoffK0) +
      divCutoffK0 * concreteGeneralRoundEnds divSmallEFFloor 15 500 (2 * divCutoffK0))

/-- `V`-free valuation of `grantOf` (`ownSet (some c)`) read directly from a recorded `RPiece` list. -/
def recGrantVal {k : ℕ} {Color : Type} [DecidableEq Color]
    (L : List (PhysicalDivision.RPiece k Color)) (c : Color) (i : Fin k) : ℝ :=
  ((L.filter (fun s => decide (s.1.own = some c))).map (fun s => s.2 i)).sum

lemma recGrantVal_eq {k : ℕ} {Color : Type} [DecidableEq Color]
    {V : Fin k → CakeValuation} :
    ∀ {L : List (PhysicalDivision.RPiece k Color)},
      PhysicalDivision.ChartOK V L →
      ∀ (c : Color) (i : Fin k),
        recGrantVal L c i = (V i).val (PhysicalDivision.ownSet (some c) (PhysicalDivision.geo L))
  | [], _, _, _ => by
      simp [recGrantVal, PhysicalDivision.ownSet, PhysicalDivision.geo]
  | p :: rest, hOK, c, i => by
      have hOK_rest : PhysicalDivision.ChartOK V rest :=
        ⟨hOK.1.tail, fun s hs => hOK.2 s (List.mem_cons_of_mem p hs)⟩
      have ih := recGrantVal_eq hOK_rest c i
      have hp_val : p.2 i = (V i).val p.1.set := hOK.2 p List.mem_cons_self i
      simp only [PhysicalDivision.geo, List.map_cons, PhysicalDivision.ownSet_cons]
      by_cases hpc : p.1.own = some c
      · have hdec : decide (p.1.own = some c) = true := decide_eq_true hpc
        have hhead : (⋃ (_ : p.1.own = some c), p.1.set) = p.1.set := by simp [hpc]
        have hdisj : Disjoint p.1.set
            (PhysicalDivision.ownSet (some c) (PhysicalDivision.geo rest)) :=
          hOK.1.disjoint_head.mono_right (PhysicalDivision.ownSet_subset_chartSet (some c) _)
        have hmeas : MeasurableSet
            (PhysicalDivision.ownSet (some c) (PhysicalDivision.geo rest)) :=
          PhysicalDivision.measurableSet_ownSet (some c) _
        unfold recGrantVal at ih ⊢
        simp only [List.filter_cons, hdec, ↓reduceIte, List.map_cons, List.sum_cons, hp_val, ih,
          hhead]
        exact ((V i).val_union_disjoint hdisj hmeas).symm
      · have hdec : decide (p.1.own = some c) = false := decide_eq_false hpc
        have hhead : (⋃ (_ : p.1.own = some c), p.1.set) = ∅ := by simp [hpc]
        unfold recGrantVal at ih ⊢
        simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte, ih, hhead,
          Set.empty_union]
        rfl

/-- `V`-free normalized statistic mean `(∫_U Q dv_i) / tot i` read from a recorded `RPiece` list. -/
noncomputable def recStatMean {k : ℕ} {Color : Type}
    (L : List (PhysicalDivision.RPiece k Color)) (Q : ℝ → ℝ) (tot : Fin k → ℝ) (i : Fin k) : ℝ :=
  (L.map (fun s => Q s.1.lo * s.2 i)).sum / tot i

lemma recStatMean_mul_tot {k : ℕ} {Color : Type}
    {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) {U : Set ℝ}
    (hU : PhysicalDivision.chartSet (PhysicalDivision.geo L) = U)
    {Q : ℝ → ℝ} (hQstep : PhysicalDivision.StepOn (PhysicalDivision.geo L) Q)
    {tot : Fin k → ℝ} {i : Fin k} (htot : 0 < tot i) :
    recStatMean L Q tot i * tot i = ∫ x in U, Q x ∂(V i).measure := by
  unfold recStatMean
  rw [div_mul_cancel₀ _ htot.ne', ← hU, (PhysicalDivision.integral_eq_stepSum V i hOK.1 hQstep).2]
  unfold PhysicalDivision.stepSum PhysicalDivision.geo
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun s hs => by
    dsimp only [Function.comp_apply]
    rw [hOK.2 s hs i]

lemma thr_ge_four_of_ge_16 {k : ℕ} (hk : divCutoffK0 ≤ k) :
    4 ≤ ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ := by
  have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h16 : (4 : ℝ) ≤ (16 : ℝ) ^ (0.95 : ℝ) := by
    have hpow : (16 : ℝ) ^ (0.95 : ℝ) = (2 : ℝ) ^ ((4 : ℝ) * (0.95 : ℝ)) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    rw [hpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hk_pow : (4 : ℝ) ≤ (k : ℝ) ^ (0.95 : ℝ) :=
    h16.trans (Real.rpow_le_rpow (by norm_num) hkR (by norm_num))
  by_contra hlt
  push Not at hlt
  have hle3 : ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ ≤ 3 := by omega
  have hceil : (k : ℝ) ^ (0.95 : ℝ) ≤ 3 :=
    (Nat.le_ceil _).trans (by exact_mod_cast hle3)
  linarith

private lemma P0_le_k_pow_12 {k : ℕ} (hk2 : 2 ≤ k) :
    PhysicalDivision.P0 divL0 k ≤ (k : ℝ) ^ 12 := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have h1 : PhysicalDivision.P0 divL0 k ≤ 2000 * (k : ℝ) := by
    unfold PhysicalDivision.P0 divL0
    push_cast
    linarith
  have h2000 : (2000 : ℝ) ≤ (k : ℝ) ^ 11 := by
    calc (2000 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (k : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) hk2R 11
  calc PhysicalDivision.P0 divL0 k
      ≤ 2000 * (k : ℝ) := h1
    _ ≤ (k : ℝ) ^ 11 * (k : ℝ) := mul_le_mul_of_nonneg_right h2000 (by linarith)
    _ = (k : ℝ) ^ 12 := by ring

lemma sigma_and_Bmax_bounds {k d₀' h_exc : ℕ}
    (hk2 : 2 ≤ k) (hd₀' : d₀' ≤ 5)
    (h_exc_le : h_exc ≤ 200 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊) :
    let Bmax := d₀' + h_exc + 4
    let thr := ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊
    h_exc * Bmax + 4 * k * (d₀' + 4) ≤ divSigma0 * k ∧
    Bmax * (thr + 1) ≤ divSigma0 * k ∧
    ((2 * Bmax * k : ℕ) : ℝ) ≤ (k : ℝ) ^ divBDeg ∧
    (Bmax : ℝ) ≤ PhysicalDivision.P0 divL0 k := by
  intro Bmax thr
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_le : (d₀' : ℝ) ≤ 5 := by exact_mod_cast hd₀'
  have hrpow05_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := by
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hceil05 : (⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20))).le
    linarith
  have hrpow95_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (0.95 : ℝ) := by
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ (0.95 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hceil95 : ((thr + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ (0.95 : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (0.95 : ℝ))).le
    dsimp only [thr]
    push_cast
    linarith
  have hhR : (h_exc : ℝ) ≤ 400 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 : (h_exc : ℝ) ≤ 200 * (⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℝ) := by exact_mod_cast h_exc_le
    linarith
  have hBmaxR : (Bmax : ℝ) ≤ 409 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have hB : (Bmax : ℝ) = (d₀' : ℝ) + (h_exc : ℝ) + 4 := by dsimp [Bmax]; push_cast; ring
    rw [hB]
    linarith
  have hrpow_le_k : (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) := by
    calc (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  have hrpow10_le_k : (k : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) := by
    calc (k : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hreal : ((h_exc * Bmax + 4 * k * (d₀' + 4) : ℕ) : ℝ) ≤ ((divSigma0 * k : ℕ) : ℝ) := by
      have hprod : (h_exc : ℝ) * (Bmax : ℝ) ≤ 163600 * (k : ℝ) := by
        calc (h_exc : ℝ) * (Bmax : ℝ)
            ≤ (400 * (k : ℝ) ^ ((1 : ℝ) / 20)) * (409 * (k : ℝ) ^ ((1 : ℝ) / 20)) :=
              mul_le_mul hhR hBmaxR (by positivity) (by positivity)
          _ = 163600 * ((k : ℝ) ^ ((1 : ℝ) / 20) * (k : ℝ) ^ ((1 : ℝ) / 20)) := by ring
          _ = 163600 * (k : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_add hkpos]; norm_num
          _ ≤ 163600 * (k : ℝ) := mul_le_mul_of_nonneg_left hrpow10_le_k (by norm_num)
      have htail : 4 * (k : ℝ) * ((d₀' : ℝ) + 4) ≤ 36 * (k : ℝ) := by nlinarith
      unfold divSigma0
      push_cast at hprod ⊢
      linarith
    exact_mod_cast hreal
  · have hreal : ((Bmax * (thr + 1) : ℕ) : ℝ) ≤ ((divSigma0 * k : ℕ) : ℝ) := by
      have hprod : (Bmax : ℝ) * ((thr + 1 : ℕ) : ℝ) ≤ 1227 * (k : ℝ) := by
        calc (Bmax : ℝ) * ((thr + 1 : ℕ) : ℝ)
            ≤ (409 * (k : ℝ) ^ ((1 : ℝ) / 20)) * (3 * (k : ℝ) ^ (0.95 : ℝ)) :=
              mul_le_mul hBmaxR hceil95 (by positivity) (by positivity)
          _ = 1227 * ((k : ℝ) ^ ((1 : ℝ) / 20) * (k : ℝ) ^ (0.95 : ℝ)) := by ring
          _ = 1227 * (k : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hkpos]; norm_num
          _ = 1227 * (k : ℝ) := by rw [Real.rpow_one]
      unfold divSigma0
      push_cast at hprod ⊢
      linarith
    exact_mod_cast hreal
  · have hBk : (Bmax : ℝ) ≤ 409 * (k : ℝ) :=
      hBmaxR.trans (mul_le_mul_of_nonneg_left hrpow_le_k (by norm_num))
    have h818 : (818 : ℝ) ≤ (k : ℝ) ^ 10 := by
      calc (818 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hk2R 10
    unfold divBDeg
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    calc 2 * (Bmax : ℝ) * (k : ℝ)
        ≤ 2 * (409 * (k : ℝ)) * (k : ℝ) := by nlinarith
      _ = 818 * (k : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 10 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h818 (by positivity)
      _ = (k : ℝ) ^ 12 := by ring
  · have hBk : (Bmax : ℝ) ≤ 409 * (k : ℝ) :=
      hBmaxR.trans (mul_le_mul_of_nonneg_left hrpow_le_k (by norm_num))
    unfold PhysicalDivision.P0 divL0
    push_cast
    linarith

private lemma one_le_divL0 : 1 ≤ divL0 := by unfold divL0; norm_num
private lemma thousand_le_divL0 : 1000 ≤ divL0 := by unfold divL0; norm_num
private lemma eight_le_divD0 : 8 ≤ divD0 := by unfold divD0; norm_num

lemma eF_bounds_div {k σ : ℕ} {β : ℝ}
    (hk2 : 2 ≤ k)
    (hβ_ge : (PhysicalDivision.Lam divL0 divD0 k) ^ 30 ≤ β)
    (hβ_le : β ≤ 1)
    (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ divSigma0 * k) :
    let eO := PhysicalDivision.etaTol divL0 divD0 k β / (σ : ℝ)
    let eF := PhysicalDivision.deltaTol divL0 divD0 k β / (σ : ℝ)
    0 < eF ∧ eF ≤ eO ∧ 0 < eO ∧ eF < 8 ∧ 8 / eF ≤ (k : ℝ) ^ divBErr := by
  intro eO eF
  set P₀ := PhysicalDivision.P0 divL0 k
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hP₀_ge : (4000 : ℝ) ≤ P₀ := by
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hP₀_pos : 0 < P₀ := by linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ1
  have hσ1R : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ1
  have hΛ_pos : 0 < PhysicalDivision.Lam divL0 divD0 k :=
    (PhysicalDivision.Lam_small thousand_le_divL0 eight_le_divD0 (by omega)).1
  have hΛ_half : PhysicalDivision.Lam divL0 divD0 k ≤ 1 / 2 :=
    (PhysicalDivision.Lam_small thousand_le_divL0 eight_le_divD0 (by omega)).2.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hΛ_pos 30) hβ_ge
  have hη_pos : 0 < PhysicalDivision.etaTol divL0 divD0 k β :=
    PhysicalDivision.pd4_etaTol_pos hβ_pos one_le_divL0
  have hδ_pos : 0 < PhysicalDivision.deltaTol divL0 divD0 k β :=
    mul_pos (pow_pos hΛ_pos 5) hη_pos
  have heO_pos : 0 < eO := div_pos hη_pos hσ_pos
  have heF_pos : 0 < eF := div_pos hδ_pos hσ_pos
  have hΛ5_le1 : (PhysicalDivision.Lam divL0 divD0 k) ^ 5 ≤ 1 :=
    pow_le_one₀ hΛ_pos.le (hΛ_half.trans (by norm_num))
  have heF_le_eO : eF ≤ eO := by
    dsimp [eF, eO]
    unfold PhysicalDivision.deltaTol
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    calc (PhysicalDivision.Lam divL0 divD0 k) ^ 5 * PhysicalDivision.etaTol divL0 divD0 k β
        ≤ 1 * PhysicalDivision.etaTol divL0 divD0 k β :=
          mul_le_mul_of_nonneg_right hΛ5_le1 hη_pos.le
      _ = PhysicalDivision.etaTol divL0 divD0 k β := one_mul _
  have heF_lt8 : eF < 8 := by
    have hγ_le1 : PhysicalDivision.gamma0 divL0 k β ≤ 1 := by
      unfold PhysicalDivision.gamma0
      rw [div_le_one (pow_pos hP₀_pos 3)]
      have : (1 : ℝ) ≤ P₀ ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have hη_le1 : PhysicalDivision.etaTol divL0 divD0 k β ≤ 1 := by
      unfold PhysicalDivision.etaTol
      have : (PhysicalDivision.Lam divL0 divD0 k) ^ 10 ≤ 1 :=
        pow_le_one₀ hΛ_pos.le (hΛ_half.trans (by norm_num))
      nlinarith [pow_nonneg hΛ_pos.le 10,
        (show 0 ≤ PhysicalDivision.gamma0 divL0 k β by unfold PhysicalDivision.gamma0; positivity)]
    have heO_le1 : eO ≤ 1 := by
      dsimp [eO]; rw [div_le_one hσ_pos]; linarith
    linarith
  refine ⟨heF_pos, heF_le_eO, heO_pos, heF_lt8, ?_⟩
  -- Lower-bound `eF` symbolically in terms of `divD0` (avoiding huge literal exponents on `ℝ`)
  have hσ_P₀2 : (σ : ℝ) ≤ P₀ ^ 2 := by
    have h1 : (σ : ℝ) ≤ (divSigma0 : ℝ) * (k : ℝ) := by exact_mod_cast hσ_le
    unfold divSigma0 at h1
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0
    push_cast at h1 ⊢
    nlinarith
  let N₁ : ℕ := divD0 * 5 + (divD0 * 10 + (divD0 * 30 + 3))
  have hδ_lb : P₀⁻¹ ^ N₁ ≤ PhysicalDivision.deltaTol divL0 divD0 k β := by
    unfold PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
    have hLam_eq : PhysicalDivision.Lam divL0 divD0 k = P₀⁻¹ ^ divD0 := rfl
    have hβ_lb : P₀⁻¹ ^ (divD0 * 30) ≤ β := by
      have : (PhysicalDivision.Lam divL0 divD0 k) ^ 30 = P₀⁻¹ ^ (divD0 * 30) := by
        rw [hLam_eq, ← pow_mul]
      exact this ▸ hβ_ge
    rw [hLam_eq, div_eq_mul_inv, ← inv_pow]
    calc P₀⁻¹ ^ N₁
        = (P₀⁻¹ ^ divD0) ^ 5 * ((P₀⁻¹ ^ divD0) ^ 10 * (P₀⁻¹ ^ (divD0 * 30) * P₀⁻¹ ^ 3)) := by
          dsimp [N₁]
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (P₀⁻¹ ^ divD0) ^ 5 * ((P₀⁻¹ ^ divD0) ^ 10 * (β * P₀⁻¹ ^ 3)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hβ_lb (pow_nonneg (inv_nonneg.mpr hP₀_pos.le) 3))
              (pow_nonneg (pow_nonneg (inv_nonneg.mpr hP₀_pos.le) divD0) 10))
            (pow_nonneg (pow_nonneg (inv_nonneg.mpr hP₀_pos.le) divD0) 5)
  have hinv_eF : 8 / eF ≤ 8 * P₀ ^ (2 + N₁) := by
    dsimp [eF]
    rw [div_div_eq_mul_div, div_le_iff₀ hδ_pos]
    have h1 : 8 * (σ : ℝ) ≤ 8 * P₀ ^ 2 := by linarith
    have h2 : P₀ ^ (2 + N₁) * P₀⁻¹ ^ N₁ = P₀ ^ 2 := by
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hP₀_pos.ne', one_pow, mul_one]
    calc 8 * (σ : ℝ) ≤ 8 * P₀ ^ 2 := h1
      _ = 8 * (P₀ ^ (2 + N₁) * P₀⁻¹ ^ N₁) := by rw [h2]
      _ = 8 * P₀ ^ (2 + N₁) * P₀⁻¹ ^ N₁ := by ring
      _ ≤ 8 * P₀ ^ (2 + N₁) * PhysicalDivision.deltaTol divL0 divD0 k β :=
          mul_le_mul_of_nonneg_left hδ_lb (mul_nonneg (by norm_num) (pow_nonneg hP₀_pos.le (2 + N₁)))
  have hP₀_k12 : P₀ ≤ (k : ℝ) ^ 12 := P0_le_k_pow_12 hk2
  have h8_k3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk2R 3
  unfold divBErr
  rw [show (12000000 : ℝ) = ((12000000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 8 / eF
      ≤ 8 * P₀ ^ (2 + N₁) := hinv_eF
    _ ≤ (k : ℝ) ^ 3 * ((k : ℝ) ^ 12) ^ (2 + N₁) :=
        mul_le_mul h8_k3 (pow_le_pow_left₀ hP₀_pos.le hP₀_k12 (2 + N₁))
          (pow_nonneg hP₀_pos.le _) (by positivity)
    _ = (k : ℝ) ^ (3 + 12 * (2 + N₁)) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ (k : ℝ) ^ 12000000 :=
        pow_le_pow_right₀ hk1R (by dsimp [N₁]; unfold divD0; omega)

lemma b3_param_bounds_div {k : ℕ} {β rstar : ℝ}
    (hk2 : 2 ≤ k)
    (hβ_ge : (PhysicalDivision.Lam divL0 divD0 k) ^ 30 ≤ β)
    (hr_ge : ((MeasuredGap.bigN k : ℝ) ^ divDRstar)⁻¹ ≤ rstar) :
    let d := PhysicalDivision.etaTol divL0 divD0 k β / PhysicalDivision.P0 divL0 k ^ (divA0 + 7)
    0 < d / ((k : ℝ) + 1) ∧
    1 / (d / ((k : ℝ) + 1)) ≤ (k : ℝ) ^ divDGamma ∧
    1 / PhysicalDivision.tauK k ≤ (k : ℝ) ^ divDTau ∧
    1 / rstar ≤ (k : ℝ) ^ divDRstarExp := by
  intro d
  set P₀ := PhysicalDivision.P0 divL0 k
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by omega
  have hP₀_ge : (4000 : ℝ) ≤ P₀ := by
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hP₀_pos : 0 < P₀ := by linarith
  have hP₀_k12 : P₀ ≤ (k : ℝ) ^ 12 := P0_le_k_pow_12 hk2
  have hΛ_pos : 0 < PhysicalDivision.Lam divL0 divD0 k :=
    (PhysicalDivision.Lam_small thousand_le_divL0 eight_le_divD0 hk1).1
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hΛ_pos 30) hβ_ge
  have hη_pos : 0 < PhysicalDivision.etaTol divL0 divD0 k β :=
    PhysicalDivision.pd4_etaTol_pos hβ_pos one_le_divL0
  have hd_pos : 0 < d := div_pos hη_pos (pow_pos hP₀_pos _)
  have hd_min_pos : 0 < d / ((k : ℝ) + 1) := div_pos hd_pos (by positivity)
  have h1000k : (1000 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 11 := by
    have h1000 : (1000 : ℝ) ≤ (k : ℝ) ^ 10 :=
      le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 10) (pow_le_pow_left₀ (by norm_num) hk2R 10)
    calc (1000 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 10 * (k : ℝ) :=
          mul_le_mul_of_nonneg_right h1000 (by linarith)
      _ = (k : ℝ) ^ 11 := by ring
  refine ⟨hd_min_pos, ?_, ?_, ?_⟩
  · let N₂ : ℕ := divD0 * 10 + (divD0 * 30 + 3)
    have hη_lb : P₀⁻¹ ^ N₂ ≤ PhysicalDivision.etaTol divL0 divD0 k β := by
      unfold PhysicalDivision.etaTol PhysicalDivision.gamma0
      have hLam_eq : PhysicalDivision.Lam divL0 divD0 k = P₀⁻¹ ^ divD0 := rfl
      have hβ_lb : P₀⁻¹ ^ (divD0 * 30) ≤ β := by
        have : (PhysicalDivision.Lam divL0 divD0 k) ^ 30 = P₀⁻¹ ^ (divD0 * 30) := by
          rw [hLam_eq, ← pow_mul]
        exact this ▸ hβ_ge
      rw [hLam_eq, div_eq_mul_inv, ← inv_pow]
      calc P₀⁻¹ ^ N₂
          = (P₀⁻¹ ^ divD0) ^ 10 * (P₀⁻¹ ^ (divD0 * 30) * P₀⁻¹ ^ 3) := by
            dsimp [N₂]
            rw [← pow_mul, ← pow_add, ← pow_add]
        _ ≤ (P₀⁻¹ ^ divD0) ^ 10 * (β * P₀⁻¹ ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hβ_lb (pow_nonneg (inv_nonneg.mpr hP₀_pos.le) 3))
              (pow_nonneg (pow_nonneg (inv_nonneg.mpr hP₀_pos.le) divD0) 10)
    have hk1_le_P₀ : (k : ℝ) + 1 ≤ P₀ := by
      dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
    have hinv_dmin : 1 / (d / ((k : ℝ) + 1)) ≤ P₀ ^ (33 + N₂) := by
      dsimp [d]
      unfold divA0
      rw [one_div_div, div_div_eq_mul_div, div_le_iff₀ hη_pos]
      have hcancel : P₀ ^ (33 + N₂) * P₀⁻¹ ^ N₂ = P₀ ^ 33 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hP₀_pos.ne', one_pow, mul_one]
      calc ((k : ℝ) + 1) * P₀ ^ (25 + 7)
          ≤ P₀ * P₀ ^ 32 := mul_le_mul hk1_le_P₀ (le_of_eq rfl) (pow_nonneg hP₀_pos.le _) hP₀_pos.le
        _ = P₀ ^ 33 := by ring
        _ = P₀ ^ (33 + N₂) * P₀⁻¹ ^ N₂ := hcancel.symm
        _ ≤ P₀ ^ (33 + N₂) * PhysicalDivision.etaTol divL0 divD0 k β :=
            mul_le_mul_of_nonneg_left hη_lb (pow_nonneg hP₀_pos.le (33 + N₂))
    unfold divDGamma
    calc 1 / (d / ((k : ℝ) + 1))
        ≤ P₀ ^ (33 + N₂) := hinv_dmin
      _ ≤ ((k : ℝ) ^ 12) ^ (33 + N₂) := pow_le_pow_left₀ hP₀_pos.le hP₀_k12 (33 + N₂)
      _ = (k : ℝ) ^ (12 * (33 + N₂)) := by rw [← pow_mul]
      _ ≤ (k : ℝ) ^ 12000000 := pow_le_pow_right₀ hk1R (by dsimp [N₂]; unfold divD0; omega)
  · unfold PhysicalDivision.tauK PhysicalDivision.bigN divDTau
    rw [one_div, inv_pow, inv_inv]
    push_cast
    calc ((1000 : ℝ) * (k : ℝ)) ^ 12
        ≤ ((k : ℝ) ^ 11) ^ 12 := pow_le_pow_left₀ (by positivity) h1000k 12
      _ = (k : ℝ) ^ 132 := by rw [← pow_mul]
  · set bN : ℝ := (MeasuredGap.bigN k : ℝ)
    set A : ℝ := bN ^ divDRstar
    have hbN_pos : 0 < bN := by
      dsimp [bN]; rw [MeasuredGap.bigN_eq]; linarith
    have hA_pos : 0 < A := pow_pos hbN_pos divDRstar
    have hAinv_pos : 0 < A⁻¹ := inv_pos.mpr hA_pos
    have hrstar_pos : 0 < rstar := lt_of_lt_of_le hAinv_pos hr_ge
    have h1 : 1 / rstar ≤ A := by
      rw [one_div, inv_le_comm₀ hrstar_pos hA_pos]
      exact hr_ge
    dsimp [A, bN] at h1
    rw [MeasuredGap.bigN_eq] at h1
    unfold divDRstarExp
    unfold divDRstar at h1 ⊢
    calc 1 / rstar
        ≤ ((1000 : ℝ) * (k : ℝ)) ^ 84 := h1
      _ ≤ ((k : ℝ) ^ 11) ^ 84 := pow_le_pow_left₀ (by positivity) h1000k 84
      _ = (k : ℝ) ^ (11 * 84) := by rw [← pow_mul]

lemma width_bound_div {k σ Bmax ordB_len p : ℕ} {β : ℝ}
    (hk2 : 2 ≤ k) (hβ_pos : 0 < β)
    (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ divSigma0 * k)
    (hBmax_P₀ : (Bmax : ℝ) ≤ PhysicalDivision.P0 divL0 k)
    (hord_le : ordB_len ≤ 2 * k) (hp_le : p ≤ k) :
    let thr : ℕ := ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊
    let W : ℕ := (ordB_len + 2 * p + thr + 1) *
      concreteStepRoundEnds divBDeg divBErr Bmax (thr + k)
    let Nglob : ℕ := (divL0 * (k + 2)) ^ 10 + (k + 2) * W
    let η : ℝ := PhysicalDivision.etaTol divL0 divD0 k β
    let eO : ℝ := η / (σ : ℝ)
    η / PhysicalDivision.P0 divL0 k ^ divA0 ≤ 3 * eO / (8 * (k : ℝ) * (Nglob : ℝ)) := by
  intro thr W Nglob η eO
  set P₀ := PhysicalDivision.P0 divL0 k
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hP₀_ge : (4000 : ℝ) ≤ P₀ := by
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hP₀_pos : 0 < P₀ := by linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ1
  have hη_pos : 0 < η := PhysicalDivision.pd4_etaTol_pos hβ_pos one_le_divL0
  -- Bound `logFreeBoundaryConstant (1 / 20) 12 12000000 ≤ P₀ ^ 3`
  have hC3_le : (logFreeBoundaryConstant (1 / 20) divBDeg divBErr : ℝ) ≤ P₀ ^ 3 := by
    unfold logFreeBoundaryConstant logFreeBlockCount divBDeg divBErr
    have hval : (16 : ℝ) * (3 + max (12 : ℝ) 0 + max (12000000 : ℝ) 0) / (1 / 20) = 3840004800 := by
      norm_num
    push_cast
    rw [hval]
    have hceil_eq : (⌈(3840004800 : ℝ)⌉₊ : ℝ) ≤ (3840004800 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by norm_num)).le
    have h4000 : (3840004800 : ℝ) + 1 ≤ (4000 : ℝ) ^ 3 := by norm_num
    have hP3 : (4000 : ℝ) ^ 3 ≤ P₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hP₀_ge 3
    linarith
  have hthr_le_k : (thr : ℝ) ≤ (k : ℝ) := by
    have h95 : (k : ℝ) ^ (0.95 : ℝ) ≤ (k : ℝ) := by
      calc (k : ℝ) ^ (0.95 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have hnat : thr ≤ k := Nat.ceil_le.mpr h95
    exact_mod_cast hnat
  have hthrk_P₀ : (thr : ℝ) + (k : ℝ) ≤ P₀ := by
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hord_P₀ : ((ordB_len + 2 * p + thr + 1 : ℕ) : ℝ) ≤ P₀ := by
    have ho : (ordB_len : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hord_le
    have hp : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp_le
    push_cast; dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hk2_P₀ : ((k + 2 : ℕ) : ℝ) ≤ P₀ := by
    push_cast; dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hends_le : (concreteStepRoundEnds divBDeg divBErr Bmax (thr + k) : ℝ) ≤ 2 * P₀ ^ 5 := by
    unfold concreteStepRoundEnds
    push_cast
    calc (logFreeBoundaryConstant (1 / 20) divBDeg divBErr : ℝ) *
            ((Bmax : ℝ) * ((thr : ℝ) + (k : ℝ)) * 2)
        = 2 * ((logFreeBoundaryConstant (1 / 20) divBDeg divBErr : ℝ) *
            ((Bmax : ℝ) * ((thr : ℝ) + (k : ℝ)))) := by ring
      _ ≤ 2 * (P₀ ^ 3 * (P₀ * P₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hC3_le
            (mul_le_mul hBmax_P₀ hthrk_P₀ (by positivity) hP₀_pos.le)
            (by positivity) (by positivity)
      _ = 2 * P₀ ^ 5 := by ring
  have hkW_le : (((k + 2) * W : ℕ) : ℝ) ≤ 2 * P₀ ^ 7 := by
    dsimp [W]
    push_cast
    calc ((k : ℝ) + 2) *
            (((ordB_len : ℝ) + 2 * (p : ℝ) + (thr : ℝ) + 1) *
              (concreteStepRoundEnds divBDeg divBErr Bmax (thr + k) : ℝ))
        = ((k + 2 : ℕ) : ℝ) *
            (((ordB_len + 2 * p + thr + 1 : ℕ) : ℝ) *
              (concreteStepRoundEnds divBDeg divBErr Bmax (thr + k) : ℝ)) := by
          push_cast; ring
      _ ≤ P₀ * (P₀ * (2 * P₀ ^ 5)) := by
          refine mul_le_mul hk2_P₀
            (mul_le_mul hord_P₀ hends_le (by positivity) hP₀_pos.le)
            (by positivity) hP₀_pos.le
      _ = 2 * P₀ ^ 7 := by ring
  have hNglob_le : (Nglob : ℝ) ≤ 3 * P₀ ^ 10 := by
    have hP10_eq : (((divL0 * (k + 2)) ^ 10 : ℕ) : ℝ) = P₀ ^ 10 := by
      dsimp [P₀]; unfold PhysicalDivision.P0; push_cast; rfl
    have h7_10 : P₀ ^ 7 ≤ P₀ ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
    have hsplit : (Nglob : ℝ) = (((divL0 * (k + 2)) ^ 10 : ℕ) : ℝ) + (((k + 2) * W : ℕ) : ℝ) := by
      dsimp [Nglob]; push_cast; rfl
    rw [hsplit, hP10_eq]
    linarith
  have h8k_P₀ : 8 * (k : ℝ) ≤ P₀ := by
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hσ_P₀2 : (σ : ℝ) ≤ P₀ ^ 2 := by
    have h1 : (σ : ℝ) ≤ (divSigma0 : ℝ) * (k : ℝ) := by exact_mod_cast hσ_le
    unfold divSigma0 at h1
    dsimp [P₀]; unfold PhysicalDivision.P0 divL0
    push_cast at h1 ⊢; nlinarith
  have hNglob_pos : (0 : ℝ) < (Nglob : ℝ) := by
    have : 1 ≤ (divL0 * (k + 2)) ^ 10 := Nat.one_le_pow 10 _ (by unfold divL0; omega)
    have h1 : 1 ≤ Nglob := le_trans this (Nat.le_add_right _ _)
    exact_mod_cast h1
  dsimp [eO]
  rw [mul_div_assoc', div_div, div_le_div_iff₀ (pow_pos hP₀_pos divA0) (by positivity)]
  have hmain : (σ : ℝ) * (8 * (k : ℝ) * (Nglob : ℝ)) ≤ 3 * P₀ ^ divA0 := by
    unfold divA0
    calc (σ : ℝ) * (8 * (k : ℝ) * (Nglob : ℝ))
        = 8 * (k : ℝ) * (Nglob : ℝ) * (σ : ℝ) := by ring
      _ ≤ P₀ * (3 * P₀ ^ 10) * P₀ ^ 2 := by
          refine mul_le_mul
            (mul_le_mul h8k_P₀ hNglob_le (by positivity) hP₀_pos.le)
            hσ_P₀2 (by positivity) (by positivity)
      _ = 3 * P₀ ^ 13 := by ring
      _ ≤ 3 * P₀ ^ 25 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by norm_num)
  nlinarith

lemma shortfall_le_tauK_div {k : ℕ} (hk1 : 1 ≤ k) :
    2 * (9 * (k : ℝ) + 6) * (PhysicalDivision.Lam divL0 divD0 k) ^ 10 ≤
      PhysicalDivision.tauK k := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  set u := (PhysicalDivision.P0 divL0 k)⁻¹
  have hP₀_ge : 1000 * ((k : ℝ) + 2) ≤ PhysicalDivision.P0 divL0 k := by
    unfold PhysicalDivision.P0 divL0; push_cast; linarith
  have hP₀_pos : 0 < PhysicalDivision.P0 divL0 k := by linarith
  have hu_pos : 0 < u := inv_pos.mpr hP₀_pos
  have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu_le_v : u ≤ ((PhysicalDivision.bigN k : ℕ) : ℝ)⁻¹ := by
    refine inv_anti₀ (by unfold PhysicalDivision.bigN; positivity) ?_
    unfold PhysicalDivision.bigN
    push_cast
    linarith
  have hKu : (k : ℝ) * u ≤ 1 / 1000 := by
    have : (k : ℝ) * 1000 ≤ PhysicalDivision.P0 divL0 k := by linarith
    dsimp [u]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hP₀_pos (by norm_num)]
    linarith
  have hu_small : u ≤ 1 / 3000 := by
    dsimp [u]
    rw [inv_le_comm₀ hP₀_pos (by norm_num)]
    linarith
  have hLam_le : (PhysicalDivision.Lam divL0 divD0 k) ^ 10 ≤ u ^ 13 := by
    have heq : PhysicalDivision.Lam divL0 divD0 k = u ^ divD0 := rfl
    rw [heq, ← pow_mul]
    exact pow_le_pow_of_le_one hu_pos.le hu_le1 (by unfold divD0; omega)
  have hcoef : 2 * (9 * (k : ℝ) + 6) * u ≤ 1 := by
    have hlin : 2 * (9 * (k : ℝ) + 6) * u = 18 * ((k : ℝ) * u) + 12 * u := by ring
    linarith
  calc 2 * (9 * (k : ℝ) + 6) * (PhysicalDivision.Lam divL0 divD0 k) ^ 10
      ≤ 2 * (9 * (k : ℝ) + 6) * u ^ 13 := mul_le_mul_of_nonneg_left hLam_le (by positivity)
    _ = (2 * (9 * (k : ℝ) + 6) * u) * u ^ 12 := by ring
    _ ≤ 1 * u ^ 12 := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hu_pos.le 12)
    _ = u ^ 12 := one_mul _
    _ ≤ (((PhysicalDivision.bigN k : ℕ) : ℝ)⁻¹) ^ 12 := pow_le_pow_left₀ hu_pos.le hu_le_v 12
    _ = PhysicalDivision.tauK k := rfl

lemma small_pop_cost_bound_16 {k σ Bmax ordB_len : ℕ} {β : ℝ}
    (hk2 : 2 ≤ k) (hk_lt : k < divCutoffK0)
    (hβ_ge : (PhysicalDivision.Lam divL0 divD0 k) ^ 30 ≤ β)
    (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ divSigma0 * k)
    (hBmax : Bmax ≤ 500) (hord : ordB_len ≤ 2 * k) :
    let eF := PhysicalDivision.deltaTol divL0 divD0 k β / (σ : ℝ)
    (ordB_len + divCutoffK0 + 1) *
      (concreteGeneralRoundCost eF k Bmax (2 * divCutoffK0) +
        divCutoffK0 * concreteGeneralRoundEnds eF k Bmax (2 * divCutoffK0)) ≤
      divSmallPopBudget := by
  intro eF
  have hk15 : k ≤ 15 := by unfold divCutoffK0 at hk_lt; omega
  have hord32 : ordB_len ≤ 32 := by omega
  have hP_mono : PhysicalDivision.P0 divL0 k ≤ PhysicalDivision.P0 divL0 15 := by
    unfold PhysicalDivision.P0 divL0
    have : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    push_cast
    linarith
  have hP_pos : 0 < PhysicalDivision.P0 divL0 k := by
    unfold PhysicalDivision.P0 divL0; positivity
  have hLam_ge : PhysicalDivision.Lam divL0 divD0 15 ≤ PhysicalDivision.Lam divL0 divD0 k := by
    unfold PhysicalDivision.Lam
    have hP15_pos : 0 < PhysicalDivision.P0 divL0 15 := lt_of_lt_of_le hP_pos hP_mono
    exact pow_le_pow_left₀ (inv_nonneg.mpr hP15_pos.le) (inv_anti₀ hP_pos hP_mono) divD0
  have hLam_pos15 : 0 < PhysicalDivision.Lam divL0 divD0 15 :=
    (PhysicalDivision.Lam_small thousand_le_divL0 eight_le_divD0 (by norm_num)).1
  have hβ_ge15 : (PhysicalDivision.Lam divL0 divD0 15) ^ 30 ≤ β :=
    (pow_le_pow_left₀ hLam_pos15.le hLam_ge 30).trans hβ_ge
  have hδ_ge15 : PhysicalDivision.deltaTol divL0 divD0 15
      ((PhysicalDivision.Lam divL0 divD0 15) ^ 30) ≤
      PhysicalDivision.deltaTol divL0 divD0 k β := by
    have hP15_pos : 0 < PhysicalDivision.P0 divL0 15 := lt_of_lt_of_le hP_pos hP_mono
    unfold PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul (pow_le_pow_left₀ hLam_pos15.le hLam_ge 5)
      (mul_le_mul (pow_le_pow_left₀ hLam_pos15.le hLam_ge 10)
        (mul_le_mul hβ_ge15
          (inv_anti₀ (pow_pos hP_pos 3) (pow_le_pow_left₀ hP_pos.le hP_mono 3))
          (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3)) (lt_of_lt_of_le (pow_pos hLam_pos15 30) hβ_ge15).le)
        (mul_nonneg (pow_nonneg hLam_pos15.le 30) (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3)))
        (pow_nonneg (hLam_pos15.le.trans hLam_ge) 10))
      (mul_nonneg (pow_nonneg hLam_pos15.le 10)
        (mul_nonneg (pow_nonneg hLam_pos15.le 30) (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3))))
      (pow_nonneg (hLam_pos15.le.trans hLam_ge) 5)
  have hσ_le15 : (σ : ℝ) ≤ ((divSigma0 * 15 : ℕ) : ℝ) := by
    have : σ ≤ divSigma0 * 15 := hσ_le.trans (Nat.mul_le_mul_left divSigma0 hk15)
    exact_mod_cast this
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ1
  have heF_floor_pos : 0 < divSmallEFFloor := by
    unfold divSmallEFFloor
    refine div_pos ?_ (by unfold divSigma0; positivity)
    exact mul_pos (pow_pos hLam_pos15 5)
      (PhysicalDivision.pd4_etaTol_pos (pow_pos hLam_pos15 30) one_le_divL0)
  have heF_ge : divSmallEFFloor ≤ eF := by
    unfold divSmallEFFloor
    dsimp [eF]
    have hδ15_pos : 0 < PhysicalDivision.deltaTol divL0 divD0 15
        ((PhysicalDivision.Lam divL0 divD0 15) ^ 30) :=
      mul_pos (pow_pos hLam_pos15 5)
        (PhysicalDivision.pd4_etaTol_pos (pow_pos hLam_pos15 30) one_le_divL0)
    exact div_le_div₀ (hδ15_pos.le.trans hδ_ge15) hδ_ge15 hσ_pos hσ_le15
  -- Monotonicity of `concreteGeneralRoundCost` and `concreteGeneralRoundEnds` in `(k, B, 1/eF)`
  have hD_le : Bmax * (2 * divCutoffK0) * 2 ≤ 500 * (2 * divCutoffK0) * 2 :=
    Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ hBmax)
  have harg_le :
      2 * (k : ℝ) * ((Bmax * (2 * divCutoffK0) * 2 : ℕ) : ℝ) / (eF / 8) ≤
        2 * (15 : ℝ) * ((500 * (2 * divCutoffK0) * 2 : ℕ) : ℝ) / (divSmallEFFloor / 8) := by
    have hkR : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    have hDR : ((Bmax * (2 * divCutoffK0) * 2 : ℕ) : ℝ) ≤
        ((500 * (2 * divCutoffK0) * 2 : ℕ) : ℝ) := Nat.cast_le.mpr hD_le
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    exact mul_le_mul (by linarith) hDR (by positivity) (by positivity)
  have hlog_le :
      Real.log (max 1 (2 * (k : ℝ) * ((Bmax * (2 * divCutoffK0) * 2 : ℕ) : ℝ) / (eF / 8))) ≤
        Real.log (max 1 (2 * (15 : ℝ) * ((500 * (2 * divCutoffK0) * 2 : ℕ) : ℝ) /
          (divSmallEFFloor / 8))) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le_max le_rfl harg_le)
  have hcost_le :
      concreteGeneralRoundCost eF k Bmax (2 * divCutoffK0) ≤
        concreteGeneralRoundCost divSmallEFFloor 15 500 (2 * divCutoffK0) := by
    unfold concreteGeneralRoundCost
    dsimp only
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left generalMomentConstant hk15) hD_le)
      (Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1)
  have hends_le :
      concreteGeneralRoundEnds eF k Bmax (2 * divCutoffK0) ≤
        concreteGeneralRoundEnds divSmallEFFloor 15 500 (2 * divCutoffK0) := by
    unfold concreteGeneralRoundEnds
    dsimp only
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left 4 hD_le)
      (Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1)
  unfold divSmallPopBudget
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right hord32 _) 1)
    (Nat.add_le_add hcost_le (Nat.mul_le_mul_left divCutoffK0 hends_le))

/-! ### 4.2 Logical-Atom Coalescing, Endpoint Accounting, and Recorded Child-Bank Evaluation -/

private lemma specDep_of_specN {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → ℕ → Prop} {t : RWTree n α} (hs : PhysicalDivision.SpecN V post t) :
    SpecDep V post t := by
  induction hs with
  | pure hp => exact .pure hp
  | eval ha0 hab hb1 _ ih => exact .eval ha0 hab hb1 ih
  | cut ha0 ha1 ht0 ht1 _ ih => exact .cut ha0 ha1 ht0 ht1 ih

lemma H_levels_bound_div {k : ℕ} (hk2 : 2 ≤ k) :
    2 * H_levels k + 4 ≤ 100 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ ∧
    (k < divCutoffK0 → 5 + (2 * H_levels k + 4) + 4 ≤ 500) := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (- ((1 : ℝ) / 2)) := by
    have := Real.add_one_le_exp (- ((1 : ℝ) / 2))
    linarith
  rw [Real.exp_neg] at h1
  have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hp := Real.exp_pos ((1 : ℝ) / 2)
    have hm := mul_le_mul_of_nonneg_right h1 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hm
    linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = (Real.exp ((1 : ℝ) / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    calc (Real.exp ((1 : ℝ) / 2)) ^ 2
        ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
      _ = 4 := by norm_num
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1
  have hlog128 : (1 : ℝ) ≤ Real.log 128 :=
    hlog4.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hlog2k_ge1 : (1 : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := lt_of_lt_of_le zero_lt_one hlog2k_ge1
  have hrpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := by
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hceil_ge1 : 1 ≤ ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ :=
    Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hrpow_ge1)
  have h2_rpow : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hlog2k_le : Real.log (2 * (k : ℝ)) ≤ 40 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have hl := log_le_rpow_div (by positivity : (0 : ℝ) < 2 * (k : ℝ))
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)
    have hmul : (2 * (k : ℝ)) ^ ((1 : ℝ) / 20) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [Real.mul_rpow (by norm_num) hkpos.le]
      exact mul_le_mul_of_nonneg_right h2_rpow (by positivity)
    linarith
  have hloglog_le :
      Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 ≤
        ((40 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℕ) : ℝ) := by
    have hll : Real.log (Real.log (2 * (k : ℝ))) ≤ Real.log (2 * (k : ℝ)) := by
      have := Real.log_le_sub_one_of_pos hlog2k_pos
      linarith
    have h40 : Real.log (2 * (k : ℝ)) ≤ ((40 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℕ) : ℝ) := by
      push_cast
      exact hlog2k_le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
    rcases le_or_gt (Real.log (Real.log (2 * (k : ℝ)))) 0 with hle0 | hgt0
    · exact (div_nonpos_of_nonpos_of_nonneg hle0 (by linarith)).trans (Nat.cast_nonneg _)
    · exact (div_le_self hgt0.le hlog128).trans (hll.trans h40)
  have hH_le : H_levels k ≤ 40 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ := by
    unfold H_levels
    exact max_le (by omega) (Nat.ceil_le.mpr hloglog_le)
  refine ⟨by omega, fun hk_lt => ?_⟩
  have hk_le16 : (k : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by
    have hk16 : k ≤ 16 := by unfold divCutoffK0 at hk_lt; omega
    have h16 : (k : ℝ) ≤ 16 := by exact_mod_cast hk16
    have h2_20 : (16 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact h16.trans h2_20
  have hrpow_le2 : (k : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 := by
    calc (k : ℝ) ^ ((1 : ℝ) / 20)
        ≤ ((2 : ℝ) ^ (20 : ℝ)) ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow hkpos.le hk_le16 (by norm_num)
      _ = (2 : ℝ) ^ ((20 : ℝ) * ((1 : ℝ) / 20)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = 2 := by norm_num
  have hceil_le2 : ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ ≤ 2 :=
    Nat.ceil_le.mpr (by exact_mod_cast hrpow_le2)
  omega

/-- Pure syntactic path-length leaf predicate on `RWTree`. -/
private def treeLeaves {n : ℕ} {α : Type} (P : α → ℕ → Prop) : RWTree n α → Prop
  | .pure x => P x 0
  | .eval _ _ _ next => ∀ r, treeLeaves (fun x m => P x (m + 1)) (next r)
  | .cut _ _ _ next => ∀ b, treeLeaves (fun x m => P x (m + 1)) (next b)

private lemma treeLeaves_mono {n : ℕ} {α : Type} {P Q : α → ℕ → Prop}
    {t : RWTree n α} (ht : treeLeaves P t) (himp : ∀ x m, P x m → Q x m) :
    treeLeaves Q t := by
  induction t generalizing P Q with
  | pure x => exact himp x 0 ht
  | eval _ _ _ _ ih => intro r; exact ih r (ht r) fun x m h => himp x (m + 1) h
  | cut _ _ _ _ ih => intro b; exact ih b (ht b) fun x m h => himp x (m + 1) h

private lemma treeLeaves_any {n : ℕ} {α : Type} (t : RWTree n α) :
    treeLeaves (fun _ _ => True) t := by
  induction t with
  | pure _ => trivial
  | eval _ _ _ _ ih => intro r; exact treeLeaves_mono (ih r) fun _ _ _ => trivial
  | cut _ _ _ _ ih => intro b; exact treeLeaves_mono (ih b) fun _ _ _ => trivial

private lemma treeLeaves_bind {n : ℕ} {α β : Type}
    {P₁ : α → ℕ → Prop} {P₂ : β → ℕ → Prop}
    {t₁ : RWTree n α} {t₂ : α → RWTree n β}
    (h₁ : treeLeaves P₁ t₁)
    (h₂ : ∀ x m₁, P₁ x m₁ → treeLeaves (fun y m₂ => P₂ y (m₁ + m₂)) (t₂ x)) :
    treeLeaves P₂ (t₁.bind t₂) := by
  induction t₁ generalizing P₁ P₂ with
  | pure x =>
      exact treeLeaves_mono (h₂ x 0 h₁) fun y m₂ h => by simpa using h
  | eval _ _ _ _ ih =>
      intro r
      refine ih r (h₁ r) fun x m₁ hx => ?_
      exact treeLeaves_mono (h₂ x (m₁ + 1) hx) fun y m₂ h => by
        rwa [show m₁ + 1 + m₂ = m₁ + m₂ + 1 by omega] at h
  | cut _ _ _ _ ih =>
      intro b
      refine ih b (h₁ b) fun x m₁ hx => ?_
      exact treeLeaves_mono (h₂ x (m₁ + 1) hx) fun y m₂ h => by
        rwa [show m₁ + 1 + m₂ = m₁ + m₂ + 1 by omega] at h

private lemma specN_and_treeLeaves {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post P : α → ℕ → Prop} {t : RWTree n α}
    (hs : PhysicalDivision.SpecN V post t) (hp : treeLeaves P t) :
    PhysicalDivision.SpecN V (fun x m => post x m ∧ P x m) t := by
  induction hs generalizing P with
  | pure h0 => exact .pure ⟨h0, hp⟩
  | eval ha hab hb _ ih => exact .eval ha hab hb (ih (hp _))
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hp b)

private lemma readList_treeLeaves {k : ℕ} (a b : ℝ) :
    ∀ (is : List (Fin k)),
      treeLeaves (fun _ m => m = is.length) (PhysicalDivision.readList a b is)
  | [] => rfl
  | i :: is => by
      dsimp only [PhysicalDivision.readList]
      intro r
      refine treeLeaves_bind (readList_treeLeaves a b is) fun f m₁ hm₁ => ?_
      dsimp only [treeLeaves, List.length_cons]
      omega

private lemma pieceListEnds_nil {Color : Type} :
    pieceListEnds ([] : List (PhysicalDivision.Piece Color)) = ∅ := by
  simp [pieceListEnds]

private lemma pieceListEnds_cons {Color : Type} (p : PhysicalDivision.Piece Color)
    (L : List (PhysicalDivision.Piece Color)) :
    pieceListEnds (p :: L) = {p.lo, p.hi} ∪ pieceListEnds L := by
  ext x
  simp only [pieceListEnds, List.map_cons, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma pieceListEnds_append {Color : Type}
    (L₁ L₂ : List (PhysicalDivision.Piece Color)) :
    pieceListEnds (L₁ ++ L₂) = pieceListEnds L₁ ∪ pieceListEnds L₂ := by
  ext x
  simp only [pieceListEnds, List.map_append, List.toFinset_append, Finset.mem_union]
  tauto

private lemma pieceListEnds_grantRec {k : ℕ} {Color : Type}
    (c : Color) (pick : ℝ → Bool) (L : List (PhysicalDivision.RPiece k Color)) :
    pieceListEnds (PhysicalDivision.geo (PhysicalDivision.grantRec c pick L)) =
      pieceListEnds (PhysicalDivision.geo L) := by
  ext x
  simp [pieceListEnds, PhysicalDivision.geo, PhysicalDivision.grantRec, PhysicalDivision.grantPiece]

private lemma pieceListEnds_resetChart {k : ℕ} {Color : Type}
    (L : List (PhysicalDivision.RPiece k Color)) :
    pieceListEnds (PhysicalDivision.geo (PhysicalDivision.resetChart L)) =
      pieceListEnds (PhysicalDivision.geo L) := by
  rw [PhysicalDivision.geo_resetChart]
  ext x; simp [pieceListEnds]

private lemma splitRec_treeLeaves_ends {k : ℕ} {Color : Type} (x : ℝ)
    (s : PhysicalDivision.RPiece k Color) :
    treeLeaves
      (fun A m => ∃ nb : Finset ℝ,
        pieceListEnds (PhysicalDivision.geo A) ⊆ pieceListEnds [s.1] ∪ nb ∧
        k * nb.card ≤ m)
      (PhysicalDivision.splitRec x s) := by
  unfold PhysicalDivision.splitRec
  split_ifs with h
  · refine treeLeaves_bind (readList_treeLeaves s.1.lo x (List.finRange k)) fun r m₁ hm₁ => ?_
    dsimp only [treeLeaves]
    refine ⟨{x}, ?_, ?_⟩
    · intro z hz
      simp only [PhysicalDivision.geo, List.map_cons, List.map_nil, pieceListEnds_cons,
        pieceListEnds_nil, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢
      tauto
    · rw [Finset.card_singleton, mul_one, hm₁, List.length_finRange]
      omega
  · dsimp only [treeLeaves]
    exact ⟨∅, by simp [PhysicalDivision.geo], Nat.zero_le _⟩

private lemma cutRec_treeLeaves_ends {k : ℕ} {Color : Type} (x : ℝ) :
    ∀ (L : List (PhysicalDivision.RPiece k Color)),
      treeLeaves
        (fun A m => ∃ nb : Finset ℝ,
          pieceListEnds (PhysicalDivision.geo A) ⊆ pieceListEnds (PhysicalDivision.geo L) ∪ nb ∧
          k * nb.card ≤ m)
        (PhysicalDivision.cutRec x L)
  | [] => ⟨∅, by simp [pieceListEnds, PhysicalDivision.geo], Nat.zero_le _⟩
  | s :: L => by
      dsimp only [PhysicalDivision.cutRec]
      refine treeLeaves_bind (splitRec_treeLeaves_ends x s) fun A m₁ ⟨nb₁, hsub₁, hm₁⟩ => ?_
      refine treeLeaves_bind (cutRec_treeLeaves_ends x L) fun B m₂ ⟨nb₂, hsub₂, hm₂⟩ => ?_
      dsimp only [treeLeaves]
      refine ⟨nb₁ ∪ nb₂, ?_, ?_⟩
      · simp only [PhysicalDivision.geo_append, pieceListEnds_append, PhysicalDivision.geo_cons,
          pieceListEnds_cons]
        have hs1 : pieceListEnds [s.1] = {s.1.lo, s.1.hi} := by
          rw [pieceListEnds_cons, pieceListEnds_nil, Finset.union_empty]
        rw [hs1] at hsub₁
        intro z hz
        rcases Finset.mem_union.mp hz with hzA | hzB
        · rcases Finset.mem_union.mp (hsub₁ hzA) with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.mp (hsub₂ hzB) with h0 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h0)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      · have hcu : (nb₁ ∪ nb₂).card ≤ nb₁.card + nb₂.card := Finset.card_union_le _ _
        have hmu : k * (nb₁ ∪ nb₂).card ≤ k * nb₁.card + k * nb₂.card := by
          calc k * (nb₁ ∪ nb₂).card ≤ k * (nb₁.card + nb₂.card) := Nat.mul_le_mul_left k hcu
            _ = k * nb₁.card + k * nb₂.card := Nat.mul_add _ _ _
        omega

private lemma refineRec_treeLeaves_ends {k : ℕ} {Color : Type} :
    ∀ (L : List (PhysicalDivision.RPiece k Color)) (cuts : List ℝ),
      treeLeaves
        (fun A m => ∃ nb : Finset ℝ,
          pieceListEnds (PhysicalDivision.geo A) ⊆ pieceListEnds (PhysicalDivision.geo L) ∪ nb ∧
          k * nb.card ≤ m)
        (PhysicalDivision.refineRec L cuts)
  | L, [] => ⟨∅, by simp, Nat.zero_le _⟩
  | L, x :: xs => by
      dsimp only [PhysicalDivision.refineRec]
      refine treeLeaves_bind (cutRec_treeLeaves_ends x L) fun L' m₁ ⟨nb₁, hsub₁, hm₁⟩ => ?_
      refine treeLeaves_mono (refineRec_treeLeaves_ends L' xs) fun A m₂ ⟨nb₂, hsub₂, hm₂⟩ => ?_
      refine ⟨nb₁ ∪ nb₂, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_union.mp (hsub₂ hz) with h0 | h2
        · rcases Finset.mem_union.mp (hsub₁ h0) with h00 | h1
          · exact Finset.mem_union_left _ h00
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      · have hcu : (nb₁ ∪ nb₂).card ≤ nb₁.card + nb₂.card := Finset.card_union_le _ _
        have hmu : k * (nb₁ ∪ nb₂).card ≤ k * nb₁.card + k * nb₂.card := by
          calc k * (nb₁ ∪ nb₂).card ≤ k * (nb₁.card + nb₂.card) := Nat.mul_le_mul_left k hcu
            _ = k * nb₁.card + k * nb₂.card := Nat.mul_add _ _ _
        omega

private def b1ResultChart {k : ℕ} {Color : Type} :
    PhysicalDivision.B1Result k Color → List (PhysicalDivision.RPiece k Color)
  | .done st => st.chart
  | .stopThr st => st.chart
  | .stopBud st => st.chart
  | .fuelOut st => st.chart

private lemma failStep_chart {k : ℕ} {Color : Type}
    (P : PhysicalDivision.B1Params k Color) (bs : List (ℝ → ℝ)) (p : ℝ → ℝ)
    (pick : ℝ → Bool) (L : List (PhysicalDivision.RPiece k Color))
    (st : PhysicalDivision.B1State k Color) :
    (PhysicalDivision.failStep P bs p pick L st).chart = L := by
  unfold PhysicalDivision.failStep
  split_ifs <;> rfl

private lemma b1Loop_treeLeaves_ends {k : ℕ} {Color : Type}
    (P : PhysicalDivision.B1Params k Color)
    (oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut)
    (sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.B1State k Color),
      treeLeaves
        (fun res m => ∃ nb : Finset ℝ,
          pieceListEnds (PhysicalDivision.geo (b1ResultChart res)) ⊆
            pieceListEnds (PhysicalDivision.geo st.chart) ∪ nb ∧
          k * nb.card ≤ m)
        (PhysicalDivision.b1Loop P oracle sel fuel st)
  | 0, st => ⟨∅, by simp [b1ResultChart], Nat.zero_le _⟩
  | fuel + 1, st => by
      dsimp only [PhysicalDivision.b1Loop]
      cases hw : st.waiting with
      | nil =>
          dsimp only [PhysicalDivision.b1Body, treeLeaves]
          exact ⟨∅, by simp [b1ResultChart], Nat.zero_le _⟩
      | cons c tail =>
          cases tail with
          | nil =>
              dsimp only [PhysicalDivision.b1Body, treeLeaves, b1ResultChart]
              exact ⟨∅, by simp [pieceListEnds_grantRec], Nat.zero_le _⟩
          | cons c' rest =>
              dsimp only [PhysicalDivision.b1Body]
              split_ifs with h1 h2
              · exact ⟨∅, by simp [b1ResultChart], Nat.zero_le _⟩
              · exact ⟨∅, by simp [b1ResultChart], Nat.zero_le _⟩
              · refine treeLeaves_bind (treeLeaves_any _) fun out m₀ _ => ?_
                refine treeLeaves_bind (refineRec_treeLeaves_ends st.chart out.cuts)
                  fun L m₁ ⟨nb₁, hsub₁, hm₁⟩ => ?_
                split_ifs with hpass
                · refine treeLeaves_mono
                    (b1Loop_treeLeaves_ends P oracle sel fuel
                      { st with chart := PhysicalDivision.grantRec c out.pick L,
                                waiting := c' :: rest })
                    fun res m₂ ⟨nb₂, hsub₂, hm₂⟩ => ?_
                  dsimp only at hsub₂
                  rw [pieceListEnds_grantRec] at hsub₂
                  refine ⟨nb₁ ∪ nb₂, ?_, ?_⟩
                  · intro z hz
                    rcases Finset.mem_union.mp (hsub₂ hz) with h0 | h2'
                    · rcases Finset.mem_union.mp (hsub₁ h0) with h00 | h1'
                      · exact Finset.mem_union_left _ h00
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1')
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2')
                  · have hcu : (nb₁ ∪ nb₂).card ≤ nb₁.card + nb₂.card := Finset.card_union_le _ _
                    have hmu : k * (nb₁ ∪ nb₂).card ≤ k * nb₁.card + k * nb₂.card := by
                      calc k * (nb₁ ∪ nb₂).card ≤ k * (nb₁.card + nb₂.card) :=
                            Nat.mul_le_mul_left k hcu
                        _ = k * nb₁.card + k * nb₂.card := Nat.mul_add _ _ _
                    omega
                · refine treeLeaves_mono
                    (b1Loop_treeLeaves_ends P oracle sel fuel
                      (PhysicalDivision.failStep P (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
                        (P.target (c :: c' :: rest) c) out.pick L st))
                    fun res m₂ ⟨nb₂, hsub₂, hm₂⟩ => ?_
                  rw [failStep_chart] at hsub₂
                  refine ⟨nb₁ ∪ nb₂, ?_, ?_⟩
                  · intro z hz
                    rcases Finset.mem_union.mp (hsub₂ hz) with h0 | h2'
                    · rcases Finset.mem_union.mp (hsub₁ h0) with h00 | h1'
                      · exact Finset.mem_union_left _ h00
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1')
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2')
                  · have hcu : (nb₁ ∪ nb₂).card ≤ nb₁.card + nb₂.card := Finset.card_union_le _ _
                    have hmu : k * (nb₁ ∪ nb₂).card ≤ k * nb₁.card + k * nb₂.card := by
                      calc k * (nb₁ ∪ nb₂).card ≤ k * (nb₁.card + nb₂.card) :=
                            Nat.mul_le_mul_left k hcu
                        _ = k * nb₁.card + k * nb₂.card := Nat.mul_add _ _ _
                    omega

private lemma divLoop_treeLeaves_ends {k : ℕ} {Base Out : Type} [DecidableEq Base]
    (D : PhysicalDivision.DivData k Base)
    (oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut)
    (sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ))
    (b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)),
      treeLeaves
        (fun out m =>
          match out with
          | .rounded _ s1 =>
              ∃ nb : Finset ℝ,
                pieceListEnds (PhysicalDivision.geo s1.chart) ⊆
                  pieceListEnds (PhysicalDivision.geo st.chart) ∪ nb ∧
                k * nb.card ≤ m
          | .measured _ _ inp _ =>
              ∃ nb : Finset ℝ,
                pieceListEnds (PhysicalDivision.geo inp.chart) ⊆
                  pieceListEnds (PhysicalDivision.geo st.chart) ∪ nb ∧
                k * nb.card ≤ m
          | .fuelOut => True)
        (PhysicalDivision.divLoop D oracle sel b3 fuel st)
  | 0, _ => trivial
  | fuel + 1, st => by
      dsimp only [PhysicalDivision.divLoop]
      refine treeLeaves_bind
        (b1Loop_treeLeaves_ends (D.attP st) oracle (sel (D.rates st.opt))
          (PhysicalDivision.pot (D.attP st) (D.attSt st) + 1) (D.attSt st))
        fun res m₁ ⟨nb₁, hsub₁, hm₁⟩ => ?_
      have hst_chart : (D.attSt st).chart = st.chart := rfl
      rw [hst_chart] at hsub₁
      cases res with
      | done s1 =>
          dsimp only [treeLeaves, b1ResultChart] at hsub₁ ⊢
          exact ⟨nb₁, hsub₁, by omega⟩
      | stopBud s1 =>
          dsimp only [b1ResultChart] at hsub₁
          refine treeLeaves_mono (divLoop_treeLeaves_ends D oracle sel b3 fuel (D.restart st s1))
            fun out m₂ hout => ?_
          have hr_ends :
              pieceListEnds (PhysicalDivision.geo (D.restart st s1).chart) =
                pieceListEnds (PhysicalDivision.geo s1.chart) :=
            pieceListEnds_resetChart s1.chart
          cases out with
          | rounded _ s1' =>
              obtain ⟨nb₂, hsub₂, hm₂⟩ := hout
              rw [hr_ends] at hsub₂
              refine ⟨nb₁ ∪ nb₂, ?_, ?_⟩
              · intro z hz
                rcases Finset.mem_union.mp (hsub₂ hz) with h0 | h2
                · rcases Finset.mem_union.mp (hsub₁ h0) with h00 | h1
                  · exact Finset.mem_union_left _ h00
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
              · have hcu : (nb₁ ∪ nb₂).card ≤ nb₁.card + nb₂.card := Finset.card_union_le _ _
                have hmu : k * (nb₁ ∪ nb₂).card ≤ k * nb₁.card + k * nb₂.card := by
                  calc k * (nb₁ ∪ nb₂).card ≤ k * (nb₁.card + nb₂.card) :=
                        Nat.mul_le_mul_left k hcu
                    _ = k * nb₁.card + k * nb₂.card := Nat.mul_add _ _ _
                omega
          | measured _ _ inp' _ =>
              obtain ⟨nb₂, hsub₂, hm₂⟩ := hout
              rw [hr_ends] at hsub₂
              refine ⟨nb₁ ∪ nb₂, ?_, ?_⟩
              · intro z hz
                rcases Finset.mem_union.mp (hsub₂ hz) with h0 | h2
                · rcases Finset.mem_union.mp (hsub₁ h0) with h00 | h1
                  · exact Finset.mem_union_left _ h00
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
              · have hcu : (nb₁ ∪ nb₂).card ≤ nb₁.card + nb₂.card := Finset.card_union_le _ _
                have hmu : k * (nb₁ ∪ nb₂).card ≤ k * nb₁.card + k * nb₂.card := by
                  calc k * (nb₁ ∪ nb₂).card ≤ k * (nb₁.card + nb₂.card) :=
                        Nat.mul_le_mul_left k hcu
                    _ = k * nb₁.card + k * nb₂.card := Nat.mul_add _ _ _
                omega
          | fuelOut => trivial
      | stopThr s1 =>
          dsimp only [b1ResultChart] at hsub₁
          refine treeLeaves_bind (treeLeaves_any _) fun out m₂ _ => ?_
          dsimp only [treeLeaves]
          have hb3_ends :
              pieceListEnds (PhysicalDivision.geo (D.b3In s1).chart) =
                pieceListEnds (PhysicalDivision.geo s1.chart) :=
            pieceListEnds_resetChart s1.chart
          exact ⟨nb₁, hb3_ends ▸ hsub₁, by omega⟩
      | fuelOut _ => trivial

/-! #### Logical-Atom Coalescing on `[0, 1)` under `restrictCakeVal` -/

/-- Strictly increasing list of internal adjacent segment boundaries `i + 1` on `B` where `F` changes. -/
noncomputable def atomChgList (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B) :
    List (Fin (B.segs.length - 1)) :=
  (List.finRange (B.segs.length - 1)).filter fun i =>
    decide (∃ c : Fin m_F, F c ⟨i.1, by omega⟩ ≠ F c ⟨i.1 + 1, by omega⟩)

/-- Atom start segment indices `0 :: [i + 1 | i ∈ atomChgList B F]`. -/
noncomputable def atomCutIdx (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B) : List ℕ :=
  0 :: (atomChgList B F).map (fun i => i.1 + 1)

private lemma atomCutIdx_length (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B) :
    (atomCutIdx B F).length = numLogicalAtoms B F := by
  unfold atomCutIdx atomChgList numLogicalAtoms
  simp only [List.length_cons, List.length_map]
  have hnd : ((List.finRange (B.segs.length - 1)).filter fun i : Fin (B.segs.length - 1) =>
      decide (∃ c : Fin m_F, F c ⟨i.1, by omega⟩ ≠ F c ⟨i.1 + 1, by omega⟩)).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((List.finRange (B.segs.length - 1)).filter fun i : Fin (B.segs.length - 1) =>
      decide (∃ c : Fin m_F, F c ⟨i.1, by omega⟩ ≠ F c ⟨i.1 + 1, by omega⟩)).toFinset =
      Finset.univ.filter fun i : Fin (B.segs.length - 1) =>
        ∃ c : Fin m_F, F c ⟨i.1, by omega⟩ ≠ F c ⟨i.1 + 1, by omega⟩ := by
    ext i
    simp
  rw [heq, Nat.add_comm]

private lemma atomCutIdx_pairwise_lt (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B) :
    (atomCutIdx B F).Pairwise (· < ·) := by
  unfold atomCutIdx
  refine List.pairwise_cons.mpr ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    omega
  · rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange _).filter _).imp fun h => Nat.add_lt_add_right h 1

private lemma atomCutIdx_lt_segs (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) :
    ∀ m ∈ atomCutIdx B F, m < B.segs.length := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hmem
  · omega
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    omega

noncomputable def atomSegLo (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B)
    (t : Fin (atomCutIdx B F).length) : ℕ :=
  (atomCutIdx B F).get t

noncomputable def atomSegHi (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B)
    (t : Fin (atomCutIdx B F).length) : ℕ :=
  if h : t.1 + 1 < (atomCutIdx B F).length then
    (atomCutIdx B F).get ⟨t.1 + 1, h⟩
  else
    B.segs.length

private lemma atomSegLo_lt_hi (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (t : Fin (atomCutIdx B F).length) :
    atomSegLo B F t < atomSegHi B F t ∧ atomSegHi B F t ≤ B.segs.length := by
  unfold atomSegLo atomSegHi
  have hpw := List.pairwise_iff_get.mp (atomCutIdx_pairwise_lt B F)
  have hlt_all := atomCutIdx_lt_segs B hN F
  split_ifs with h
  · exact ⟨hpw t ⟨t.1 + 1, h⟩ (Nat.lt_succ_self _),
      (hlt_all _ (List.get_mem _ _)).le⟩
  · exact ⟨hlt_all _ (List.get_mem _ _), le_rfl⟩

private lemma atomSeg_const_on_run (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) {g : StepFn B}
    (hg : ∀ r₁ r₂ : Fin B.segs.length, (∀ c : Fin m_F, F c r₁ = F c r₂) → g r₁ = g r₂)
    (t : Fin (atomCutIdx B F).length) :
    ∀ (r : ℕ) (hr : r < B.segs.length),
      atomSegLo B F t ≤ r → r < atomSegHi B F t →
      g ⟨r, hr⟩ = g ⟨atomSegLo B F t, (atomSegLo_lt_hi B hN F t).1.trans_le
        (atomSegLo_lt_hi B hN F t).2⟩ := by
  have hpw := List.pairwise_iff_get.mp (atomCutIdx_pairwise_lt B F)
  have hstep : ∀ (j : ℕ) (hj : j + 1 < B.segs.length),
      atomSegLo B F t ≤ j → j + 1 < atomSegHi B F t →
      ∀ c : Fin m_F, F c ⟨j, by omega⟩ = F c ⟨j + 1, hj⟩ := by
    intro j hj hlo hhi c
    by_contra hne
    have hj_lt : j < B.segs.length - 1 := by omega
    have hmem_chg : (⟨j, hj_lt⟩ : Fin (B.segs.length - 1)) ∈ atomChgList B F := by
      unfold atomChgList
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨c, hne⟩⟩
    have hmem_cut : j + 1 ∈ atomCutIdx B F :=
      List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨⟨j, hj_lt⟩, hmem_chg, rfl⟩)
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hmem_cut
    have hts : t < s := by
      by_contra hnot
      push Not at hnot
      rcases eq_or_lt_of_le hnot with rfl | hlt
      · unfold atomSegLo at hlo; omega
      · have := hpw s t hlt
        unfold atomSegLo at hlo; omega
    have hsucc_le : t.1 + 1 ≤ s.1 := hts
    have hsucc_lt : t.1 + 1 < (atomCutIdx B F).length := lt_of_le_of_lt hsucc_le s.2
    have hhi_eq : atomSegHi B F t = (atomCutIdx B F).get ⟨t.1 + 1, hsucc_lt⟩ := by
      unfold atomSegHi; exact dite_eq_left hsucc_lt
    have hle_s : (atomCutIdx B F).get ⟨t.1 + 1, hsucc_lt⟩ ≤ (atomCutIdx B F).get s := by
      rcases eq_or_lt_of_le hsucc_le with heq | hlt
      · have : (⟨t.1 + 1, hsucc_lt⟩ : Fin (atomCutIdx B F).length) = s := Fin.ext heq
        rw [this]
      · exact (hpw ⟨t.1 + 1, hsucc_lt⟩ s hlt).le
    omega
  intro r
  induction r with
  | zero =>
      intro hr hlo _
      have h0 : atomSegLo B F t = 0 := by omega
      congr 1; exact Fin.ext h0.symm
  | succ r' ih =>
      intro hr hlo hhi
      rcases eq_or_lt_of_le hlo with heq | hlt
      · congr 1; exact Fin.ext heq.symm
      · have hprev := ih (Nat.lt_of_succ_lt hr) (by omega) (by omega)
        have heq_adj := hg ⟨r', Nat.lt_of_succ_lt hr⟩ ⟨r' + 1, hr⟩
          (hstep r' hr (by omega) hhi)
        exact heq_adj.symm.trans hprev

/-- Monotone `[0, 1]` boundary points of the logical atoms of `(B, F)`. -/
noncomputable def atomBnd (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (u : Fin ((atomCutIdx B F).length + 1)) : ℝ :=
  if u.1 = 0 then 0
  else if h : u.1 < (atomCutIdx B F).length then
    (B.segs.get ⟨(atomCutIdx B F).get ⟨u.1, h⟩,
      atomCutIdx_lt_segs B hN F _ (List.get_mem _ _)⟩).a
  else 1

noncomputable def atomLo (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (t : Fin (atomCutIdx B F).length) : ℝ :=
  atomBnd B hN F t.castSucc

noncomputable def atomHi (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (t : Fin (atomCutIdx B F).length) : ℝ :=
  atomBnd B hN F t.succ

private lemma atomBnd_mono {B : Chart} (hB : B.Valid) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) :
    Monotone (atomBnd B hN F) := by
  intro u₁ u₂ hle
  have hpwB := List.pairwise_iff_get.mp hB.2
  have hpwC := List.pairwise_iff_get.mp (atomCutIdx_pairwise_lt B F)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · unfold atomBnd
    by_cases h10 : u₁.1 = 0
    · rw [ite_eq_left h10]
      have h20 : u₂.1 ≠ 0 := by omega
      rw [ite_eq_right h20]
      by_cases h2lt : u₂.1 < (atomCutIdx B F).length
      · rw [dite_eq_left h2lt]
        exact (hB.1 _ (List.get_mem _ _)).1
      · rw [dite_eq_right h2lt]
        exact zero_le_one
    · rw [ite_eq_right h10]
      have h20 : u₂.1 ≠ 0 := by omega
      rw [ite_eq_right h20]
      by_cases h1lt : u₁.1 < (atomCutIdx B F).length
      · rw [dite_eq_left h1lt]
        by_cases h2lt : u₂.1 < (atomCutIdx B F).length
        · rw [dite_eq_left h2lt]
          have hcut_lt : (atomCutIdx B F).get ⟨u₁.1, h1lt⟩ < (atomCutIdx B F).get ⟨u₂.1, h2lt⟩ :=
            hpwC ⟨u₁.1, h1lt⟩ ⟨u₂.1, h2lt⟩ hlt
          have hp := hpwB ⟨(atomCutIdx B F).get ⟨u₁.1, h1lt⟩,
              atomCutIdx_lt_segs B hN F _ (List.get_mem _ _)⟩
            ⟨(atomCutIdx B F).get ⟨u₂.1, h2lt⟩,
              atomCutIdx_lt_segs B hN F _ (List.get_mem _ _)⟩ hcut_lt
          exact (hB.1 _ (List.get_mem _ _)).2.1.trans hp.b_le_a
        · rw [dite_eq_right h2lt]
          have hsv := hB.1 _ (List.get_mem B.segs ⟨(atomCutIdx B F).get ⟨u₁.1, h1lt⟩,
            atomCutIdx_lt_segs B hN F _ (List.get_mem _ _)⟩)
          exact hsv.2.1.trans hsv.2.2
      · rw [dite_eq_right h1lt]
        have h2lt : ¬ u₂.1 < (atomCutIdx B F).length := by omega
        rw [dite_eq_right h2lt]

/-- Positive-width logical atom indices `atomLo t < atomHi t`. -/
noncomputable def posAtomIndices (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) : List (Fin (atomCutIdx B F).length) :=
  (List.finRange (atomCutIdx B F).length).filter fun t =>
    decide (atomLo B hN F t < atomHi B hN F t)

/-- Recorded `V_B` value of atom `t` computed in `0` queries by summing `bvals` over `[l_t, r_t)`. -/
noncomputable def atomRecVal {k : ℕ} (B : Chart) {m_F : ℕ} (F : Fin m_F → StepFn B)
    (bvals : Fin k → List ℝ) (t : Fin (atomCutIdx B F).length) (a : Fin k) : ℝ :=
  (((List.finRange B.segs.length).filter
      (fun i => decide (atomSegLo B F t ≤ i.1 ∧ i.1 < atomSegHi B F t))).map
    (fun i => divListAtZero (bvals a) i.1)).sum

/-- Coalesced initial `PhysicalDivision.RPiece` chart on `[0, 1)` of length `≤ numLogicalAtoms B F`. -/
noncomputable def atomInitChart (k : ℕ) (Color : Type) (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (bvals : Fin k → List ℝ) :
    List (PhysicalDivision.RPiece k Color) :=
  (posAtomIndices B hN F).map fun t =>
    (⟨atomLo B hN F t, atomHi B hN F t, none⟩, atomRecVal B F bvals t)

/-- Canonical representative segment index `Fin B.segs.length` for any point `y : ℝ`. -/
noncomputable def atomIdxOf (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (y : ℝ) : Fin B.segs.length :=
  match (posAtomIndices B hN F).find?
      (fun t => decide (atomLo B hN F t ≤ y ∧ y < atomHi B hN F t)) with
  | some t =>
      ⟨atomSegLo B F t,
        (atomSegLo_lt_hi B hN F t).1.trans_le (atomSegLo_lt_hi B hN F t).2⟩
  | none => ⟨0, hN⟩

/-- Lift any `g : StepFn B` to `ℝ → ℝ` via precomposition with `atomIdxOf`. -/
noncomputable def liftAtomFn (B : Chart) (hN : 1 ≤ B.segs.length)
    {m_F : ℕ} (F : Fin m_F → StepFn B) (g : StepFn B) (y : ℝ) : ℝ :=
  g (atomIdxOf B hN F y)

private lemma list_find_eq_some_of_unique {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → p a = true → (∀ b ∈ l, p b = true → b = a) →
      l.find? p = some a
  | [], _, ha, _, _ => False.elim (List.not_mem_nil ha)
  | x :: xs, a, ha, hpa, huniq => by
      dsimp only [List.find?]
      cases hpx : p x
      · rcases List.mem_cons.mp ha with rfl | hmem
        · rw [hpa] at hpx; cases hpx
        · exact list_find_eq_some_of_unique p hmem hpa fun b hb hpb =>
            huniq b (List.mem_cons_of_mem x hb) hpb
      · rw [huniq x List.mem_cons_self hpx]

private lemma ico_partition_nat (f : ℕ → ℝ) :
    ∀ (m : ℕ), (∀ i < m, f i ≤ f (i + 1)) →
      (⋃ (i < m) (_ : f i < f (i + 1)), Set.Ico (f i) (f (i + 1))) = Set.Ico (f 0) (f m)
  | 0, _ => by
      ext x
      simp
  | m + 1, hmono => by
      have ih := ico_partition_nat f m (fun i hi => hmono i (Nat.lt_succ_of_lt hi))
      have h0_le : f 0 ≤ f m := by
        clear ih
        induction m with
        | zero => exact le_rfl
        | succ m' ihm =>
            exact (ihm (fun i hi => hmono i (Nat.lt_succ_of_lt hi))).trans
              (hmono m' (by omega))
      have hm_le : f m ≤ f (m + 1) := hmono m (Nat.lt_succ_self m)
      ext x
      simp only [Nat.lt_succ_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi_le, hlt, hxi⟩
        rw [← Set.Ico_union_Ico_eq_Ico h0_le hm_le]
        rcases eq_or_lt_of_le hi_le with rfl | hi_lt
        · exact Or.inr hxi
        · refine Or.inl ?_
          rw [← ih]
          exact Set.mem_iUnion₂.mpr ⟨i, hi_lt, Set.mem_iUnion.mpr ⟨hlt, hxi⟩⟩
      · intro hx
        rw [← Set.Ico_union_Ico_eq_Ico h0_le hm_le] at hx
        rcases hx with hxL | hxR
        · rw [← ih] at hxL
          obtain ⟨i, hi_lt, hx'⟩ := Set.mem_iUnion₂.mp hxL
          obtain ⟨hlt, hxi⟩ := Set.mem_iUnion.mp hx'
          exact ⟨i, hi_lt.le, hlt, hxi⟩
        · exact ⟨m, le_rfl, lt_of_le_of_lt hxR.1 hxR.2, hxR⟩

private lemma hitsOpenSeg_eq_zero_of_forall {x : ℝ} :
    ∀ (L : List ChartSeg), (∀ s ∈ L, ¬ (s.a < x ∧ x < s.b)) → hitsOpenSeg x L = 0
  | [], _ => rfl
  | s :: ss, hno => by
      have hs := hno s List.mem_cons_self
      simp only [hitsOpenSeg, hs, ↓reduceIte, zero_add]
      exact hitsOpenSeg_eq_zero_of_forall ss fun s' hs' => hno s' (List.mem_cons_of_mem s hs')

private lemma hitsOpenSeg_seg_a_eq_zero {B : Chart} (hB : B.Valid)
    (m : Fin B.segs.length) :
    hitsOpenSeg (B.segs.get m).a B.segs = 0 := by
  have hpw := List.pairwise_iff_get.mp hB.2
  refine hitsOpenSeg_eq_zero_of_forall B.segs fun s hs ⟨h1, h2⟩ => ?_
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · have hp := hpw i m hlt
    linarith [hp.b_le_a]
  · exact lt_irrefl _ h1
  · have hp := hpw m i hgt
    have hsv := hB.1 _ (List.get_mem B.segs m)
    linarith [hsv.2.1, hp.b_le_a]

private lemma hitsOpenSeg_zero_and_one {B : Chart} (hB : B.Valid) :
    hitsOpenSeg 0 B.segs = 0 ∧ hitsOpenSeg 1 B.segs = 0 := by
  refine ⟨hitsOpenSeg_eq_zero_of_le hB.1 hB.2 fun s hs => (hB.1 s hs).1, ?_⟩
  exact hitsOpenSeg_eq_zero_of_forall B.segs fun s hs ⟨_, h2⟩ => not_lt_of_ge (hB.1 s hs).2.2 h2

/-- Full correctness, `0`-query recordedness, endpoint cleanliness, and integral specification of
the logical-atom coalesced initial chart `atomInitChart`. -/
lemma atomInitChart_props {n k m_F : ℕ} (Color : Type)
    (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid) (hN : 1 ≤ B.segs.length)
    (buyers : Fin k → Fin n) (F : Fin m_F → StepFn B)
    {bvals : Fin k → List ℝ}
    (hbvals : ∀ a : Fin k, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) :
    let V_B : Fin k → CakeValuation :=
      fun a => restrictCakeVal (V (buyers a)) B.toSet B.measurableSet_toSet
    let L := atomInitChart k Color B hN F bvals
    PhysicalDivision.ChartOK V_B L ∧
    (∀ s ∈ PhysicalDivision.geo L, s.own = none) ∧
    PhysicalDivision.chartSet (PhysicalDivision.geo L) = Set.Ico (0 : ℝ) 1 ∧
    (PhysicalDivision.geo L).length ≤ numLogicalAtoms B F ∧
    (∀ x ∈ pieceListEnds (PhysicalDivision.geo L), hitsOpenSeg x B.segs = 0) ∧
    (∀ a : Fin k, (V_B a).val (Set.Ico (0 : ℝ) 1) = (V (buyers a)).val B.toSet) ∧
    (∀ g : StepFn B, PhysicalDivision.StepOn (PhysicalDivision.geo L) (liftAtomFn B hN F g)) ∧
    (∀ (g : StepFn B),
      (∀ r₁ r₂ : Fin B.segs.length, (∀ c : Fin m_F, F c r₁ = F c r₂) → g r₁ = g r₂) →
      ∀ a : Fin k,
        ∫ x in Set.Ico (0 : ℝ) 1, liftAtomFn B hN F g x ∂(V_B a).measure =
          stepIntegral B g (V (buyers a))) := by
  intro V_B L
  set M := (atomCutIdx B F).length
  have hM_eq : M = numLogicalAtoms B F := atomCutIdx_length B F
  have hmono : Monotone (atomBnd B hN F) := atomBnd_mono hB hN F
  have hgeo_eq : PhysicalDivision.geo L =
      (posAtomIndices B hN F).map (fun t => (⟨atomLo B hN F t, atomHi B hN F t, none⟩ :
        PhysicalDivision.Piece Color)) := by
    simp [L, atomInitChart, PhysicalDivision.geo]
  have hdisj_atoms : ∀ {t₁ t₂ : Fin M}, t₁ ≠ t₂ →
      Disjoint (Set.Ico (atomLo B hN F t₁) (atomHi B hN F t₁))
        (Set.Ico (atomLo B hN F t₂) (atomHi B hN F t₂)) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : atomHi B hN F t₁ ≤ atomLo B hN F t₂ := hmono (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hx₁.2, hx₂.1]
    · have hle : atomHi B hN F t₂ ≤ atomLo B hN F t₁ := hmono (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hx₂.2, hx₁.1]
  have hgeo_ok : PhysicalDivision.GeoOK (PhysicalDivision.geo L) := by
    rw [hgeo_eq]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      have hlt : atomLo B hN F t < atomHi B hN F t :=
        of_decide_eq_true (List.mem_filter.mp ht).2
      have h0 : 0 ≤ atomLo B hN F t := by
        have h0_eq : atomBnd B hN F 0 = 0 := by unfold atomBnd; simp
        rw [← h0_eq]; exact hmono (Fin.zero_le _)
      have h1 : atomHi B hN F t ≤ 1 := by
        have h1_eq : atomBnd B hN F (Fin.last M) = 1 := by
          unfold atomBnd; dsimp only [Fin.val_last]
          have hne0 : (atomCutIdx B F).length ≠ 0 := by unfold atomCutIdx; simp
          rw [ite_eq_right hne0, dite_eq_right (Nat.lt_irrefl _)]
        rw [← h1_eq]; exact hmono (Fin.le_last _)
      exact ⟨h0, hlt, h1⟩
    · rw [List.pairwise_map]
      exact ((List.nodup_finRange M).filter _).pairwise_of_forall_ne fun t₁ _ t₂ _ hne =>
        hdisj_atoms hne
  -- Segment-by-segment value of `Set.Ico (atomLo t) (atomHi t) ∩ B.toSet`
  have hpwB := List.pairwise_iff_get.mp hB.2
  have hseg_lt_a : ∀ {i m : Fin B.segs.length}, i < m →
      ∀ x ∈ (B.segs.get i).toSet, x < (B.segs.get m).a := by
    intro i m hlt x hx
    rcases hpwB i m hlt with hblt | ⟨hbeq, hrc⟩
    · exact (ChartSeg.mem_toSet_bounds hx).2.trans_lt hblt
    · exact hbeq ▸ ChartSeg.mem_toSet_lt_of_rc_false hrc hx
  have hseg_ge_a : ∀ {m i : Fin B.segs.length}, m ≤ i →
      ∀ x ∈ (B.segs.get i).toSet, (B.segs.get m).a ≤ x := by
    intro m i hle x hx
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (ChartSeg.mem_toSet_bounds hx).1
    · exact (hB.1 _ (List.get_mem _ m)).2.1.trans
        ((hpwB m i hlt).b_le_a.trans (ChartSeg.mem_toSet_bounds hx).1)
  have hseg_inter_val : ∀ (t : Fin M) (i : Fin B.segs.length) (a : Fin k),
      (V (buyers a)).val (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet) =
        if atomSegLo B F t ≤ i.1 ∧ i.1 < atomSegHi B F t then
          (V (buyers a)).val (B.segs.get i).toSet
        else 0 := by
    intro t i a
    have hlo_hi := atomSegLo_lt_hi B hN F t
    by_cases hrange : atomSegLo B F t ≤ i.1 ∧ i.1 < atomSegHi B F t
    · rw [ite_eq_left hrange]
      have hlo_le : ∀ x ∈ (B.segs.get i).toSet, atomLo B hN F t ≤ x := by
        intro x hx
        unfold atomLo atomBnd
        dsimp only [Fin.val_castSucc]
        split_ifs with ht0 hlt_M
        · exact (hB.1 _ (List.get_mem _ i)).1.trans (ChartSeg.mem_toSet_bounds hx).1
        · exact hseg_ge_a (m := ⟨atomSegLo B F t, hlo_hi.1.trans_le hlo_hi.2⟩) hrange.1 x hx
        · exact absurd t.2 hlt_M
      by_cases ht_last : t.1 + 1 < M
      · have hhi_gt : ∀ x ∈ (B.segs.get i).toSet, x < atomHi B hN F t := by
          intro x hx
          unfold atomHi atomBnd
          dsimp only [Fin.val_succ]
          have hne0 : t.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          rw [ite_eq_right hne0, dite_eq_left ht_last]
          have hhi_eq : atomSegHi B F t = (atomCutIdx B F).get ⟨t.1 + 1, ht_last⟩ := by
            unfold atomSegHi; exact dite_eq_left ht_last
          have hi_lt : i.1 < (atomCutIdx B F).get ⟨t.1 + 1, ht_last⟩ := hhi_eq ▸ hrange.2
          exact hseg_lt_a (m := ⟨(atomCutIdx B F).get ⟨t.1 + 1, ht_last⟩,
            atomCutIdx_lt_segs B hN F _ (List.get_mem _ _)⟩) hi_lt x hx
        have hsub : (B.segs.get i).toSet ⊆ Set.Ico (atomLo B hN F t) (atomHi B hN F t) :=
          fun x hx => ⟨hlo_le x hx, hhi_gt x hx⟩
        rw [Set.inter_eq_right.mpr hsub]
      · have hhi_eq1 : atomHi B hN F t = 1 := by
          unfold atomHi atomBnd
          dsimp only [Fin.val_succ]
          rw [ite_eq_right (Nat.succ_ne_zero _), dite_eq_right ht_last]
        rw [hhi_eq1]
        have hsub_icc : (B.segs.get i).toSet ⊆ Set.Icc (atomLo B hN F t) 1 := fun x hx =>
          ⟨hlo_le x hx, (ChartSeg.mem_toSet_bounds hx).2.trans (hB.1 _ (List.get_mem _ i)).2.2⟩
        have hlo_le1 : atomLo B hN F t ≤ 1 := by
          have hle_hi : atomLo B hN F t ≤ atomHi B hN F t := hmono (Fin.castSucc_le_succ t)
          linarith [hhi_eq1]
        have hdecomp : (B.segs.get i).toSet =
            (Set.Ico (atomLo B hN F t) 1 ∩ (B.segs.get i).toSet) ∪
              ({1} ∩ (B.segs.get i).toSet) := by
          rw [← Set.union_inter_distrib_right, Set.Ico_union_right hlo_le1,
            Set.inter_eq_right.mpr hsub_icc]
        have hdisj1 : Disjoint (Set.Ico (atomLo B hN F t) 1 ∩ (B.segs.get i).toSet)
            ({1} ∩ (B.segs.get i).toSet) :=
          (by simp : Disjoint (Set.Ico (atomLo B hN F t) 1) ({1} : Set ℝ)).mono
            Set.inter_subset_left Set.inter_subset_left
        have hsing0 : (V (buyers a)).val ({1} ∩ (B.segs.get i).toSet) = 0 :=
          le_antisymm
            (((V (buyers a)).val_mono Set.inter_subset_left).trans_eq
              ((V (buyers a)).val_singleton 1))
            ((V (buyers a)).val_nonneg _)
        conv_rhs => rw [hdecomp]
        rw [(V (buyers a)).val_union_disjoint hdisj1
          ((measurableSet_singleton 1).inter (B.segs.get i).measurableSet_toSet), hsing0, add_zero]
    · rw [ite_eq_right hrange]
      have hempty : Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hxlo, hxhi⟩ hxi
        by_cases hlt_lo : i.1 < atomSegLo B F t
        · have ht0 : t.1 ≠ 0 := by
            intro h0
            have hM_pos : 0 < M := by dsimp [M]; unfold atomCutIdx; simp
            have : atomSegLo B F t = 0 := by
              change (atomCutIdx B F).get t = 0
              have : t = ⟨0, hM_pos⟩ := Fin.ext h0
              rw [this]; rfl
            omega
          have hlo_eq : atomLo B hN F t =
              (B.segs.get ⟨atomSegLo B F t, hlo_hi.1.trans_le hlo_hi.2⟩).a := by
            unfold atomLo atomBnd
            dsimp only [Fin.val_castSucc]
            rw [ite_eq_right ht0, dite_eq_left t.2]
            rfl
          have := hseg_lt_a (m := ⟨atomSegLo B F t, hlo_hi.1.trans_le hlo_hi.2⟩) hlt_lo x hxi
          linarith
        · have hge_hi : atomSegHi B F t ≤ i.1 := by omega
          have ht_last : t.1 + 1 < M := by
            by_contra hnot
            have : atomSegHi B F t = B.segs.length := by unfold atomSegHi; exact dite_eq_right hnot
            omega
          let m_hi : Fin B.segs.length :=
            ⟨(atomCutIdx B F).get ⟨t.1 + 1, ht_last⟩,
              atomCutIdx_lt_segs B hN F _ (List.get_mem _ _)⟩
          have hhi_val : atomSegHi B F t = m_hi.1 := by
            unfold atomSegHi; exact dite_eq_left ht_last
          have hhi_eq : atomHi B hN F t = (B.segs.get m_hi).a := by
            unfold atomHi atomBnd
            dsimp only [Fin.val_succ]
            rw [ite_eq_right (Nat.succ_ne_zero _), dite_eq_left ht_last]
          have := hseg_ge_a (m := m_hi) (show m_hi.1 ≤ i.1 from hhi_val ▸ hge_hi) x hxi
          linarith
      rw [hempty, CakeValuation.val_empty]
  have hB_iUnion : B.toSet = ⋃ i : Fin B.segs.length, (B.segs.get i).toSet := by
    ext x
    simp only [Chart.toSet, Set.mem_iUnion]
    exact ⟨fun ⟨s, hs, hx⟩ => let ⟨i, hi⟩ := List.mem_iff_get.mp hs; ⟨i, hi.symm ▸ hx⟩,
      fun ⟨i, hx⟩ => ⟨B.segs.get i, List.get_mem _ i, hx⟩⟩
  have hatom_val_eq : ∀ (t : Fin M) (a : Fin k),
      atomRecVal B F bvals t a =
        (V_B a).val (Set.Ico (atomLo B hN F t) (atomHi B hN F t)) := by
    intro t a
    have hlo_hi := atomSegLo_lt_hi B hN F t
    dsimp only [V_B]
    rw [restrictCakeVal_val (V (buyers a)) B.measurableSet_toSet, hB_iUnion, Set.inter_iUnion]
    have hdisj_i : Pairwise fun i j : Fin B.segs.length =>
        Disjoint (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet)
          (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get j).toSet) := by
      intro i j hij
      have hpw_disj := List.pairwise_iff_get.mp (segs_pairwise_disjoint hB)
      have hd : Disjoint (B.segs.get i).toSet (B.segs.get j).toSet := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hpw_disj i j hlt
        · exact (hpw_disj j i hgt).symm
      exact hd.mono Set.inter_subset_right Set.inter_subset_right
    have hunion_sum :
        (V (buyers a)).val
            (⋃ i : Fin B.segs.length,
              Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet) =
          ∑ i : Fin B.segs.length,
            (V (buyers a)).val
              (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet) :=
      MeasureTheory.measureReal_iUnion_fintype hdisj_i
        (fun i => measurableSet_Ico.inter (B.segs.get i).measurableSet_toSet)
        (fun _ => measure_ne_top _ _)
    rw [hunion_sum]
    simp_rw [hseg_inter_val t _ a]
    have hbval_i : ∀ i : Fin B.segs.length,
        divListAtZero (bvals a) i.1 = (V (buyers a)).val (B.segs.get i).toSet := by
      intro i
      rw [hbvals a, divListAtZero_map_get]
      exact ((B.segs.get i).val_toSet (V (buyers a)) (hB.1 _ (List.get_mem _ i)).2.1).symm
    have hfilter_sum :
        ∀ (xs : List (Fin B.segs.length)) (P : Fin B.segs.length → Prop) [DecidablePred P]
          (f : Fin B.segs.length → ℝ),
          ((xs.filter (fun i => decide (P i))).map f).sum =
            (xs.map (fun i => if P i then f i else 0)).sum := by
      intro xs P _ f
      induction xs with
      | nil => simp
      | cons x xs ih =>
          by_cases hpx : P x
          · rw [List.filter_cons, if_pos (decide_eq_true hpx)]
            simp only [List.map_cons, List.sum_cons, if_pos hpx, ih]
          · rw [List.filter_cons, if_neg (by simpa using hpx)]
            simp only [List.map_cons, List.sum_cons, if_neg hpx, zero_add, ih]
    unfold atomRecVal
    rw [hfilter_sum, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    split_ifs
    · exact hbval_i i
    · rfl
  have hchart_ok : PhysicalDivision.ChartOK V_B L := by
    refine ⟨hgeo_ok, fun p hp a => ?_⟩
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact hatom_val_eq t a
  have hnone : ∀ s ∈ PhysicalDivision.geo L, s.own = none := by
    rw [hgeo_eq]
    intro s hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hs
    rfl
  have hset : PhysicalDivision.chartSet (PhysicalDivision.geo L) = Set.Ico (0 : ℝ) 1 := by
    let fN : ℕ → ℝ := fun j => if h : j < M + 1 then atomBnd B hN F ⟨j, h⟩ else 1
    have hfN_mono : ∀ j < M, fN j ≤ fN (j + 1) := by
      intro j hj
      have hj1 : j < M + 1 := Nat.lt_succ_of_lt hj
      have hj2 : j + 1 < M + 1 := Nat.succ_lt_succ hj
      dsimp only [fN]
      rw [dite_eq_left hj1, dite_eq_left hj2]
      exact hmono (Nat.le_succ j)
    have hpart := ico_partition_nat fN M hfN_mono
    have hf0 : fN 0 = 0 := by
      dsimp only [fN]
      rw [dite_eq_left (Nat.zero_lt_succ M)]
      dsimp [M]; unfold atomBnd; simp
    have hfM : fN M = 1 := by
      dsimp only [fN]
      rw [dite_eq_left (Nat.lt_succ_self M)]
      dsimp [M]; unfold atomBnd
      have hne0 : (atomCutIdx B F).length ≠ 0 := by unfold atomCutIdx; simp
      rw [ite_eq_right hne0, dite_eq_right (Nat.lt_irrefl _)]
    rw [hf0, hfM] at hpart
    rw [← hpart, hgeo_eq]
    have hlo_eq_fN : ∀ t : Fin M, atomLo B hN F t = fN t.1 := by
      intro t
      dsimp only [fN]
      rw [dite_eq_left (Nat.lt_succ_of_lt t.2)]
      rfl
    have hhi_eq_fN : ∀ t : Fin M, atomHi B hN F t = fN (t.1 + 1) := by
      intro t
      dsimp only [fN]
      rw [dite_eq_left (Nat.succ_lt_succ t.2)]
      rfl
    ext x
    simp only [PhysicalDivision.chartSet, PhysicalDivision.Piece.set, posAtomIndices,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨t, hlt, rfl⟩, hxt⟩
      rw [hlo_eq_fN t, hhi_eq_fN t] at hlt hxt
      exact ⟨t.1, t.2, hlt, hxt⟩
    · rintro ⟨j, hj, hlt, hxj⟩
      refine ⟨⟨fN j, fN (j + 1), none⟩, ⟨⟨j, hj⟩, ?_, ?_⟩, hxj⟩
      · rw [hlo_eq_fN, hhi_eq_fN]; exact hlt
      · congr 1
        · exact hlo_eq_fN ⟨j, hj⟩
        · exact hhi_eq_fN ⟨j, hj⟩
  have hlen : (PhysicalDivision.geo L).length ≤ numLogicalAtoms B F := by
    rw [hgeo_eq, List.length_map, ← hM_eq]
    calc (posAtomIndices B hN F).length
        ≤ (List.finRange M).length := List.length_filter_le _ _
      _ = M := List.length_finRange
  have hends_zero : ∀ x ∈ pieceListEnds (PhysicalDivision.geo L), hitsOpenSeg x B.segs = 0 := by
    have h01 := hitsOpenSeg_zero_and_one hB
    have hbnd_zero : ∀ u : Fin (M + 1), hitsOpenSeg (atomBnd B hN F u) B.segs = 0 := by
      intro u
      unfold atomBnd
      split_ifs
      · exact h01.1
      · exact hitsOpenSeg_seg_a_eq_zero hB _
      · exact h01.2
    intro x hx
    rw [hgeo_eq] at hx
    simp only [pieceListEnds, List.map_map, Function.comp_apply, Finset.mem_union,
      List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · exact hbnd_zero t.castSucc
    · exact hbnd_zero t.succ
  have hVB_ico : ∀ a : Fin k, (V_B a).val (Set.Ico (0 : ℝ) 1) = (V (buyers a)).val B.toSet := by
    intro a
    dsimp only [V_B]
    rw [restrictCakeVal_val (V (buyers a)) B.measurableSet_toSet, Set.inter_comm]
    have hsub : B.toSet ⊆ Set.Icc (0 : ℝ) 1 := hB.subset_cake
    have hdecomp : B.toSet = (B.toSet ∩ Set.Ico (0 : ℝ) 1) ∪ (B.toSet ∩ {1}) := by
      rw [← Set.inter_union_distrib_left, Set.Ico_union_right zero_le_one,
        Set.inter_eq_left.mpr hsub]
    have hdisj1 : Disjoint (B.toSet ∩ Set.Ico (0 : ℝ) 1) (B.toSet ∩ {1}) :=
      (by simp : Disjoint (Set.Ico (0 : ℝ) 1) ({1} : Set ℝ)).mono
        Set.inter_subset_right Set.inter_subset_right
    have hsing0 : (V (buyers a)).val (B.toSet ∩ {1}) = 0 :=
      le_antisymm
        (((V (buyers a)).val_mono Set.inter_subset_right).trans_eq ((V (buyers a)).val_singleton 1))
        ((V (buyers a)).val_nonneg _)
    conv_rhs => rw [hdecomp]
    rw [(V (buyers a)).val_union_disjoint hdisj1
      (B.measurableSet_toSet.inter (measurableSet_singleton 1)), hsing0, add_zero]
  have hatomIdx_on : ∀ t ∈ posAtomIndices B hN F,
      ∀ y ∈ Set.Ico (atomLo B hN F t) (atomHi B hN F t),
      atomIdxOf B hN F y =
        ⟨atomSegLo B F t,
          (atomSegLo_lt_hi B hN F t).1.trans_le (atomSegLo_lt_hi B hN F t).2⟩ := by
    intro t ht y hy
    unfold atomIdxOf
    have hfind : (posAtomIndices B hN F).find?
        (fun t' => decide (atomLo B hN F t' ≤ y ∧ y < atomHi B hN F t')) = some t := by
      refine list_find_eq_some_of_unique _ ht (decide_eq_true ⟨hy.1, hy.2⟩) fun t' _ ht' => ?_
      have hy' : y ∈ Set.Ico (atomLo B hN F t') (atomHi B hN F t') := of_decide_eq_true ht'
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_atoms hne) hy' hy
    rw [hfind]
  have hstep : ∀ g : StepFn B,
      PhysicalDivision.StepOn (PhysicalDivision.geo L) (liftAtomFn B hN F g) := by
    intro g p hp y hy
    rw [hgeo_eq] at hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hlt : atomLo B hN F t < atomHi B hN F t :=
      of_decide_eq_true (List.mem_filter.mp ht).2
    have hlo_mem : atomLo B hN F t ∈ Set.Ico (atomLo B hN F t) (atomHi B hN F t) := ⟨le_rfl, hlt⟩
    unfold liftAtomFn
    rw [hatomIdx_on t ht y hy, hatomIdx_on t ht _ hlo_mem]
  have hint : ∀ (g : StepFn B),
      (∀ r₁ r₂ : Fin B.segs.length, (∀ c : Fin m_F, F c r₁ = F c r₂) → g r₁ = g r₂) →
      ∀ a : Fin k,
        ∫ x in Set.Ico (0 : ℝ) 1, liftAtomFn B hN F g x ∂(V_B a).measure =
          stepIntegral B g (V (buyers a)) := by
    intro g hg a
    rw [← hset, (PhysicalDivision.integral_eq_stepSum V_B a hgeo_ok (hstep g)).2]
    unfold PhysicalDivision.stepSum
    rw [hgeo_eq, List.map_map]
    have hmap_eq : (posAtomIndices B hN F).map
        ((fun p : PhysicalDivision.Piece Color =>
            liftAtomFn B hN F g p.lo * (V_B a).val p.set) ∘
          fun t : Fin M => ⟨atomLo B hN F t, atomHi B hN F t, none⟩) =
        (posAtomIndices B hN F).map
          (fun t => g ⟨atomSegLo B F t,
              (atomSegLo_lt_hi B hN F t).1.trans_le (atomSegLo_lt_hi B hN F t).2⟩ *
            (V_B a).val (Set.Ico (atomLo B hN F t) (atomHi B hN F t))) := by
      refine List.map_congr_left fun t ht => ?_
      dsimp only [Function.comp_apply, PhysicalDivision.Piece.set]
      have hlt : atomLo B hN F t < atomHi B hN F t :=
        of_decide_eq_true (List.mem_filter.mp ht).2
      unfold liftAtomFn
      rw [hatomIdx_on t ht _ ⟨le_rfl, hlt⟩]
    rw [hmap_eq]
    -- Drop the `atomLo t < atomHi t` filter since empty `Ico`s have `val = 0`
    have hdrop_filter :
        ∀ (ts : List (Fin M)),
          ((ts.filter (fun t => decide (atomLo B hN F t < atomHi B hN F t))).map
            (fun t => g ⟨atomSegLo B F t,
                (atomSegLo_lt_hi B hN F t).1.trans_le (atomSegLo_lt_hi B hN F t).2⟩ *
              (V_B a).val (Set.Ico (atomLo B hN F t) (atomHi B hN F t)))).sum =
          (ts.map (fun t => g ⟨atomSegLo B F t,
                (atomSegLo_lt_hi B hN F t).1.trans_le (atomSegLo_lt_hi B hN F t).2⟩ *
              (V_B a).val (Set.Ico (atomLo B hN F t) (atomHi B hN F t)))).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
          by_cases hlt : atomLo B hN F t < atomHi B hN F t
          · simp only [List.filter_cons, decide_eq_true hlt, ↓reduceIte, List.map_cons,
              List.sum_cons, ih]
          · have hempty : Set.Ico (atomLo B hN F t) (atomHi B hN F t) = ∅ :=
              Set.Ico_eq_empty hlt
            simp only [List.filter_cons, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, hempty, CakeValuation.val_empty, mul_zero,
              zero_add, ih]
    unfold posAtomIndices
    rw [hdrop_filter (List.finRange M), ← Fin.sum_univ_def]
    -- Substitute `(V_B a).val (Ico ...) = ∑_i (if l_t ≤ i < r_t then v_i else 0)`
    have hval_sum : ∀ t : Fin M,
        (V_B a).val (Set.Ico (atomLo B hN F t) (atomHi B hN F t)) =
          ∑ i : Fin B.segs.length,
            if atomSegLo B F t ≤ i.1 ∧ i.1 < atomSegHi B F t then
              (V (buyers a)).val (B.segs.get i).toSet
            else 0 := by
      intro t
      dsimp only [V_B]
      rw [restrictCakeVal_val (V (buyers a)) B.measurableSet_toSet, hB_iUnion, Set.inter_iUnion]
      have hdisj_i : Pairwise fun i j : Fin B.segs.length =>
          Disjoint (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet)
            (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get j).toSet) := by
        intro i j hij
        have hpw_disj := List.pairwise_iff_get.mp (segs_pairwise_disjoint hB)
        have hd : Disjoint (B.segs.get i).toSet (B.segs.get j).toSet := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hpw_disj i j hlt
          · exact (hpw_disj j i hgt).symm
        exact hd.mono Set.inter_subset_right Set.inter_subset_right
      have hunion_sum :
          (V (buyers a)).val
              (⋃ i : Fin B.segs.length,
                Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet) =
            ∑ i : Fin B.segs.length,
              (V (buyers a)).val
                (Set.Ico (atomLo B hN F t) (atomHi B hN F t) ∩ (B.segs.get i).toSet) :=
        MeasureTheory.measureReal_iUnion_fintype hdisj_i
          (fun i => measurableSet_Ico.inter (B.segs.get i).measurableSet_toSet)
          (fun _ => measure_ne_top _ _)
      rw [hunion_sum]
      exact Finset.sum_congr rfl fun i _ => hseg_inter_val t i a
    simp_rw [hval_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold stepIntegral
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Every `i : Fin B.segs.length` lies in `[atomSegLo t, atomSegHi t)` for a unique `t : Fin M`
    have hM_pos : 0 < M := by dsimp [M]; unfold atomCutIdx; simp
    let S : Finset (Fin M) := Finset.univ.filter (fun t : Fin M => atomSegLo B F t ≤ i.1)
    have h0_mem : (⟨0, hM_pos⟩ : Fin M) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (atomCutIdx B F).get ⟨0, hM_pos⟩ ≤ i.1
      unfold atomCutIdx; simp
    have hS_ne : S.Nonempty := ⟨⟨0, hM_pos⟩, h0_mem⟩
    let t₀ : Fin M := S.max' hS_ne
    have ht₀_lo : atomSegLo B F t₀ ≤ i.1 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have ht₀_hi : i.1 < atomSegHi B F t₀ := by
      unfold atomSegHi
      split_ifs with hnext
      · by_contra hnot
        push Not at hnot
        have hmem_next : (⟨t₀.1 + 1, hnext⟩ : Fin M) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle_max : (⟨t₀.1 + 1, hnext⟩ : Fin M) ≤ t₀ := Finset.le_max' S _ hmem_next
        exact Nat.not_succ_le_self t₀.1 hle_max
      · exact i.2
    have hpwC := List.pairwise_iff_get.mp (atomCutIdx_pairwise_lt B F)
    rw [Finset.sum_eq_single t₀]
    · simp only [ht₀_lo, ht₀_hi, and_self, ↓reduceIte]
      rw [atomSeg_const_on_run B hN F hg t₀ i.1 i.2 ht₀_lo ht₀_hi]
    · intro t _ hne
      have hnot_in : ¬ (atomSegLo B F t ≤ i.1 ∧ i.1 < atomSegHi B F t) := by
        rintro ⟨hlo, hhi⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsucc_le : t.1 + 1 ≤ t₀.1 := hlt
          have hsucc_lt : t.1 + 1 < M := lt_of_le_of_lt hsucc_le t₀.2
          have hhi_eq : atomSegHi B F t = (atomCutIdx B F).get ⟨t.1 + 1, hsucc_lt⟩ := by
            unfold atomSegHi; exact dite_eq_left hsucc_lt
          have hle_t₀ : (atomCutIdx B F).get ⟨t.1 + 1, hsucc_lt⟩ ≤ atomSegLo B F t₀ := by
            unfold atomSegLo
            rcases eq_or_lt_of_le hsucc_le with heq | hlt'
            · have : (⟨t.1 + 1, hsucc_lt⟩ : Fin M) = t₀ := Fin.ext heq
              rw [this]
            · exact (hpwC ⟨t.1 + 1, hsucc_lt⟩ t₀ hlt').le
          omega
        · have ht_S : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
          exact not_le_of_gt hgt (Finset.le_max' S t ht_S)
      simp [hnot_in]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  exact ⟨hchart_ok, hnone, hset, hlen, hends_zero, hVB_ico, hstep, hint⟩

/-! #### Recorded Child-Bank Evaluation via `evalRestrictSegs` -/

/-- Endpoint set `{s.a, s.b | s ∈ L}` of a `ChartSeg` list. -/
noncomputable def segListEnds (L : List ChartSeg) : Finset ℝ :=
  (L.map ChartSeg.a).toFinset ∪ (L.map ChartSeg.b).toFinset

private lemma segListEnds_map_mgSegToCISeg (C : MeasuredGap.Chart) :
    segListEnds (C.map mgSegToCISeg) = mgChartEnds C := by
  ext x; simp [segListEnds, mgChartEnds, mgSegToCISeg]

private lemma segListEnds_map_pieceToCISeg {Color : Type}
    (L : List (PhysicalDivision.Piece Color)) :
    segListEnds (L.map pieceToCISeg) = pieceListEnds L := by
  ext x; simp [segListEnds, pieceListEnds, pieceToCISeg]

private lemma pieceListEnds_mono {Color : Type}
    {L₁ L₂ : List (PhysicalDivision.Piece Color)} (hsub : ∀ p ∈ L₁, p ∈ L₂) :
    pieceListEnds L₁ ⊆ pieceListEnds L₂ := by
  intro x hx
  simp only [pieceListEnds, Finset.mem_union, List.mem_toFinset, List.mem_map] at hx ⊢
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Or.inl ⟨p, hsub p hp, rfl⟩
  · exact Or.inr ⟨p, hsub p hp, rfl⟩

/-- Canonical `Chart.Valid` physical child bank obtained by restricting `B` to each segment of
`canonicalizeChart rawSegs` in `Precedes` order (`0` queries). -/
noncomputable def childBankOfRaw (B : Chart) (rawSegs : List ChartSeg) : Chart :=
  ⟨(canonicalizeChart rawSegs).segs.flatMap (fun t => (B.restrict t).segs)⟩

lemma childBankOfRaw_props {B : Chart} (hB : B.Valid) {rawSegs : List ChartSeg}
    (hv : ∀ t ∈ rawSegs, t.Valid)
    (hd : rawSegs.Pairwise (fun t₁ t₂ => Disjoint t₁.toSet t₂.toSet)) :
    (childBankOfRaw B rawSegs).Valid ∧
    (childBankOfRaw B rawSegs).toSet = B.toSet ∩ segListSet rawSegs := by
  have hCraw : (canonicalizeChart rawSegs).Valid := canonicalizeChart_valid hv hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    unfold childBankOfRaw at hs
    obtain ⟨t, _, hst⟩ := List.mem_flatMap.mp hs
    exact (B.restrict_valid hB t).1 s hst
  · unfold childBankOfRaw
    dsimp only
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => (B.restrict_valid hB t).2, ?_⟩
    refine hCraw.2.imp ?_
    intro t₁ t₂ hp s₁ hs₁ s₂ hs₂
    obtain ⟨u₁, _, hopt₁⟩ := List.mem_filterMap.mp hs₁
    obtain ⟨u₂, _, hopt₂⟩ := List.mem_filterMap.mp hs₂
    obtain ⟨_, rfl⟩ := ChartSeg.interOpt_some_iff.mp hopt₁
    obtain ⟨_, rfl⟩ := ChartSeg.interOpt_some_iff.mp hopt₂
    refine (hp.mono_left (min_le_right _ _) ?_).mono_right (le_max_right _ _)
    intro heq hrc
    dsimp only at heq hrc
    unfold ChartSeg.interRC at hrc
    rw [heq] at hrc
    simp only [lt_self_iff_false, ↓reduceIte, Bool.and_eq_true] at hrc
    exact hrc.2
  · have hflat_set :
        ∀ (ts : List ChartSeg),
          (Chart.mk (ts.flatMap (fun t => (B.restrict t).segs))).toSet =
            B.toSet ∩ (Chart.mk ts).toSet := by
      intro ts
      induction ts with
      | nil => simp [Chart.toSet]
      | cons t ts ih =>
          have hcons : ∀ (u : ChartSeg) (us : List ChartSeg),
              (Chart.mk (u :: us)).toSet = u.toSet ∪ (Chart.mk us).toSet := by
            intro u us; ext x; simp [Chart.toSet]
          have happ : ∀ (us₁ us₂ : List ChartSeg),
              (Chart.mk (us₁ ++ us₂)).toSet = (Chart.mk us₁).toSet ∪ (Chart.mk us₂).toSet := by
            intro us₁ us₂; ext x; simp only [Chart.toSet, List.mem_append, Set.mem_iUnion,
              Set.mem_union]
            exact ⟨fun ⟨s, hs, hx⟩ => hs.elim (fun h1 => Or.inl ⟨s, h1, hx⟩)
                (fun h2 => Or.inr ⟨s, h2, hx⟩),
              fun h => h.elim (fun ⟨s, h1, hx⟩ => ⟨s, Or.inl h1, hx⟩)
                (fun ⟨s, h2, hx⟩ => ⟨s, Or.inr h2, hx⟩)⟩
          rw [List.flatMap_cons, happ, hcons, B.restrict_toSet, ih, Set.inter_union_distrib_left]
    unfold childBankOfRaw
    rw [hflat_set, canonicalizeChart_toSet hv]

/-- Evaluate `(B.restrict t).segs` across a list of segments `ts` for one buyer `j : Fin n`. -/
noncomputable def evalRestrictSegList {n : ℕ} (j : Fin n) (B : Chart) (wvals : List ℝ) :
    List ChartSeg → RWTree n (List ℝ)
  | [] => .pure []
  | t :: ts =>
      (evalRestrictSegs j t B.segs wvals).bind fun v_t =>
        (evalRestrictSegList j B wvals ts).map fun v_ts => v_t ++ v_ts

private lemma evalRestrictSegList_spec {n : ℕ} (V : Fin n → CakeValuation)
    (j : Fin n) (B : Chart) (hB : B.Valid) (wvals : List ℝ)
    (hwvals : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    ∀ (ts : List ChartSeg),
      RWTree.Spec V
        (fun vals =>
          vals = (ts.flatMap (fun t => (B.restrict t).segs)).map
            (fun s' => (V j).val (Set.Icc s'.a s'.b)))
        ((ts.map (fun t => hitsOpenSeg t.a B.segs + hitsOpenSeg t.b B.segs)).sum)
        (evalRestrictSegList j B wvals ts)
  | [] => .pure rfl
  | t :: ts => by
      have hwvals' : wvals = B.segs.map (fun s => (V j).val s.toSet) := by
        rw [hwvals]
        exact List.map_congr_left fun s hs => (s.val_toSet (V j) (hB.1 s hs).2.1).symm
      dsimp only [evalRestrictSegList]
      rw [List.map_cons, List.sum_cons]
      refine (evalRestrictSegs_spec V j t B.segs wvals hB hwvals').bind fun v_t hv_t => ?_
      dsimp only [RWTree.map]
      refine ((evalRestrictSegList_spec V j B hB wvals hwvals ts).bind (q₂ := 0)
        fun v_ts hv_ts => .pure ?_).mono_budget (by omega)
      rw [List.flatMap_cons, List.map_append, hv_ts]
      congr 1
      rw [hv_t]
      change ((B.restrict t).segs).map (fun s' => (V j).val s'.toSet) =
        ((B.restrict t).segs).map (fun s' => (V j).val (Set.Icc s'.a s'.b))
      have hrt := B.restrict_valid hB t
      exact List.map_congr_left fun s' hs' => s'.val_toSet (V j) (hrt.1 s' hs').2.1

private lemma sum_map_le_card_of_nodup {xs : List ℝ} (hnd : xs.Nodup)
    {S : Finset ℝ} {f : ℝ → ℕ}
    (hf0 : ∀ x ∈ xs, x ∉ S → f x = 0) (hf1 : ∀ x ∈ xs, f x ≤ 1) :
    (xs.map f).sum ≤ S.card := by
  have hsplit : (xs.map f).sum = ((xs.filter (fun x => decide (x ∈ S))).map f).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hx_not, hnd_tail⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_tail
          (fun y hy => hf0 y (List.mem_cons_of_mem x hy))
          (fun y hy => hf1 y (List.mem_cons_of_mem x hy))
        by_cases hx : x ∈ S
        · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.map_cons,
            List.sum_cons, ih']
        · simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, hf0 x List.mem_cons_self hx, zero_add, ih']
  rw [hsplit]
  set ys := xs.filter (fun x => decide (x ∈ S))
  have hnd_ys : ys.Nodup := hnd.filter _
  have hle_len : (ys.map f).sum ≤ ys.length := by
    have := List.sum_le_length_nsmul (ys.map f) 1 fun v hv => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact hf1 y (List.mem_of_mem_filter hy)
    simpa using this
  have hsub : ys.toFinset ⊆ S := by
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
  calc (ys.map f).sum
      ≤ ys.length := hle_len
    _ = ys.toFinset.card := (List.toFinset_card_of_nodup hnd_ys).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Evaluate `bankVals` for `childBankOfRaw B rawSegs` across all `k_sub` buyers of a child. -/
noncomputable def evalRecordedBank {n k k_sub : ℕ}
    (buyers : Fin k → Fin n) (B : Chart) (bvals : Fin k → List ℝ)
    (childBuyers : Fin k_sub → Fin k) (rawSegs : List ChartSeg) :
    RWTree n (Fin k_sub → List ℝ) :=
  seqFinDep fun a' : Fin k_sub =>
    evalRestrictSegList (buyers (childBuyers a')) B (bvals (childBuyers a'))
      (canonicalizeChart rawSegs).segs

lemma evalRecordedBank_spec {n k k_sub : ℕ}
    (V : Fin n → CakeValuation) (buyers : Fin k → Fin n)
    {B : Chart} (hB : B.Valid) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a : Fin k, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (childBuyers : Fin k_sub → Fin k)
    {rawSegs : List ChartSeg} (hv : ∀ t ∈ rawSegs, t.Valid)
    (hd : rawSegs.Pairwise (fun t₁ t₂ => Disjoint t₁.toSet t₂.toSet))
    {Orig NewEnds : Finset ℝ}
    (hOrig : ∀ x ∈ Orig, hitsOpenSeg x B.segs = 0)
    (hends : segListEnds rawSegs ⊆ Orig ∪ NewEnds) :
    RWTree.Spec V
      (fun bankVals =>
        ∀ a' : Fin k_sub,
          bankVals a' =
            (childBankOfRaw B rawSegs).segs.map
              (fun s => (V (buyers (childBuyers a'))).val (Set.Icc s.a s.b)))
      (3 * k_sub * NewEnds.card)
      (evalRecordedBank buyers B bvals childBuyers rawSegs) := by
  -- Bound the per-buyer query budget across `(canonicalizeChart rawSegs).segs` by `3 * NewEnds.card`
  set ts := (canonicalizeChart rawSegs).segs
  have hperm := List.perm_insertionSort (fun s₁ s₂ : ChartSeg => s₁.a ≤ s₂.a)
    (rawSegs.filter segNonempty)
  have hts_props : ∀ t ∈ ts, t ∈ rawSegs ∧ t.Valid ∧ segNonempty t = true := by
    intro t ht
    obtain ⟨ht_raw, ht_ne⟩ := List.mem_filter.mp (hperm.subset ht)
    exact ⟨ht_raw, hv t ht_raw, ht_ne⟩
  have hCraw : (canonicalizeChart rawSegs).Valid := canonicalizeChart_valid hv hd
  have hpw_ts : ts.Pairwise ChartSeg.Precedes := hCraw.2
  -- 1. `(ts.map ChartSeg.a).Nodup`
  have hlt_a : (ts.map ChartSeg.a).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hpw_ts.imp_of_mem fun {t₁ t₂} ht₁ _ hp => ?_
    rcases hp with hlt | ⟨heq, hrc⟩
    · exact (hts_props t₁ ht₁).2.1.2.1.trans_lt hlt
    · have hne1 := (hts_props t₁ ht₁).2.2
      unfold segNonempty at hne1
      rw [hrc, Bool.or_false, decide_eq_true_eq] at hne1
      exact hne1.trans_eq heq
  have hnd_a : (ts.map ChartSeg.a).Nodup := hlt_a.nodup
  -- 2. Split `ts` into `!t.rc` and `t.rc`, each having nodup `.b`
  let ts_open := ts.filter (fun t => !t.rc)
  let ts_closed := ts.filter (fun t => t.rc)
  have hlt_b_open : (ts_open.map ChartSeg.b).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (hpw_ts.filter _).imp_of_mem fun {t₁ t₂} _ ht₂ hp => ?_
    obtain ⟨ht₂_ts, ht₂_open⟩ := List.mem_filter.mp ht₂
    have hrc2 : t₂.rc = false := by simpa using ht₂_open
    have hne2 := (hts_props t₂ ht₂_ts).2.2
    unfold segNonempty at hne2
    rw [hrc2, Bool.or_false, decide_eq_true_eq] at hne2
    exact hp.b_le_a.trans_lt hne2
  have hnd_b_open : (ts_open.map ChartSeg.b).Nodup := hlt_b_open.nodup
  have hlt_b_closed : (ts_closed.map ChartSeg.b).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (hpw_ts.filter _).imp_of_mem fun {t₁ t₂} ht₁ ht₂ hp => ?_
    obtain ⟨_, ht₁_cl⟩ := List.mem_filter.mp ht₁
    obtain ⟨ht₂_ts, _⟩ := List.mem_filter.mp ht₂
    rcases hp with hlt | ⟨_, hrc1⟩
    · exact hlt.trans_le (hts_props t₂ ht₂_ts).2.1.2.1
    · rw [hrc1] at ht₁_cl; cases ht₁_cl
  have hnd_b_closed : (ts_closed.map ChartSeg.b).Nodup := hlt_b_closed.nodup
  have hend_in : ∀ t ∈ ts, t.a ∈ Orig ∪ NewEnds ∧ t.b ∈ Orig ∪ NewEnds := by
    intro t ht
    have htr := (hts_props t ht).1
    refine ⟨hends ?_, hends ?_⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem htr))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem htr))
  have hhits0 : ∀ x, x ∈ Orig ∪ NewEnds → x ∉ NewEnds → hitsOpenSeg x B.segs = 0 := by
    intro x hx hnot
    rcases Finset.mem_union.mp hx with ho | hn
    · exact hOrig x ho
    · exact absurd hn hnot
  have hhits1 : ∀ x : ℝ, hitsOpenSeg x B.segs ≤ 1 := fun _ => hitsOpenSeg_le_one hB.1 hB.2
  have hsum_a : (ts.map (fun t => hitsOpenSeg t.a B.segs)).sum ≤ NewEnds.card := by
    have : ts.map (fun t => hitsOpenSeg t.a B.segs) =
        (ts.map ChartSeg.a).map (fun x => hitsOpenSeg x B.segs) := by
      rw [List.map_map]; rfl
    rw [this]
    refine sum_map_le_card_of_nodup hnd_a ?_ (fun x _ => hhits1 x)
    intro x hx hnot
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hhits0 t.a (hend_in t ht).1 hnot
  have hsum_b_open : (ts_open.map (fun t => hitsOpenSeg t.b B.segs)).sum ≤ NewEnds.card := by
    have : ts_open.map (fun t => hitsOpenSeg t.b B.segs) =
        (ts_open.map ChartSeg.b).map (fun x => hitsOpenSeg x B.segs) := by
      rw [List.map_map]; rfl
    rw [this]
    refine sum_map_le_card_of_nodup hnd_b_open ?_ (fun x _ => hhits1 x)
    intro x hx hnot
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hhits0 t.b (hend_in t (List.mem_of_mem_filter ht)).2 hnot
  have hsum_b_closed : (ts_closed.map (fun t => hitsOpenSeg t.b B.segs)).sum ≤ NewEnds.card := by
    have : ts_closed.map (fun t => hitsOpenSeg t.b B.segs) =
        (ts_closed.map ChartSeg.b).map (fun x => hitsOpenSeg x B.segs) := by
      rw [List.map_map]; rfl
    rw [this]
    refine sum_map_le_card_of_nodup hnd_b_closed ?_ (fun x _ => hhits1 x)
    intro x hx hnot
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hhits0 t.b (hend_in t (List.mem_of_mem_filter ht)).2 hnot
  have hper_buyer :
      (ts.map (fun t => hitsOpenSeg t.a B.segs + hitsOpenSeg t.b B.segs)).sum ≤
        3 * NewEnds.card := by
    have hsplit_sum :
        ∀ (L : List ChartSeg),
          (L.map (fun t => hitsOpenSeg t.a B.segs + hitsOpenSeg t.b B.segs)).sum =
            (L.map (fun t => hitsOpenSeg t.a B.segs)).sum +
            ((L.filter (fun t => !t.rc)).map (fun t => hitsOpenSeg t.b B.segs)).sum +
            ((L.filter (fun t => t.rc)).map (fun t => hitsOpenSeg t.b B.segs)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t ls ih =>
          cases hrc : t.rc <;> simp [hrc, ih] <;> omega
    rw [hsplit_sum ts]
    change (ts.map (fun t => hitsOpenSeg t.a B.segs)).sum +
        (ts_open.map (fun t => hitsOpenSeg t.b B.segs)).sum +
        (ts_closed.map (fun t => hitsOpenSeg t.b B.segs)).sum ≤ 3 * NewEnds.card
    omega
  -- Combine across `a' : Fin k_sub` via `seqFinDep_specDep`
  have hdep := seqFinDep_specDep fun a' : Fin k_sub =>
    SpecDep.of_spec ((evalRestrictSegList_spec V (buyers (childBuyers a')) B hB
      (bvals (childBuyers a')) (hbvals (childBuyers a')) ts).mono_budget hper_buyer)
  refine hdep.to_spec fun bankVals q ⟨qs, hq_eq, hqs⟩ => ⟨fun a' => (hqs a').1, ?_⟩
  rw [hq_eq]
  calc ∑ a' : Fin k_sub, qs a'
      ≤ ∑ _a' : Fin k_sub, (3 * NewEnds.card) := Finset.sum_le_sum fun a' _ => (hqs a').2
    _ = k_sub * (3 * NewEnds.card) := by simp
    _ = 3 * k_sub * NewEnds.card := by ring


/-- Strengthened postcondition for `concreteDivB3Refund` recording `ChartOK`, `chartSet`,
and exact equality `b3Inp.A₀ i f = ctx.A₀ i f` on open frozen comparisons. -/
def MeasuredRefundPost {k : ℕ} (d_Γ d_τ d_r : ℕ) {Color : Type}
    (V : Fin k → CakeValuation) (ctx : DivB3RefundCtx k)
    (inp : PhysicalDivision.B3In k Color)
    (optOut : Option (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ))) : Prop :=
  ConcreteDivB3RefundPost d_Γ d_τ d_r V ctx inp optOut ∧
  PhysicalDivision.ChartOK V inp.chart ∧
  PhysicalDivision.chartSet (PhysicalDivision.geo inp.chart) = ctx.U ∧
  ∀ i f,
    ctx.A₀ i f + ∫ x in ctx.U, ctx.refund f x ∂(V i).measure ≤
      ctx.A₀ i (ctx.M₀ i) + ∫ x in ctx.U, ctx.refund (ctx.M₀ i) x ∂(V i).measure +
        ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
          ((V i).val ctx.U - ∑ l : Fin k, ∫ x in ctx.U, ctx.refund l x ∂(V i).measure) →
    (divB3RefundToMGInput ctx inp).A₀ i f = ctx.A₀ i f

theorem concreteDivB3Refund_measured_spec {k : ℕ} {Base Color : Type}
    {V : Fin k → CakeValuation} {ctx : DivB3RefundCtx k} (hctx : ctx.Valid V)
    (f₀ : Base → ℝ → ℝ)
    (href_in_f₀ : ∀ l ∈ ctx.refundTitles, ∃ b : Base, f₀ b = ctx.refund l)
    {d_Γ d_τ d_r : ℕ}
    (hd_pow : 1 / ctx.d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / ctx.τnext ≤ (k : ℝ) ^ d_τ)
    (hr_pow : 1 / ctx.rstar ≤ (k : ℝ) ^ d_r) :
    StepB3Spec V ctx.U ctx.pos ctx.d_min f₀
      (concreteDivB3Refund (Color := Color) ctx)
      (MeasuredRefundPost (Color := Color) d_Γ d_τ d_r V ctx)
      (divB3RefundEPlus ctx)
      (b3PolyC3 (divB3RefundCL d_Γ d_τ d_r) (divB3CR d_Γ))
      (b3RefundPolyCL (divB3RefundCL d_Γ d_τ d_r) (divB3CR d_Γ) * k ^ 2 *
        ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) := by
  intro inp hOK hnone hU_set hf0_step hQ_step hQ_01 hq_int hgap hsplit
  have hbase := concreteDivB3Refund_step_spec (Color := Color) hctx f₀ href_in_f₀
    hd_pow hτ_pow hr_pow inp hOK hnone hU_set hf0_step hQ_step hQ_01 hq_int hgap hsplit
  refine hbase.mono fun out m hm => ⟨⟨hm.1, hOK, hU_set, ?_⟩, hm.2⟩
  intro i f hfe
  let recU := rpieceListToRChart inp.chart
  let segs := recU.map PriceGrid.RSeg.seg
  let b3Inp := divB3RefundToMGInput ctx inp
  obtain ⟨hokU, hrecU_set⟩ := rpieceListToRChart_ok_and_set hOK
  have hmeas_U : MeasurableSet ctx.U := by
    rw [← hU_set]; exact PhysicalDivision.measurableSet_chartSet _
  have hsegs_disj : segs.Pairwise (fun s t => Disjoint s.toSet t.toSet) := by
    rw [List.pairwise_map]; exact hokU.disj
  have hsegs_val : ∀ s ∈ segs, s.Valid := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hokU.valid r hr
  have hsegs_union : (⋃ s ∈ segs, s.toSet) = ctx.U := by
    rw [← hU_set, ← hrecU_set]
    ext x; simp [segs, recU, PriceGrid.RChart.toSet]
  have href_step_segs : ∀ l ∈ ctx.refundTitles, ∀ s ∈ segs, StepConstOn (ctx.refund l) s := by
    intro l hl s hs
    obtain ⟨b, hb⟩ := href_in_f₀ l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    intro x hx
    rw [← hb]
    exact hf0_step b p.1 (List.mem_map_of_mem hp) x hx
  have href_eqOn : ∀ l : Fin k, Set.EqOn (b3Inp.refund l) (ctx.refund l) ctx.U := by
    intro l x hx
    by_cases hl : l ∈ ctx.refundTitles
    · have hdef : b3Inp.refund l = canonStepFn segs (ctx.refund l) := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_left hl
      rw [hdef]
      rw [← hsegs_union] at hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact (canonStepFn_eq_on hsegs_disj (href_step_segs l hl)).1 s hs x hxs
    · have hdef : b3Inp.refund l = fun _ => 0 := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_right hl
      rw [hdef, hctx.refund_zero l hl x]
  have href_recU_all : ∀ l : Fin k, ∀ r ∈ recU, StepConstOn (b3Inp.refund l) r.seg := by
    intro l r hr
    by_cases hl : l ∈ ctx.refundTitles
    · have hdef : b3Inp.refund l = canonStepFn segs (ctx.refund l) := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_left hl
      rw [hdef]
      exact canonStepFn_stepConstOn hsegs_val hsegs_disj (href_step_segs l hl) r.seg
        (List.mem_map_of_mem hr)
    · have hdef : b3Inp.refund l = fun _ => 0 := by
        change (if l ∈ ctx.refundTitles then canonStepFn segs (ctx.refund l) else fun _ => 0) = _
        exact ite_eq_right hl
      rw [hdef]; intro _ _; rfl
  have href_int_eq : ∀ (i' l : Fin k),
      rchartStepInt recU (b3Inp.refund l) i' = ∫ x in ctx.U, ctx.refund l x ∂(V i').measure := by
    intro i' l
    rw [rchartStepInt_eq_setIntegral hokU (href_recU_all l) i', hrecU_set, hU_set,
      setIntegral_congr_fun hmeas_U (href_eqOn l)]
  have hvalU_eq : ∀ i' : Fin k, PriceGrid.RChart.rval recU i' = (V i').val ctx.U := by
    intro i'; rw [← hokU.val_eq i', hrecU_set, hU_set]; rfl
  change (if ctx.M₀.symm f ∈ ctx.pos then ctx.A₀ i f else min (ctx.A₀ i f)
    (ctx.A₀ i (ctx.M₀ i) + rchartStepInt recU (b3Inp.refund (ctx.M₀ i)) i -
      rchartStepInt recU (b3Inp.refund f) i +
      ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
        (PriceGrid.RChart.rval recU i -
          ∑ l : Fin k, rchartStepInt recU (b3Inp.refund l) i))) = _
  split_ifs
  · rfl
  · rw [href_int_eq, href_int_eq, hvalU_eq]
    simp_rw [href_int_eq]
    exact min_eq_left (by linarith)


end UnconditionalPhysicalDivision

end LeanCubic.UpperBound.DivisionToolkitV2
