import LeanCubic.UpperBound.OracleBridge
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2

/-!
# The last scale, step 2c: lifting unit outcomes to charts, and open-edge payments

## Part 1: the physical-chart lifter (`liftUnitOutcomeToChart`, `liftUnitOutcomeToChart_spec`)

A unit-window last-scale tree runs on the remaining chart `st.rem` of a tightened state through
`relabel buyers ∘ liftToChart`. Its slot lists become physical sub-charts of `st.rem`:

* a slot `(a, b]` becomes the chart segment `slotSeg` `[a, b)` (or `[a, 1]` when nonempty with
  `b = 1`), which keeps disjointness and every value and turns a partition of `(0, 1]` into a
  partition of `[0, 1]` (`segSet_eq_Icc`);
* the nonempty slots are sorted (`unitChart`), restricted to `st.rem` (`physPiece`), and joined with
  the pre-grants of the tightened state (`chartUnion`, a canonical sorted union);
* refunds and measured statistics are re-indexed to the sorted slots (`reidx`) and lifted by
  `liftStepFn`, so step integrals and logical-atom counts carry over (`C_atom = 10`);
* the physical tail or unspent bank is read with `evalConcatRestrictSegVals`
  (`2 k` queries per slot, independent of `bank.segs.length`).

The result satisfies `OutcomeSem 84 19000 4 10` on the original bank and scores within
`3 q₀ + 2 k L` queries, where `L` bounds the number of slots read, and it has the shape of a unit
outcome satisfying any extra predicate (`SameShape`, `halvesDegree_of_sameShape`,
`deletes_of_sameShape`).

## Part 2: open-edge payments and the exits of the fine branch

* `payClosedComparisonsSlot_spec_len`: Lemma A.3 on slot pools, as in the toolkit, plus the bound
  `piece.length ≤ otherSlots.length + 2` on a discrepant piece.
* `compactExit`, `compactExit_valid`: a failed reading becomes a measured division on the saved
  account whose unspent bank has `1 + 2 |pool|` slots (narrow the piece to one slot, subtract it
  from the pool with `poolMinus`).
* `payOpen`, `payOpen_spec`: an open-edge payment (`O(|G| + k |pool|)` queries, `payOpenBound`)
  that deletes designated incidences, splits along a nonelementary subgraph, or divides on the
  saved account.
* `fundedExchangeOpen`, `fundedExchangeOpen_spec`: the funded signed exchange of Lemma C.5 paid on
  open edges; a continuation halves the degree of a title of positive degree (`HalvesDegree`).
* `payMarksOpen`, `payMarksOpen_spec`: the unfunded branch; the fine-stock marks are paid on the
  reserve by `LastScale.fine_stock_marks_payable`, deleting exactly the marks.
* `refundedExit_valid` and `twoCrop_rates`: the measured division with constant refunds, and the
  rate algebra of Lemma A.2 (refund at most the withdrawal, residual at least `θ / 2`, a crop share
  of range at least `θ / 2`).

Not in this module: the fine layout of Sections F.2 and F.4 (working slots, face marks, window
checks, Lemma C.2 nominations), the Lemma F.1 audit producing the discrepancies `D̂`, the anchor
marks with the Lemma C.4 rebalancing, and the assembly `runFineCalibrated` from
`CalibratedLastState.fine`.
-/

namespace LeanCubic.UpperBound.OracleLastStep2c

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: From slot lists on the unit window to physical sub-charts -/

/-! ### Canonical charts and disjoint unions -/

/-- Whether a chart segment is a nonempty set. -/
noncomputable def segNonempty (s : ChartSeg) : Bool :=
  decide (s.a < s.b) || s.rc

lemma segNonempty_true_iff {s : ChartSeg} (hs : s.Valid) :
    segNonempty s = true ↔ s.a ∈ s.toSet := by
  unfold segNonempty ChartSeg.toSet
  rcases hrc : s.rc with _ | _
  · simp only [Bool.or_false, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, mem_Ico, le_refl,
      true_and]
  · simp only [Bool.or_true, ↓reduceIte, mem_Icc, le_refl, hs.2.1, and_self]

lemma toSet_eq_empty_of_segNonempty_false {s : ChartSeg}
    (h : segNonempty s = false) : s.toSet = ∅ := by
  unfold segNonempty at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
  unfold ChartSeg.toSet
  simp only [h.2, Bool.false_eq_true, ↓reduceIte]
  exact Ico_eq_empty (not_lt.mpr h.1)

/-- Two valid, nonempty, disjoint segments ordered by left ends are `Precedes`-ordered. -/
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

/-- A list of valid, nonempty, pairwise disjoint segments sorted by left ends is a valid chart. -/
lemma pairwise_precedes_of_sorted :
    ∀ (M : List ChartSeg),
      (∀ s ∈ M, s.Valid ∧ segNonempty s = true) →
      M.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) →
      M.Pairwise (fun s₁ s₂ => s₁.a ≤ s₂.a) →
      M.Pairwise ChartSeg.Precedes
  | [], _, _, _ => List.Pairwise.nil
  | s :: ms, hvm, hdm, hom => by
      rcases List.pairwise_cons.mp hdm with ⟨hd_head, hd_tail⟩
      rcases List.pairwise_cons.mp hom with ⟨ho_head, ho_tail⟩
      have hs_ok := hvm s List.mem_cons_self
      have hms_ok : ∀ t ∈ ms, t.Valid ∧ segNonempty t = true :=
        fun t ht => hvm t (List.mem_cons_of_mem _ ht)
      refine List.pairwise_cons.mpr ⟨?_, pairwise_precedes_of_sorted ms hms_ok hd_tail ho_tail⟩
      intro t ht
      exact precedes_of_le_a_disjoint hs_ok.1 (hms_ok t ht).1 hs_ok.2 (hms_ok t ht).2
        (ho_head t ht) (hd_head t ht)

/-- Union of `toSet` over a list of chart segments. -/
def segListSet (L : List ChartSeg) : Set ℝ :=
  ⋃ s ∈ L, s.toSet

lemma segListSet_append (L₁ L₂ : List ChartSeg) :
    segListSet (L₁ ++ L₂) = segListSet L₁ ∪ segListSet L₂ := by
  ext x; simp [segListSet, or_and_right, exists_or]

/-- Canonical chart of a list of disjoint valid segments: drop empty segments, sort by left end. -/
noncomputable def canonicalizeChart (L : List ChartSeg) : Chart :=
  ⟨(L.filter segNonempty).insertionSort (fun s₁ s₂ => s₁.a ≤ s₂.a)⟩

lemma canonicalizeChart_toSet (L : List ChartSeg) :
    (canonicalizeChart L).toSet = segListSet L := by
  change segListSet _ = _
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
    · rw [toSet_eq_empty_of_segNonempty_false hne] at hx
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
  have hdF : F.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) := hd.filter _
  have hdS : S.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) :=
    hdF.perm hperm.symm (fun {_ _} h => h.symm)
  have hordS : S.Pairwise (fun s₁ s₂ => s₁.a ≤ s₂.a) :=
    List.pairwise_insertionSort (r := fun s₁ s₂ : ChartSeg => s₁.a ≤ s₂.a) F
  exact ⟨fun s hs => (hvS s hs).1, pairwise_precedes_of_sorted S hvS hdS hordS⟩

/-- Union of two disjoint valid charts, as a valid chart. -/
noncomputable def chartUnion (C₁ C₂ : Chart) : Chart :=
  canonicalizeChart (C₁.segs ++ C₂.segs)

lemma chartUnion_toSet (C₁ C₂ : Chart) :
    (chartUnion C₁ C₂).toSet = C₁.toSet ∪ C₂.toSet := by
  unfold chartUnion
  rw [canonicalizeChart_toSet, segListSet_append]
  rfl

lemma chartUnion_valid {C₁ C₂ : Chart} (h₁ : C₁.Valid) (h₂ : C₂.Valid)
    (hd : Disjoint C₁.toSet C₂.toSet) : (chartUnion C₁ C₂).Valid := by
  have hv : ∀ s ∈ C₁.segs ++ C₂.segs, s.Valid := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact h₁.1 s h
    · exact h₂.1 s h
  refine canonicalizeChart_valid hv (List.pairwise_append.mpr ⟨?_, ?_, ?_⟩)
  · exact h₁.2.imp fun hp => hp.disjoint
  · exact h₂.2.imp fun hp => hp.disjoint
  · intro s₁ hs₁ s₂ hs₂
    refine hd.mono ?_ ?_
    · intro x hx; exact Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hx⟩
    · intro x hx; exact Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hx⟩

/-! ### The chart segment of a slot -/

/-- The chart segment of a slot `(a, b]`: `[a, b)`, or `[a, 1]` for a nonempty slot ending at `1`.
Moving the closed end from the right to the left preserves disjointness and the value of every
nonatomic measure, and it turns a partition of `(0, 1]` into a partition of `[0, 1]`. -/
noncomputable def slotSeg (S : CakeSlot) : ChartSeg :=
  ⟨S.leftEnd, S.rightEnd, decide (S.leftEnd < S.rightEnd ∧ S.rightEnd = 1)⟩

lemma slotSeg_valid (S : CakeSlot) : (slotSeg S).Valid := ⟨S.hLeft, S.hLe, S.hRight⟩

lemma slotSeg_val (v : CakeValuation) (S : CakeSlot) :
    v.val (slotSeg S).toSet = v.val S.toSet := by
  rw [ChartSeg.val_toSet v (show (slotSeg S).a ≤ (slotSeg S).b from S.hLe)]
  exact (LastScale.val_Ioc_eq_val_Icc v S.hLe).symm

lemma mem_slotSeg {S : CakeSlot} {x : ℝ} (hx : x ∈ (slotSeg S).toSet) :
    S.leftEnd ≤ x ∧ x ≤ S.rightEnd ∧ (x = S.rightEnd → S.leftEnd < S.rightEnd ∧ S.rightEnd = 1) := by
  unfold slotSeg ChartSeg.toSet at hx
  dsimp only at hx
  split_ifs at hx with hrc
  · exact ⟨hx.1, hx.2, fun _ => of_decide_eq_true hrc⟩
  · exact ⟨hx.1, hx.2.le, fun h => absurd h hx.2.ne⟩

lemma Ico_subset_slotSeg (S : CakeSlot) : Set.Ico S.leftEnd S.rightEnd ⊆ (slotSeg S).toSet := by
  intro x hx
  unfold slotSeg ChartSeg.toSet
  dsimp only
  split_ifs
  · exact ⟨hx.1, hx.2.le⟩
  · exact hx

lemma slotSeg_disjoint {S₁ S₂ : CakeSlot} (h : Disjoint S₁.toSet S₂.toSet) :
    Disjoint (slotSeg S₁).toSet (slotSeg S₂).toSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a₁, b₁, e₁⟩ := mem_slotSeg hx₁
  obtain ⟨a₂, b₂, e₂⟩ := mem_slotSeg hx₂
  -- both slots are nonempty and overlap near `x`
  have hne₁ : S₁.leftEnd < S₁.rightEnd := by
    rcases eq_or_lt_of_le b₁ with h1 | h1
    · exact (e₁ h1).1
    · linarith
  have hne₂ : S₂.leftEnd < S₂.rightEnd := by
    rcases eq_or_lt_of_le b₂ with h1 | h1
    · exact (e₂ h1).1
    · linarith
  -- a common point of the two half-open slots
  set lo := max S₁.leftEnd S₂.leftEnd
  set hi := min S₁.rightEnd S₂.rightEnd
  have hlohi : lo < hi := by
    rcases lt_or_eq_of_le b₁ with h1 | h1
    · rcases lt_or_eq_of_le b₂ with h2 | h2
      · exact lt_of_le_of_lt (max_le a₁ a₂) (lt_min h1 h2)
      · -- `x = S₂.rightEnd = 1`
        have h21 := (e₂ h2).2
        have hx1 : x = 1 := h2.trans h21
        have : S₁.rightEnd ≤ 1 := S₁.hRight
        linarith
    · have h11 := (e₁ h1).2
      have hx1 : x = 1 := h1.trans h11
      rcases lt_or_eq_of_le b₂ with h2 | h2
      · have : S₂.rightEnd ≤ 1 := S₂.hRight
        linarith
      · have h21 := (e₂ h2).2
        refine lt_of_lt_of_le (max_lt hne₁ ?_) (le_min le_rfl ?_)
        · rw [h11, ← h21]; exact hne₂
        · rw [h11, h21]
  have hmem₁ : hi ∈ S₁.toSet := ⟨lt_of_le_of_lt (le_max_left _ _) hlohi, min_le_left _ _⟩
  have hmem₂ : hi ∈ S₂.toSet := ⟨lt_of_le_of_lt (le_max_right _ _) hlohi, min_le_right _ _⟩
  exact Set.disjoint_left.mp h hmem₁ hmem₂

/-- Union of the chart segments of a slot list. -/
noncomputable def segSet (L : List CakeSlot) : Set ℝ :=
  ⋃ S ∈ L, (slotSeg S).toSet

lemma segSet_nil : segSet [] = ∅ := by simp [segSet]

lemma segSet_cons (S : CakeSlot) (L : List CakeSlot) :
    segSet (S :: L) = (slotSeg S).toSet ∪ segSet L := by
  ext x; simp [segSet]

lemma segSet_append (L₁ L₂ : List CakeSlot) :
    segSet (L₁ ++ L₂) = segSet L₁ ∪ segSet L₂ := by
  ext x; simp [segSet, or_and_right, exists_or]

lemma segSet_singleton (S : CakeSlot) : segSet [S] = (slotSeg S).toSet := by
  simp [segSet]

lemma measurableSet_segSet (L : List CakeSlot) : MeasurableSet (segSet L) := by
  induction L with
  | nil => simp [segSet]
  | cons S rest ih =>
      rw [segSet_cons]
      exact (slotSeg S).measurableSet_toSet.union ih

lemma segSet_subset_Icc (L : List CakeSlot) : segSet L ⊆ Set.Icc 0 1 := by
  intro x hx
  simp only [segSet, mem_iUnion, exists_prop] at hx
  obtain ⟨S, -, hxS⟩ := hx
  obtain ⟨h1, h2, -⟩ := mem_slotSeg hxS
  exact ⟨S.hLeft.trans h1, h2.trans S.hRight⟩

lemma segSet_disjoint {L₁ L₂ : List CakeSlot}
    (h : Disjoint (slotListSet L₁) (slotListSet L₂)) : Disjoint (segSet L₁) (segSet L₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [segSet, mem_iUnion, exists_prop] at hx₁ hx₂
  obtain ⟨S₁, hS₁, hx₁⟩ := hx₁
  obtain ⟨S₂, hS₂, hx₂⟩ := hx₂
  have hd : Disjoint S₁.toSet S₂.toSet :=
    h.mono (fun y hy => Set.mem_iUnion₂.mpr ⟨S₁, hS₁, hy⟩)
      (fun y hy => Set.mem_iUnion₂.mpr ⟨S₂, hS₂, hy⟩)
  exact Set.disjoint_left.mp (slotSeg_disjoint hd) hx₁ hx₂

lemma val_segSet (v : CakeValuation) :
    ∀ {L : List CakeSlot}, SlotsDisjoint L → v.val (segSet L) = v.val (slotListSet L)
  | [], _ => by simp [segSet]
  | S :: rest, hpw => by
      obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
      have hd₁ : Disjoint (slotSeg S).toSet (segSet rest) := by
        rw [Set.disjoint_left]
        intro x hxS hxr
        simp only [segSet, mem_iUnion, exists_prop] at hxr
        obtain ⟨T, hT, hxT⟩ := hxr
        exact Set.disjoint_left.mp (slotSeg_disjoint (hhead T hT)) hxS hxT
      have hd₂ : Disjoint S.toSet (slotListSet rest) := by
        rw [Set.disjoint_left]
        intro x hxS hxr
        simp only [slotListSet, mem_iUnion, exists_prop] at hxr
        obtain ⟨T, hT, hxT⟩ := hxr
        exact Set.disjoint_left.mp (hhead T hT) hxS hxT
      rw [segSet_cons, slotListSet_cons, v.val_union_disjoint hd₁ (measurableSet_segSet rest),
        v.val_union_disjoint hd₂ (measurableSet_slotListSet rest), slotSeg_val, val_segSet v hrest]

/-- A strict upper bound of `x` below every slot start beyond `x` (and below `1`). -/
noncomputable def nextStart (x : ℝ) : List CakeSlot → ℝ
  | [] => 1
  | S :: L => if x < S.leftEnd then min S.leftEnd (nextStart x L) else nextStart x L

lemma nextStart_spec {x : ℝ} (hx : x < 1) :
    ∀ L : List CakeSlot, x < nextStart x L ∧ nextStart x L ≤ 1 ∧
      ∀ S ∈ L, x < S.leftEnd → nextStart x L ≤ S.leftEnd
  | [] => ⟨hx, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | S :: L => by
      obtain ⟨h1, h2, h3⟩ := nextStart_spec hx L
      unfold nextStart
      split_ifs with hS
      · refine ⟨lt_min hS h1, (min_le_right _ _).trans h2, fun T hT hxT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (h3 T hT hxT)
      · refine ⟨h1, h2, fun T hT hxT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · exact absurd hxT hS
        · exact h3 T hT hxT

/-- A slot list covering `(0, 1]` has chart segments covering `[0, 1]`. -/
lemma segSet_eq_Icc {L : List CakeSlot} (h : slotListSet L = Set.Ioc 0 1) :
    segSet L = Set.Icc 0 1 := by
  refine (segSet_subset_Icc L).antisymm fun x hx => ?_
  have hmem : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∃ S ∈ L, y ∈ S.toSet := by
    intro y hy
    rw [← h] at hy
    simpa [slotListSet] using hy
  simp only [segSet, mem_iUnion, exists_prop]
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · obtain ⟨S, hS, hyS⟩ := hmem 1 ⟨zero_lt_one, le_rfl⟩
    have hb : S.rightEnd = 1 := le_antisymm S.hRight hyS.2
    refine ⟨S, hS, ?_⟩
    rw [hx1]
    unfold slotSeg ChartSeg.toSet
    dsimp only
    rw [ite_eq_left (decide_eq_true ⟨hb ▸ hyS.1, hb⟩)]
    exact ⟨hyS.1.le, hb ▸ le_rfl⟩
  · obtain ⟨hy₁, hy₂, hy₃⟩ := nextStart_spec hx1 L
    set y := nextStart x L
    have hz : (x + y) / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith⟩
    obtain ⟨S, hS, hzS⟩ := hmem _ hz
    have ha : S.leftEnd ≤ x := by
      by_contra hlt
      push Not at hlt
      have := hy₃ S hS hlt
      have := hzS.1
      linarith
    refine ⟨S, hS, Ico_subset_slotSeg S ⟨ha, ?_⟩⟩
    have := hzS.2
    linarith

/-! ### Sorted unit charts of slot lists -/

/-- Indices of the nonempty slots of `L`, sorted by left end. -/
noncomputable def sortIdx (L : List CakeSlot) : List (Fin L.length) :=
  ((List.finRange L.length).filter (fun r => decide ((L.get r).leftEnd < (L.get r).rightEnd))).insertionSort
    (fun r r' => (L.get r).leftEnd ≤ (L.get r').leftEnd)

lemma sortIdx_perm (L : List CakeSlot) :
    (sortIdx L).Perm
      ((List.finRange L.length).filter (fun r => decide ((L.get r).leftEnd < (L.get r).rightEnd))) :=
  List.perm_insertionSort _ _

lemma mem_sortIdx {L : List CakeSlot} {r : Fin L.length} :
    r ∈ sortIdx L ↔ (L.get r).leftEnd < (L.get r).rightEnd := by
  rw [(sortIdx_perm L).mem_iff, List.mem_filter]
  simp

lemma sortIdx_nodup (L : List CakeSlot) : (sortIdx L).Nodup :=
  (sortIdx_perm L).nodup_iff.mpr ((List.nodup_finRange _).filter _)

lemma sortIdx_length_le (L : List CakeSlot) : (sortIdx L).length ≤ L.length := by
  rw [(sortIdx_perm L).length_eq]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

/-- The unit chart of a slot list: the chart segments of its nonempty slots, sorted. -/
noncomputable def unitChart (L : List CakeSlot) : Chart :=
  ⟨(sortIdx L).map (fun r => slotSeg (L.get r))⟩

lemma unitChart_length (L : List CakeSlot) : (unitChart L).segs.length = (sortIdx L).length := by
  simp [unitChart]

lemma unitChart_length_le (L : List CakeSlot) : (unitChart L).segs.length ≤ L.length :=
  (unitChart_length L).trans_le (sortIdx_length_le L)

lemma unitChart_valid {L : List CakeSlot} (hL : SlotsDisjoint L) : (unitChart L).Valid := by
  have hv : ∀ s ∈ (unitChart L).segs, s.Valid ∧ segNonempty s = true := by
    intro s hs
    simp only [unitChart, List.mem_map] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    refine ⟨slotSeg_valid _, ?_⟩
    have h := mem_sortIdx.mp hr
    unfold segNonempty slotSeg
    simp only [List.get_eq_getElem] at h
    simp [h]
  have hd : (unitChart L).segs.Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) := by
    simp only [unitChart]
    rw [List.pairwise_map]
    refine (sortIdx_nodup L).imp_of_mem fun {r r'} _ _ hne => slotSeg_disjoint ?_
    rcases lt_or_gt_of_ne (fun h : r.1 = r'.1 => hne (Fin.ext h)) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hL r.1 r'.1 r.2 r'.2 hlt
    · exact (List.pairwise_iff_getElem.mp hL r'.1 r.1 r'.2 r.2 hlt).symm
  have ho : (unitChart L).segs.Pairwise (fun s₁ s₂ => s₁.a ≤ s₂.a) := by
    simp only [unitChart]
    rw [List.pairwise_map]
    exact List.pairwise_insertionSort (r := fun r r' : Fin L.length =>
      (L.get r).leftEnd ≤ (L.get r').leftEnd) _
  exact ⟨fun s hs => (hv s hs).1, pairwise_precedes_of_sorted _ hv hd ho⟩

lemma unitChart_toSet (L : List CakeSlot) : (unitChart L).toSet = segSet L := by
  ext x
  simp only [unitChart, Chart.toSet, segSet, List.mem_map, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨r, -, rfl⟩, hx⟩
    exact ⟨L.get r, List.get_mem L r, hx⟩
  · rintro ⟨S, hS, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
    have hne : L[i].leftEnd < L[i].rightEnd := by
      obtain ⟨h1, h2, h3⟩ := mem_slotSeg hx
      rcases eq_or_lt_of_le h2 with h | h
      · exact (h3 h).1
      · linarith
    exact ⟨slotSeg (L.get ⟨i, hi⟩), ⟨⟨i, hi⟩, mem_sortIdx.mpr hne, rfl⟩, hx⟩


/-! ### Re-indexed step functions -/

lemma sum_map_filter_eq {α : Type*} (p : α → Bool) (F : α → ℝ) :
    ∀ (l : List α), (∀ x ∈ l, p x = false → F x = 0) →
      ((l.filter p).map F).sum = (l.map F).sum
  | [], _ => rfl
  | x :: l, h => by
      have ih := sum_map_filter_eq p F l (fun y hy => h y (List.mem_cons_of_mem x hy))
      cases hx : p x
      · rw [List.filter_cons_of_neg (by simp [hx]), ih, List.map_cons, List.sum_cons,
          h x List.mem_cons_self hx, zero_add]
      · rw [List.filter_cons_of_pos hx, List.map_cons, List.sum_cons, ih, List.map_cons,
          List.sum_cons]

/-- A step function on the slots of `L`, read on the sorted unit chart of `L`. -/
noncomputable def reidx (L : List CakeSlot) (f : Fin L.length → ℝ) : StepFn (unitChart L) :=
  fun p => f ((sortIdx L).get (p.cast (unitChart_length L)))

lemma stepIntegral_reidx (v : CakeValuation) (L : List CakeSlot) (f : Fin L.length → ℝ) :
    stepIntegral (unitChart L) (reidx L f) v = slotStepIntegral L f v := by
  set F : Fin L.length → ℝ := fun r => f r * v.val (L.get r).toSet with hF
  have h1 : stepIntegral (unitChart L) (reidx L f) v =
      ∑ i : Fin (sortIdx L).length, F ((sortIdx L).get i) := by
    unfold stepIntegral
    refine Fintype.sum_equiv (finCongr (unitChart_length L)) _ _ fun p => ?_
    simp only [reidx, hF, finCongr_apply]
    congr 1
    have : (unitChart L).segs.get p = slotSeg (L.get ((sortIdx L).get (p.cast (unitChart_length L)))) := by
      rcases p with ⟨p, hp⟩
      simp only [unitChart, List.get_eq_getElem, List.getElem_map]
      rfl
    rw [this, slotSeg_val]
  rw [h1]
  have h2 : ∑ i : Fin (sortIdx L).length, F ((sortIdx L).get i) = ((sortIdx L).map F).sum := by
    rw [← Fin.sum_univ_fun_getElem]; rfl
  rw [h2, ((sortIdx_perm L).map F).sum_eq, sum_map_filter_eq _ F _ ?_, ← Fin.sum_univ_def]
  · rfl
  · intro r _ hr
    simp only [decide_eq_false_iff_not, not_lt] at hr
    have he : (L.get r).toSet = ∅ := (CakeSlot.toSet_eq_empty_iff _).mpr (le_antisymm (L.get r).hLe hr)
    have h0 : v.val (L.get r).toSet = 0 := by rw [he]; exact CakeValuation.val_empty v
    simp only [hF]
    rw [h0, mul_zero]

/-- Lifting commutes with pointwise operations on families of step functions. -/
lemma liftStepFn_pointwise {ι : Type*} (bank C : Chart) (F : (ι → ℝ) → ℝ) (f : ι → StepFn C) :
    (fun idx => F (fun b => liftStepFn bank C (f b) idx)) =
      liftStepFn bank C (fun r => F (fun b => f b r)) := by
  funext idx
  simp only [OracleBridge.liftStepFn_eq_liftBlock]

/-! ### Physical pieces on the remaining chart -/

/-- The physical piece of a slot list on the remaining chart `rem`. -/
noncomputable abbrev physPiece (rem : Chart) (L : List CakeSlot) : Chart :=
  restrictChart rem (unitChart L)

lemma physPiece_valid {rem : Chart} (hrem : rem.Valid) {L : List CakeSlot} (hL : SlotsDisjoint L) :
    (physPiece rem L).Valid :=
  restrictChart_valid hrem (unitChart_valid hL)

lemma physPiece_toSet (rem : Chart) (L : List CakeSlot) :
    (physPiece rem L).toSet = rem.toSet ∩ segSet L := by
  rw [restrictChart_toSet, unitChart_toSet]

lemma val_physPiece (v : CakeValuation) (rem : Chart) {L : List CakeSlot} (hL : SlotsDisjoint L) :
    v.val (physPiece rem L).toSet = (rv v rem).val (slotListSet L) := by
  rw [restrictChart_val, unitChart_toSet, val_segSet _ hL]

lemma stepIntegral_physPiece (v : CakeValuation) {rem : Chart} (hrem : rem.Valid)
    {L : List CakeSlot} (hL : SlotsDisjoint L) (f : Fin L.length → ℝ) :
    stepIntegral (physPiece rem L) (liftStepFn rem (unitChart L) (reidx L f)) v =
      slotStepIntegral L f (rv v rem) := by
  rw [stepIntegral_liftStepFn v hrem (unitChart_valid hL), stepIntegral_reidx]

lemma concatRestrict_unitChart (rem : Chart) (L : List CakeSlot) :
    concatRestrict rem (unitChart L).segs = physPiece rem L := rfl

/-- The physical grant of a title: its pre-grant joined with its slots on the remaining chart. -/
noncomputable def physGrants {k : ℕ} (st : TightState k) (g : Fin k → List CakeSlot) (b : Fin k) :
    Chart :=
  chartUnion (st.preGrants b) (physPiece st.rem (g b))

/-- The partition facts behind the lifter: physical grants of a slot family `g` and the physical
piece of a slot list `R`, which together cover `(0, 1]`, partition the original bank. -/
lemma physGrants_facts {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {scores : Fin k → Fin k → ℝ}
    {st : TightState k} (hst : st.Valid V buyers G bank scores)
    {g : Fin k → List CakeSlot} {R : List CakeSlot}
    (hg : ∀ b, SlotsDisjoint (g b))
    (hgp : Pairwise fun b₁ b₂ : Fin k => Disjoint (slotListSet (g b₁)) (slotListSet (g b₂)))
    (hgR : ∀ b, Disjoint (slotListSet (g b)) (slotListSet R))
    (hcov : (⋃ b, slotListSet (g b)) ∪ slotListSet R = Set.Ioc 0 1) :
    (∀ b, (physGrants st g b).Valid) ∧
    (Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (physGrants st g b₁).toSet (physGrants st g b₂).toSet) ∧
    (∀ b, Disjoint (physGrants st g b).toSet (physPiece st.rem R).toSet) ∧
    (⋃ b, (physGrants st g b).toSet) ∪ (physPiece st.rem R).toSet = bank.toSet ∧
    (∀ (v : CakeValuation) b, v.val (physGrants st g b).toSet =
      v.val (st.preGrants b).toSet + (rv v st.rem).val (slotListSet (g b))) := by
  obtain ⟨hpreV, hremV, hpreD, hpreRem, hcover, -, -, -, -, -⟩ := hst
  have hset : ∀ b, (physGrants st g b).toSet = (st.preGrants b).toSet ∪ (st.rem.toSet ∩ segSet (g b)) :=
    fun b => by rw [physGrants, chartUnion_toSet, physPiece_toSet]
  have hpr : ∀ b, Disjoint (st.preGrants b).toSet (st.rem.toSet ∩ segSet (g b)) :=
    fun b => (hpreRem b).mono_right Set.inter_subset_left
  refine ⟨fun b => ?_, ?_, fun b => ?_, ?_, fun v b => ?_⟩
  · refine chartUnion_valid (hpreV b) (physPiece_valid hremV (hg b)) ?_
    rw [physPiece_toSet]; exact hpr b
  · intro b₁ b₂ hne
    rw [hset, hset]
    refine Disjoint.union_left (Disjoint.union_right (hpreD hne) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact (hpreRem b₁).mono_right Set.inter_subset_left
    · exact ((hpreRem b₂).mono_right Set.inter_subset_left).symm
    · exact ((segSet_disjoint (hgp hne)).mono Set.inter_subset_right Set.inter_subset_right)
  · rw [hset, physPiece_toSet]
    refine Disjoint.union_left ((hpreRem b).mono_right Set.inter_subset_left) ?_
    exact (segSet_disjoint (hgR b)).mono Set.inter_subset_right Set.inter_subset_right
  · -- covering
    set all : List CakeSlot := (List.finRange k).flatMap g ++ R
    have hall : slotListSet all = Set.Ioc 0 1 := by
      rw [slotListSet_append, slotListSet_flatMap, ← hcov]
      simp
    have hseg : segSet all = (⋃ b, segSet (g b)) ∪ segSet R := by
      rw [segSet_append]
      congr 1
      ext x
      simp only [segSet, List.mem_flatMap, List.mem_finRange, true_and, mem_iUnion, exists_prop]
      exact ⟨fun ⟨i, ⟨b, hb⟩, hx⟩ => ⟨b, i, hb, hx⟩, fun ⟨b, i, hb, hx⟩ => ⟨i, ⟨b, hb⟩, hx⟩⟩
    have hIcc := segSet_eq_Icc hall
    have hremsub : st.rem.toSet ⊆ Set.Icc 0 1 := hremV.subset_cake
    simp_rw [hset]
    rw [physPiece_toSet, Set.iUnion_union_distrib, Set.union_assoc, ← Set.inter_iUnion,
      ← Set.inter_union_distrib_left, ← hseg, hIcc, Set.inter_eq_left.mpr hremsub, hcover]
  · rw [hset, v.val_union_disjoint (hpr b) (st.rem.measurableSet_toSet.inter (measurableSet_segSet _)),
      ← physPiece_toSet, val_physPiece v st.rem (hg b)]


/-! ### The lifter -/

/-- Unit evidence lifted onto the physical piece of `L`. -/
noncomputable def liftEvidence {k : ℕ} (rem : Chart) (L : List CakeSlot) :
    UnitEvidence k L.length → TrialDivisionEvidence k (physPiece rem L)
  | .graph => .graph
  | .null => .null
  | .measured Q r i₁ i₂ => .measured (liftStepFn rem (unitChart L) (reidx L Q)) r i₁ i₂

lemma liftEvidence_valid {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    {rem : Chart} (hrem : rem.Valid) {L : List CakeSlot} (hL : SlotsDisjoint L)
    (hlen : L.length ≤ (1000 * (k + 2)) ^ 10)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (refund : Fin k → Fin L.length → ℝ)
    (ev : UnitEvidence k L.length)
    (hev : UnitEvidence.Valid (remProfile V buyers rem) id G_div L refund ev) :
    (liftEvidence rem L ev).Valid TrialToolkit.TK.c_gap_trial 10
      (fun b => liftStepFn rem (unitChart L) (reidx L (refund b))) G_div
      (fun a => V (buyers a)) := by
  have hC : (unitChart L).segs.length ≤ (1000 * (k + 2)) ^ 10 :=
    (unitChart_length_le L).trans hlen
  have hw : (fun r => 1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r) =
      liftStepFn rem (unitChart L) (reidx L (fun r => 1 - ∑ b : Fin k, refund b r)) := by
    funext idx; simp only [OracleBridge.liftStepFn_eq_liftBlock]; rfl
  have hres : ∀ a, stepIntegral (physPiece rem L)
      (fun r => 1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r)
        (V (buyers a)) =
      slotStepIntegral L (fun r => 1 - ∑ b : Fin k, refund b r) (remProfile V buyers rem (id a)) := by
    intro a; rw [hw]; exact stepIntegral_physPiece _ hrem hL _
  have hatoms := OracleBridge.numLogicalAtoms_liftStepFn_refund_le_ten rem (unitChart L)
    (fun b => reidx L (refund b)) hC
  cases ev with
  | graph =>
      obtain ⟨hpos, hne⟩ := hev
      exact ⟨fun a => (hres a).symm ▸ hpos a, hne, hatoms⟩
  | null =>
      obtain ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩⟩ := hev
      exact ⟨⟨a₀, (hres a₀).trans h0⟩, ⟨a₁, (hres a₁).symm ▸ h1⟩, hatoms⟩
  | measured Q r_range i₁ i₂ =>
      obtain ⟨hpos, hQ, hr, hgap⟩ := hev
      have hwQ : (fun r => (1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r) *
          liftStepFn rem (unitChart L) (reidx L Q) r) =
          liftStepFn rem (unitChart L) (reidx L (fun r => (1 - ∑ b : Fin k, refund b r) * Q r)) := by
        funext idx; simp only [OracleBridge.liftStepFn_eq_liftBlock]; rfl
      have hresQ : ∀ a, stepIntegral (physPiece rem L)
          (fun r => (1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r) *
            liftStepFn rem (unitChart L) (reidx L Q) r) (V (buyers a)) =
          slotStepIntegral L (fun r => (1 - ∑ b : Fin k, refund b r) * Q r)
            (remProfile V buyers rem (id a)) := by
        intro a; rw [hwQ]; exact stepIntegral_physPiece _ hrem hL _
      refine ⟨fun a => (hres a).symm ▸ hpos a, fun idx => ?_, ?_, ?_,
        OracleBridge.numLogicalAtoms_consStepFn_liftStepFn_le_ten rem (unitChart L) (reidx L Q)
          (fun b => reidx L (refund b)) hC⟩
      · rw [OracleBridge.liftStepFn_eq_liftBlock]; exact hQ _
      · have hc : ((TrialToolkit.TK.c_gap_trial : ℕ) : ℤ) = 19000 := by
          simp only [TrialToolkit.TK.c_gap_trial, Nat.cast_ofNat]
        rw [hc]; exact hr
      · show r_range ≤ |stepIntegral (physPiece rem L)
            (fun r => (1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r) *
              liftStepFn rem (unitChart L) (reidx L Q) r) (V (buyers i₁)) /
            stepIntegral (physPiece rem L)
              (fun r => 1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r)
              (V (buyers i₁)) -
          stepIntegral (physPiece rem L)
            (fun r => (1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r) *
              liftStepFn rem (unitChart L) (reidx L Q) r) (V (buyers i₂)) /
            stepIntegral (physPiece rem L)
              (fun r => 1 - ∑ b : Fin k, liftStepFn rem (unitChart L) (reidx L (refund b)) r)
              (V (buyers i₂))|
        rw [hresQ, hresQ, hres, hres]
        exact hgap

/-- Read the recorded values of the unit outcome's physical tail or unspent bank, and assemble the
physical trial outcome, with the pre-grants of the tightened state included. -/
noncomputable def liftUnitOutcome {n k : ℕ} (buyers : Fin k ↪ Fin n) (st : TightState k) :
    UnitLastOutcome k → RWTree n (TrialOutcome k)
  | .completion grants M => .pure (.completion (physGrants st grants) M)
  | .continuation grants tail _ G' newScores M' =>
      (evalConcatRestrictSegVals st.rem st.remVals buyers (unitChart [tail]).segs).map fun tv =>
        .continuation (physGrants st grants) (physPiece st.rem [tail]) tv G' newScores M'
  | .division preGrants rem _ preScores G_div M_acct refund w_star ev =>
      (evalConcatRestrictSegVals st.rem st.remVals buyers (unitChart rem).segs).map fun vals =>
        .division (physGrants st preGrants) (physPiece st.rem rem) vals preScores G_div M_acct
          (fun b => liftStepFn st.rem (unitChart rem) (reidx rem (refund b))) w_star
          (liftEvidence st.rem rem ev)

/-- Number of slots whose physical values `liftUnitOutcome` records. -/
def readLen {k : ℕ} : UnitLastOutcome k → ℕ
  | .completion _ _ => 0
  | .continuation _ _ _ _ _ _ => 1
  | .division _ rem _ _ _ _ _ _ _ => rem.length

/-- A trial outcome of the same kind as a unit outcome, with the same matching, graph, scores and
residual floor. -/
def SameShape {k : ℕ} : UnitLastOutcome k → TrialOutcome k → Prop
  | .completion _ M, .completion _ M₂ => M = M₂
  | .continuation _ _ _ G' ns M', .continuation _ _ _ G₂ ns₂ M₂ => G' = G₂ ∧ ns = ns₂ ∧ M' = M₂
  | .division _ _ _ ps G M _ w _, .division _ _ _ ps₂ G₂ M₂ _ w₂ _ =>
      ps = ps₂ ∧ G = G₂ ∧ M = M₂ ∧ w = w₂
  | _, _ => False

theorem liftUnitOutcome_spec {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (scores : Fin k → Fin k → ℝ)
    (st : TightState k) (hst : st.Valid V buyers G bank scores) (u : UnitLastOutcome k)
    (hu : u.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table) :
    RWTree.Spec V
      (fun out => OutcomeSem TrialToolkit.TK.c_r_trial TrialToolkit.TK.c_gap_trial
          TrialToolkit.TK.C_ref_trial 10 V buyers G bank scores out ∧ SameShape u out)
      (2 * k * readLen u) (liftUnitOutcome buyers st u) := by
  have hst' := hst
  obtain ⟨-, hremV, -, -, -, hvals, htable, -, -, -⟩ := hst'
  cases u with
  | completion grants M =>
      obtain ⟨hgd, hgp, hgu, hM, hfav⟩ := hu
      obtain ⟨f1, f2, -, f4, f5⟩ := physGrants_facts hst (R := []) hgd hgp
        (fun b => by simp) (by simpa using hgu)
      refine .pure ⟨⟨f1, f2, ?_, hM, fun a b hab => ?_⟩, rfl⟩
      · rw [physPiece_toSet, segSet_nil, Set.inter_empty, Set.union_empty] at f4; exact f4
      · rw [f5, f5, ← add_assoc, ← add_assoc, ← htable a b hab, ← htable a (M a) (hM a)]
        exact hfav a b hab
  | continuation grants tail tailVal G' newScores M' =>
      obtain ⟨hgd, hgp, hgt, hcov, htpos, -, hns, hsub, hlt, hM', hshort, hlead⟩ := hu
      have h1 : SlotsDisjoint [tail] := List.pairwise_singleton _ _
      obtain ⟨f1, f2, f3, f4, f5⟩ := physGrants_facts hst (R := [tail]) hgd hgp
        (fun b => by rw [slotListSet_singleton]; exact hgt b)
        (by rw [slotListSet_singleton]; exact hcov)
      have htv : ∀ a, (V (buyers a)).val (physPiece st.rem [tail]).toSet =
          (remProfile V buyers st.rem (id a)).val tail.toSet := fun a => by
        rw [val_physPiece _ _ h1, slotListSet_singleton]; rfl
      have hspec := evalConcatRestrictSegVals_spec V st.rem st.remVals buyers hremV hvals
        (unitChart [tail]).segs
      refine (hspec.map fun tv htvals => ?_).mono_budget ?_
      · refine ⟨⟨f1, physPiece_valid hremV h1, fun a => (htv a).symm ▸ htpos a, f2, f3, f4,
          fun a => htvals a, fun a b hab => ?_, hsub, hlt, hM', fun a => ?_,
          fun a b hab hnot => ?_⟩, rfl, rfl, rfl⟩
        · rw [hns a b hab, f5, ← add_assoc, ← htable a b (hsub hab)]; rfl
        · rw [htv]; exact hshort a
        · rw [htv, f5, f5, ← add_assoc, ← add_assoc, ← htable a b hab,
            ← htable a (M' a) (hsub (hM' a))]
          exact hlead a b hab hnot
      · exact Nat.mul_le_mul_left _ (unitChart_length_le [tail])
  | division preGrants rem remVals preScores G_div M_acct refund w_star ev =>
      obtain ⟨hpd, hremd, hpp, hpr, hcov, -, hps, hsub, hout, hrefnn, hw84, hw, hcard, hMacct,
        hshort, hev, hlen⟩ := hu
      obtain ⟨f1, f2, f3, f4, f5⟩ := physGrants_facts hst (R := rem) hpd hpp hpr hcov
      have hrv : ∀ a, (V (buyers a)).val (physPiece st.rem rem).toSet =
          (remProfile V buyers st.rem (id a)).val (slotListSet rem) := fun a => by
        rw [val_physPiece _ _ hremd]; rfl
      have hlift : ∀ (f : Fin rem.length → ℝ) a,
          stepIntegral (physPiece st.rem rem) (liftStepFn st.rem (unitChart rem) (reidx rem f))
            (V (buyers a)) = slotStepIntegral rem f (remProfile V buyers st.rem (id a)) :=
        fun f a => stepIntegral_physPiece _ hremV hremd f
      have hwfun : (fun r => 1 - ∑ b : Fin k,
          liftStepFn st.rem (unitChart rem) (reidx rem (refund b)) r) =
          liftStepFn st.rem (unitChart rem) (reidx rem (fun r => 1 - ∑ b : Fin k, refund b r)) := by
        funext idx; simp only [OracleBridge.liftStepFn_eq_liftBlock]; rfl
      have hspec := evalConcatRestrictSegVals_spec V st.rem st.remVals buyers hremV hvals
        (unitChart rem).segs
      refine (hspec.map fun vals hv => ?_).mono_budget ?_
      · refine ⟨⟨f1, physPiece_valid hremV hremd, f2, f3, f4, fun a => hv a,
          fun a b hab => ?_, hsub, fun a b hab hnot => ?_, fun b idx => ?_, ?_, fun idx => ?_,
          ?_, hMacct, fun a => ?_,
          liftEvidence_valid V buyers hremV hremd hlen G_div refund ev hev⟩, rfl, rfl, rfl, rfl⟩
        · rw [hps a b hab, f5, ← add_assoc, ← htable a b (hsub hab)]; rfl
        · obtain ⟨w, hw', hle⟩ := hout a b hab hnot
          refine ⟨w, hw', ?_⟩
          rw [hrv, f5, f5, ← add_assoc, ← add_assoc, ← htable a b hab, ← htable a w (hsub hw')]
          exact hle
        · show 0 ≤ liftStepFn st.rem (unitChart rem) (reidx rem (refund b)) idx
          rw [OracleBridge.liftStepFn_eq_liftBlock]; exact hrefnn _ _
        · simpa [TrialToolkit.TK.c_r_trial] using hw84
        · simp only [OracleBridge.liftStepFn_eq_liftBlock]; exact hw _
        · refine le_trans (Finset.card_le_card fun b hb => ?_) (by simpa [TrialToolkit.TK.C_ref_trial] using hcard)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          obtain ⟨idx, hidx⟩ := hb
          rw [OracleBridge.liftStepFn_eq_liftBlock] at hidx
          exact ⟨_, hidx⟩
        · have hfun : (fun a' b' => preScores a' b' + stepIntegral (physPiece st.rem rem)
              (liftStepFn st.rem (unitChart rem) (reidx rem (refund b'))) (V (buyers a'))) =
              (fun a' b' => preScores a' b' + slotStepIntegral rem (refund b')
                (remProfile V buyers st.rem (id a'))) := by
            funext a' b'; rw [hlift]
          rw [hfun, hwfun, hlift]
          exact hshort a
      · exact Nat.mul_le_mul_left _ (unitChart_length_le rem)

/-- **The physical-chart lifter.** Run a unit-window last-scale tree on the remaining chart of a
tightened state, then record the physical tail or unspent bank and prepend the pre-grants. -/
noncomputable def liftUnitOutcomeToChart {n k : ℕ} (buyers : Fin k ↪ Fin n) (st : TightState k)
    (t : RWTree k (UnitLastOutcome k)) : RWTree n (TrialOutcome k) :=
  (relabel buyers (liftToChart st.rem st.remVals t)).bind (liftUnitOutcome buyers st)

/-- **Specification of the lifter.** A unit-window tree on the remaining chart of a valid tightened
state that returns valid outcomes (relative to `st.table`) within `q₀` queries, reading at most `L`
slots afterwards, lifts to a trial tree whose outcomes satisfy `OutcomeSem` with `C_atom = 10` on the
original bank and scores, within `3 q₀ + 2 k L` queries. Every lifted outcome has the shape of a unit
outcome satisfying the extra predicate. -/
theorem liftUnitOutcomeToChart_spec {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (scores : Fin k → Fin k → ℝ)
    (st : TightState k) (hst : st.Valid V buyers G bank scores)
    (Extra : UnitLastOutcome k → Prop) (q₀ L : ℕ) (t : RWTree k (UnitLastOutcome k))
    (ht : RWTree.Spec (remProfile V buyers st.rem)
      (fun u => u.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table ∧ Extra u ∧
        readLen u ≤ L) q₀ t) :
    RWTree.Spec V
      (fun out => OutcomeSem TrialToolkit.TK.c_r_trial TrialToolkit.TK.c_gap_trial
          TrialToolkit.TK.C_ref_trial 10 V buyers G bank scores out ∧
        ∃ u, Extra u ∧ SameShape u out)
      (3 * q₀ + 2 * k * L) (liftUnitOutcomeToChart buyers st t) := by
  have hst' := hst
  obtain ⟨-, hremV, -, -, -, hvals, -, -, -, -⟩ := hst'
  have h1 := relabel_spec buyers V
    (liftToChart_spec (fun a => V (buyers a)) st.rem st.remVals hremV hvals ht)
  refine h1.bind fun u ⟨hu, hex, hlen⟩ => ?_
  refine ((liftUnitOutcome_spec V buyers G bank scores st hst u hu).mono_budget
    (Nat.mul_le_mul_left _ hlen)).mono_post fun out ⟨h, hs⟩ => ⟨h, u, hex, hs⟩


/-! ## Part 2: Open-edge payments with compact exits -/

/-- `payClosedComparisonsSlot_spec` with one more conjunct: a discrepant piece has at most
`otherSlots.length + 2` slots (the proof is the toolkit's, which already computes this bound). -/
theorem payClosedComparisonsSlot_spec_len {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation)
    (hk : 0 < k)
    (hCardB : Fintype.card Buyer = k)
    (rd : Buyer → Fin n)
    (i_ref : Buyer)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpw_pool : (runSlot :: otherSlots).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (bankVal : Buyer → ℝ) (runRefVal : ℝ)
    (hbankVal : ∀ i : Buyer, bankVal i = (V (rd i)).val (slotListSet (runSlot :: otherSlots)))
    (hbank_pos : ∀ i : Buyer, 0 < bankVal i)
    (hrunRef : runRefVal = (V (rd i_ref)).val runSlot.toSet)
    (hrun_pos : 0 < runRefVal)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (designated : Finset (Buyer × Title))
    (titleEquiv : Fin k ≃ Title)
    {h τ' : ℝ}
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / bankVal i) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hdesig_sub : designated ⊆ G.edges)
    (hdesig_slack : ∀ i l, (i, l) ∈ designated →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => A i' l' / bankVal i') M p i l)
    (hh_pos : 0 < h)
    (hτ'_pos : 0 < τ') :
    let B_set := slotListSet (runSlot :: otherSlots)
    let refBank := bankVal i_ref
    let b := paymentRefTailFrac h runRefVal refBank
    let e := paymentReadTol τ' b
    let P_len := otherSlots.length + 1
    0 < b ∧ 0 < e ∧
    RWTree.Spec V
      (fun out =>
        match out with
        | .verified grants tail openGrantVal tailVal =>
            (∀ l : Title, (grants l).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
            tail.toSet ⊆ runSlot.toSet ∧
            Pairwise (fun l₁ l₂ : Title => Disjoint (slotListSet (grants l₁)) (slotListSet (grants l₂))) ∧
            (∀ l : Title, Disjoint (slotListSet (grants l)) tail.toSet) ∧
            (⋃ l : Title, slotListSet (grants l)) ∪ tail.toSet = B_set ∧
            (∀ i : Buyer, tailVal i = (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              openGrantVal i l = (V (rd i)).val (slotListSet (grants l))) ∧
            (∀ i : Buyer, 0 < (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              (A i l + (V (rd i)).val (slotListSet (grants l))) -
                (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) ≤
                τ' * (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ designated →
              30 * (V (rd i)).val tail.toSet <
                (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
                  (A i l + (V (rd i)).val (slotListSet (grants l))))
        | .discrepant piece pieceVal i₁ i₂ =>
            piece.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
            slotListSet piece ⊆ B_set ∧
            (∀ i : Buyer, pieceVal i = (V (rd i)).val (slotListSet piece)) ∧
            e ≤ |pieceVal i₂ / bankVal i₂ - pieceVal i₁ / bankVal i₁| ∧
            piece.length ≤ otherSlots.length + 2)
      (1 + P_len + 3 * k + 2 * k * P_len + ∑ l : Title, ((G.readers l).image rd).card)
      (payClosedComparisonsSlot hk rd runSlot otherSlots bankVal runRefVal G p i_ref
        titleEquiv h τ') := by
  dsimp only
  set B_set := slotListSet (runSlot :: otherSlots)
  set refBank := bankVal i_ref
  set b := paymentRefTailFrac h runRefVal refBank
  set e := paymentReadTol τ' b
  set P_len := otherSlots.length + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hCardT : Fintype.card Title = k := (Fintype.card_congr titleEquiv).symm.trans (Fintype.card_fin k)
  have hrefBank_pos : 0 < refBank := hbank_pos i_ref
  have hrun_le_bank : runRefVal ≤ refBank := by
    rw [hrunRef]
    change (V (rd i_ref)).val runSlot.toSet ≤ bankVal i_ref
    rw [hbankVal i_ref]
    exact (V (rd i_ref)).val_mono (by dsimp [B_set]; rw [slotListSet_cons]; exact Set.subset_union_left)
  have hb_pos : 0 < b := by
    dsimp [b, paymentRefTailFrac]
    exact lt_min (lt_min (div_pos hh_pos (by norm_num)) (by norm_num))
      (div_pos (div_pos hrun_pos hrefBank_pos) zero_lt_two)
  have hb_le_h40 : b ≤ h / 40 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hb_le_40 : b ≤ 1 / 40 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hb_mul_le_run : b * refBank ≤ runRefVal := by
    have h1 : b ≤ (runRefVal / refBank) / 2 := min_le_right _ _
    have h2 : b * refBank ≤ ((runRefVal / refBank) / 2) * refBank :=
      mul_le_mul_of_nonneg_right h1 hrefBank_pos.le
    have h3 : ((runRefVal / refBank) / 2) * refBank = runRefVal / 2 := by
      field_simp [hrefBank_pos.ne']
    linarith
  have he_pos : 0 < e := by
    dsimp [e, paymentReadTol]
    have hm : 0 < min τ' 1 := lt_min hτ'_pos zero_lt_one
    positivity
  have he_le_b10 : e ≤ b / 10 := by
    dsimp [e, paymentReadTol]
    have : min τ' 1 ≤ 1 := min_le_right _ _
    nlinarith [hb_pos]
  have he_le_τb10 : e ≤ τ' * b / 10 := by
    dsimp [e, paymentReadTol]
    have : min τ' 1 ≤ τ' := min_le_left _ _
    nlinarith [hb_pos]
  refine ⟨hb_pos, he_pos, ?_⟩
  unfold payClosedComparisonsSlot
  set refFrac : Title → ℝ := fun l => p l + (1 - b - ∑ l' : Title, p l') / (k : ℝ)
  set quota : Fin k → ℝ := fun t => refFrac (titleEquiv t) * refBank
  have hrefFrac_nn : ∀ l : Title, 0 ≤ refFrac l := by
    intro l
    have hp0 := hp_supp.1 l
    have hsurp : 0 < 1 - b - ∑ l' : Title, p l' := by linarith
    dsimp [refFrac]
    exact add_nonneg hp0 (div_nonneg hsurp.le hk_pos.le)
  have hrefFrac_sum : ∑ l : Title, refFrac l = 1 - b := by
    dsimp [refFrac]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hCardT, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne']
    ring
  have hquota_nn : ∀ t : Fin k, 0 ≤ quota t :=
    fun t => mul_nonneg (hrefFrac_nn (titleEquiv t)) hrefBank_pos.le
  -- Step 1: Cut `x_tail` on `runSlot` (`1` query)
  have hrun_le_Icc : runRefVal ≤ (V (rd i_ref)).val (Set.Icc runSlot.leftEnd 1) := by
    rw [hrunRef]
    exact (V (rd i_ref)).val_mono (fun x hx => ⟨hx.1.le, hx.2.trans runSlot.hRight⟩)
  have hcut_spec : RWTree.Spec V
      (fun x_tail =>
        runSlot.leftEnd ≤ x_tail ∧ x_tail ≤ 1 ∧
        (V (rd i_ref)).val (runSlot.prefixAt x_tail).toSet = b * refBank)
      1
      (RWTree.cut (rd i_ref) runSlot.leftEnd (b * refBank) RWTree.pure) := by
    refine .cut runSlot.hLeft (runSlot.hLe.trans runSlot.hRight)
      (mul_pos hb_pos hrefBank_pos).le (hb_mul_le_run.trans hrun_le_Icc)
      fun x hLx hx1 hval => .pure ⟨hLx, hx1, ?_⟩
    have hclamp : runSlot.clamp x = min x runSlot.rightEnd := by
      unfold CakeSlot.clamp; exact max_eq_right (le_min hLx runSlot.hLe)
    by_cases hxR : x ≤ runSlot.rightEnd
    · have hc : runSlot.clamp x = x := by rw [hclamp, min_eq_left hxR]
      change (V (rd i_ref)).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc, LastScale.val_Ioc_eq_val_Icc (V (rd i_ref)) hLx, hval]
    · have hRx : runSlot.rightEnd ≤ x := le_of_not_ge hxR
      have hc : runSlot.clamp x = runSlot.rightEnd := by rw [hclamp, min_eq_right hRx]
      change (V (rd i_ref)).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc]
      apply le_antisymm _ (hrunRef ▸ hb_mul_le_run)
      rw [← hval, ← LastScale.val_Ioc_eq_val_Icc (V (rd i_ref)) hLx]
      exact (V (rd i_ref)).val_mono (Set.Ioc_subset_Ioc le_rfl hRx)
  -- Budget split: `1 + ((P_len + k) + (k + (q_open + (P_len + 1) * k)))`
  set q_open := (∑ l : Title, ((G.readers l).image rd).card) + k * P_len
  have hbud_total :
      1 + ((P_len + k) + (k + (q_open + (P_len + 1) * k))) ≤
        1 + P_len + 3 * k + 2 * k * P_len + ∑ l : Title, ((G.readers l).image rd).card := by
    dsimp [q_open]; nlinarith
  refine (hcut_spec.bind fun x_tail ⟨_, _, htail_ref⟩ => ?_).mono_budget hbud_total
  set tailSlot := runSlot.prefixAt x_tail
  set remRun := runSlot.suffixAt x_tail
  set remPool : List CakeSlot := remRun :: otherSlots
  obtain ⟨hdisj_run_other, hpw_other⟩ := List.pairwise_cons.mp hpw_pool
  have hPR_disj : Disjoint tailSlot.toSet remRun.toSet :=
    cakeSlot_prefix_suffix_disjoint runSlot x_tail
  have hPR_union : tailSlot.toSet ∪ remRun.toSet = runSlot.toSet :=
    cakeSlot_prefix_suffix_union runSlot x_tail
  have htail_sub_run : tailSlot.toSet ⊆ runSlot.toSet := by
    rw [← hPR_union]; exact Set.subset_union_left
  have hrem_sub_run : remRun.toSet ⊆ runSlot.toSet := by
    rw [← hPR_union]; exact Set.subset_union_right
  have hpw_remPool : remPool.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    List.pairwise_cons.mpr ⟨fun T hT => (hdisj_run_other T hT).mono_left hrem_sub_run, hpw_other⟩
  have hdisj_rem_tail : Disjoint (slotListSet remPool) tailSlot.toSet := by
    rw [slotListSet_cons]
    refine Disjoint.union_left hPR_disj.symm ?_
    rw [Set.disjoint_left]
    intro y hyO hyT
    simp only [slotListSet, Set.mem_iUnion] at hyO
    rcases hyO with ⟨S, hS, hyS⟩
    exact Set.disjoint_left.mp ((hdisj_run_other S hS).mono_left htail_sub_run) hyT hyS
  have hunion_rem_tail : slotListSet remPool ∪ tailSlot.toSet = B_set := by
    dsimp [B_set, remPool]
    rw [slotListSet_cons, slotListSet_cons, Set.union_right_comm, Set.union_comm remRun.toSet,
      hPR_union]
  have hremPool_ref : (V (rd i_ref)).val (slotListSet remPool) = (1 - b) * refBank := by
    have hu : (V (rd i_ref)).val (slotListSet remPool) + (V (rd i_ref)).val tailSlot.toSet =
        refBank := by
      rw [← (V (rd i_ref)).val_union_disjoint hdisj_rem_tail tailSlot.measurableSet,
        hunion_rem_tail]
      exact (hbankVal i_ref).symm
    linarith
  have hquota_sum : ∑ t : Fin k, quota t = (V (rd i_ref)).val (slotListSet remPool) := by
    dsimp [quota]
    rw [← Finset.sum_mul, Equiv.sum_comp titleEquiv refFrac, hrefFrac_sum, hremPool_ref]
  have hrem_len : remPool.length = P_len := rfl
  -- Step 2: Recut `remPool` (`P_len + k` queries)
  have hrecut := recutSlotPool_spec V (rd i_ref) remPool hpw_remPool hk quota hquota_nn hquota_sum
  rw [hrem_len] at hrecut
  refine hrecut.bind fun outSlots ⟨hpw_out_each, hpw_out_cross, hunion_out, hval_out, hlen_out⟩ => ?_
  set allReaders : Finset (Fin n) := (Finset.univ : Finset Buyer).image rd
  have hallR_card : allReaders.card ≤ k := by
    calc allReaders.card ≤ (Finset.univ : Finset Buyer).card := Finset.card_image_le
      _ = k := by rw [Finset.card_univ, hCardB]
  -- Step 3: Evaluate `tailSlot` on `allReaders` (`≤ k` queries)
  have htail_ev := (evalSlotListOnFinset_spec V [tailSlot] allReaders).mono_budget
    (by simpa using hallR_card)
  refine htail_ev.bind fun tailFn htailFn => ?_
  -- Step 4: Evaluate each `outSlots t` on `(G.readers (titleEquiv t)).image rd` (`≤ q_open` queries)
  have hopen_bud :
      (∑ t : Fin k, (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card) ≤ q_open := by
    have hdeg_le : ∀ t : Fin k, ((G.readers (titleEquiv t)).image rd).card ≤ k := by
      intro t
      calc ((G.readers (titleEquiv t)).image rd).card
          ≤ (Finset.univ : Finset Buyer).card :=
            (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))).trans
              Finset.card_image_le
        _ = k := by rw [Finset.card_univ, hCardB]
    have hpt : ∀ t : Fin k,
        (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card ≤
          ((G.readers (titleEquiv t)).image rd).card + ((outSlots t).length - 1) * k := by
      intro t
      have h1 : (outSlots t).length ≤ 1 + ((outSlots t).length - 1) := by omega
      calc (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card
          ≤ (1 + ((outSlots t).length - 1)) * ((G.readers (titleEquiv t)).image rd).card :=
            Nat.mul_le_mul_right _ h1
        _ = ((G.readers (titleEquiv t)).image rd).card +
            ((outSlots t).length - 1) * ((G.readers (titleEquiv t)).image rd).card := by ring
        _ ≤ ((G.readers (titleEquiv t)).image rd).card + ((outSlots t).length - 1) * k :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (hdeg_le t)) _
    calc (∑ t : Fin k, (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card)
        ≤ ∑ t : Fin k, (((G.readers (titleEquiv t)).image rd).card +
            ((outSlots t).length - 1) * k) := Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t : Fin k, ((G.readers (titleEquiv t)).image rd).card) +
          (∑ t : Fin k, ((outSlots t).length - 1)) * k := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ l : Title, ((G.readers l).image rd).card) + P_len * k := by
          rw [Equiv.sum_comp titleEquiv (fun l => ((G.readers l).image rd).card)]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right k (hrem_len ▸ hlen_out)) _
      _ = q_open := by dsimp [q_open]; ring
  have hopen_ev := (spec_runFin (V := V) k
    (fun t fn => ∀ r ∈ (G.readers (titleEquiv t)).image rd,
      fn r = ((outSlots t).map fun S => (V r).val S.toSet).sum)
    (fun t => (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card)
    (fun t => evalSlotListOnFinset (outSlots t) ((G.readers (titleEquiv t)).image rd))
    (fun t => evalSlotListOnFinset_spec V (outSlots t)
      ((G.readers (titleEquiv t)).image rd))).mono_budget hopen_bud
  refine hopen_ev.bind fun obs hobs => ?_
  set tailVal : Buyer → ℝ := fun i => tailFn (rd i)
  set grants : Title → List CakeSlot := fun l => outSlots (titleEquiv.symm l)
  set openGrantVal : Buyer → Title → ℝ := fun i l => obs (titleEquiv.symm l) (rd i)
  have htailVal_eq : ∀ i : Buyer, tailVal i = (V (rd i)).val tailSlot.toSet := by
    intro i
    have hmem : rd i ∈ allReaders := Finset.mem_image_of_mem rd (Finset.mem_univ i)
    have h1 := htailFn (rd i) hmem
    simpa using h1
  have hopen_eq : ∀ i l, (i, l) ∈ G.edges →
      openGrantVal i l = (V (rd i)).val (slotListSet (grants l)) := by
    intro i l hil
    have hmem : rd i ∈ (G.readers (titleEquiv (titleEquiv.symm l))).image rd := by
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_image_of_mem rd (G.mem_readers.mpr hil)
    have h1 := hobs (titleEquiv.symm l) (rd i) hmem
    rw [val_slotListSet_eq_sum (V (rd i)) (grants l) (hpw_out_each _)]
    exact h1
  have href_grant_val : ∀ l : Title,
      (V (rd i_ref)).val (slotListSet (grants l)) = refFrac l * refBank := by
    intro l
    have h1 := hval_out (titleEquiv.symm l)
    dsimp [quota] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hunion_grants : (⋃ l : Title, slotListSet (grants l)) = slotListSet remPool := by
    rw [← hunion_out]
    ext x; simp only [Set.mem_iUnion, grants]
    exact ⟨fun ⟨l, hx⟩ => ⟨titleEquiv.symm l, hx⟩,
      fun ⟨t, hx⟩ => ⟨titleEquiv t, by simpa using hx⟩⟩
  -- Step 5: Branch on Test 1 (tail), Test 2 (open grant), or Verified!
  split
  case isTrue hFailTail =>
    set i_bad := Classical.choose hFailTail
    have hbad : e < |tailVal i_bad / bankVal i_bad - b| := Classical.choose_spec hFailTail
    have href_share : tailVal i_ref / bankVal i_ref = b := by
      rw [htailVal_eq i_ref, htail_ref]
      exact mul_div_cancel_right₀ b hrefBank_pos.ne'
    refine (RWTree.Spec.pure ?_).mono_budget (Nat.zero_le _)
    refine ⟨List.pairwise_singleton _ _, ?_, fun i => by simp [htailVal_eq i], ?_, by simp⟩
    · rw [slotListSet_singleton, ← hunion_rem_tail]; exact Set.subset_union_right
    · rw [href_share]; exact hbad.le
  case isFalse hFailTail =>
    dsimp only
    split
    · next hFailEdge =>
      set il_bad := Classical.choose hFailEdge
      obtain ⟨hil_mem, hil_gt⟩ := Classical.choose_spec hFailEdge
      have hlen_bad : (grants il_bad.2).length ≤ P_len + 1 := by
        have h1 : (grants il_bad.2).length - 1 ≤ ∑ t : Fin k, ((outSlots t).length - 1) :=
          Finset.single_le_sum (f := fun t : Fin k => (outSlots t).length - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (titleEquiv.symm il_bad.2))
        have h2 := h1.trans (hrem_len ▸ hlen_out)
        omega
      have hdisc_bud : (grants il_bad.2).length * allReaders.card ≤ (P_len + 1) * k :=
        Nat.mul_le_mul hlen_bad hallR_card
      refine ((evalSlotListOnFinset_spec V (grants il_bad.2) allReaders).mono_budget hdisc_bud).map
        fun pieceFn hpieceFn => ?_
      have hpiece_eq : ∀ i : Buyer,
          pieceFn (rd i) = (V (rd i)).val (slotListSet (grants il_bad.2)) := by
        intro i
        have h1 := hpieceFn (rd i) (Finset.mem_image_of_mem rd (Finset.mem_univ i))
        rw [val_slotListSet_eq_sum (V (rd i)) _ (hpw_out_each _)]
        exact h1
      have href_share : pieceFn (rd i_ref) / bankVal i_ref = refFrac il_bad.2 := by
        rw [hpiece_eq i_ref, href_grant_val il_bad.2]
        exact mul_div_cancel_right₀ _ hrefBank_pos.ne'
      have hbad_share : pieceFn (rd il_bad.1) = openGrantVal il_bad.1 il_bad.2 := by
        rw [hpiece_eq il_bad.1, hopen_eq il_bad.1 il_bad.2 hil_mem]
      refine ⟨hpw_out_each _, ?_, hpiece_eq, ?_, hlen_bad⟩
      · rw [← hunion_rem_tail]
        refine Set.Subset.trans ?_ Set.subset_union_left
        rw [← hunion_grants]
        exact Set.subset_iUnion (fun l => slotListSet (grants l)) il_bad.2
      · change e ≤ |pieceFn (rd il_bad.1) / bankVal il_bad.1 - pieceFn (rd i_ref) / bankVal i_ref|
        rw [href_share, hbad_share]
        exact hil_gt.le
    next hFailEdge =>
    refine (RWTree.Spec.pure ?_).mono_budget (Nat.zero_le _)
    have htail_pass : ∀ i : Buyer, |tailVal i / bankVal i - b| ≤ e := by
      intro i; by_contra hgt; exact hFailTail ⟨i, lt_of_not_ge hgt⟩
    have hedge_pass : ∀ i l, (i, l) ∈ G.edges →
        |openGrantVal i l / bankVal i - refFrac l| ≤ e := by
      intro i l hil; by_contra hgt; exact hFailEdge ⟨(i, l), hil, lt_of_not_ge hgt⟩
    have htail_bounds : ∀ i : Buyer,
        (9 / 10 : ℝ) * b * bankVal i ≤ (V (rd i)).val tailSlot.toSet ∧
        (V (rd i)).val tailSlot.toSet ≤ (11 / 10 : ℝ) * b * bankVal i := by
      intro i
      have hbi_pos : 0 < bankVal i := hbank_pos i
      obtain ⟨hlo, hhi⟩ := abs_le.mp (htail_pass i)
      rw [htailVal_eq i] at hlo hhi
      have h1 : (b - e) * bankVal i ≤ (V (rd i)).val tailSlot.toSet := by
        have := mul_le_mul_of_nonneg_right (by linarith : b - e ≤ (V (rd i)).val tailSlot.toSet / bankVal i) hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have h2 : (V (rd i)).val tailSlot.toSet ≤ (b + e) * bankVal i := by
        have := mul_le_mul_of_nonneg_right (by linarith : (V (rd i)).val tailSlot.toSet / bankVal i ≤ b + e) hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have hlo_coef : (9 / 10 : ℝ) * b ≤ b - e := by linarith [he_le_b10]
      have hhi_coef : b + e ≤ (11 / 10 : ℝ) * b := by linarith [he_le_b10]
      exact ⟨(mul_le_mul_of_nonneg_right hlo_coef hbi_pos.le).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hhi_coef hbi_pos.le)⟩
    refine ⟨fun l => hpw_out_each _, htail_sub_run,
      fun l₁ l₂ hne => hpw_out_cross (titleEquiv.symm.injective.ne hne),
      fun l => hdisj_rem_tail.mono_left
        (by rw [← hunion_grants]; exact Set.subset_iUnion (fun l' => slotListSet (grants l')) l),
      by rw [hunion_grants, hunion_rem_tail],
      htailVal_eq, hopen_eq,
      fun i => lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hb_pos) (hbank_pos i))
        (htail_bounds i).1,
      ?_, ?_⟩
    · -- Open shortfall `≤ τ' * v_i(tail)`!
      intro i l hil
      have hiM : (i, M i) ∈ G.edges := hM i
      have hbi_pos : 0 < bankVal i := hbank_pos i
      have hsupp_il : A i l / bankVal i + refFrac l ≤ A i (M i) / bankVal i + refFrac (M i) := by
        have hs := hp_supp.2 i l hil
        dsimp [refFrac]; linarith
      have herr_l := (abs_le.mp (hedge_pass i l hil)).2
      have herr_M := (abs_le.mp (hedge_pass i (M i) hiM)).1
      rw [hopen_eq i l hil] at herr_l
      rw [hopen_eq i (M i) hiM] at herr_M
      have hdiv_le :
          ((A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i))))) / bankVal i ≤ 2 * e := by
        have hrew : ((A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i))))) / bankVal i =
            (A i l / bankVal i + (V (rd i)).val (slotListSet (grants l)) / bankVal i) -
            (A i (M i) / bankVal i + (V (rd i)).val (slotListSet (grants (M i))) / bankVal i) := by
          field_simp [hbi_pos.ne']
        rw [hrew]; linarith
      have hmul_le :
          (A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) ≤ 2 * e * bankVal i := by
        have := mul_le_mul_of_nonneg_right hdiv_le hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have htail_lo := (htail_bounds i).1
      have hcoef : 2 * e ≤ τ' * ((9 / 10 : ℝ) * b) := by
        have hτb_pos : 0 < τ' * b := mul_pos hτ'_pos hb_pos
        linarith [he_le_τb10]
      calc (A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i))))
          ≤ 2 * e * bankVal i := hmul_le
        _ ≤ (τ' * ((9 / 10 : ℝ) * b)) * bankVal i :=
            mul_le_mul_of_nonneg_right hcoef hbi_pos.le
        _ = τ' * ((9 / 10 : ℝ) * b * bankVal i) := by ring
        _ ≤ τ' * (V (rd i)).val tailSlot.toSet :=
            mul_le_mul_of_nonneg_left htail_lo hτ'_pos.le
    · -- Designated rival trails `M i` by `> 30 * v_i(tail)`!
      intro i l hil_des
      have hil : (i, l) ∈ G.edges := hdesig_sub hil_des
      have hiM : (i, M i) ∈ G.edges := hM i
      have hbi_pos : 0 < bankVal i := hbank_pos i
      have hslack : h ≤ (A i (M i) / bankVal i + refFrac (M i)) - (A i l / bankVal i + refFrac l) := by
        have hs := hdesig_slack i l hil_des
        unfold BipOpenGraph.supportSlack at hs
        dsimp [refFrac]; linarith
      have herr_l := (abs_le.mp (hedge_pass i l hil)).2
      have herr_M := (abs_le.mp (hedge_pass i (M i) hiM)).1
      rw [hopen_eq i l hil] at herr_l
      rw [hopen_eq i (M i) hiM] at herr_M
      have hdiv_ge :
          h - 2 * e ≤
            ((A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (grants l)))) / bankVal i := by
        have hrew : ((A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
            (A i l + (V (rd i)).val (slotListSet (grants l)))) / bankVal i =
            (A i (M i) / bankVal i + (V (rd i)).val (slotListSet (grants (M i))) / bankVal i) -
            (A i l / bankVal i + (V (rd i)).val (slotListSet (grants l)) / bankVal i) := by
          field_simp [hbi_pos.ne']
        rw [hrew]; linarith
      have hmul_ge :
          (h - 2 * e) * bankVal i ≤
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (grants l))) := by
        have := mul_le_mul_of_nonneg_right hdiv_ge hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have htail_hi := (htail_bounds i).2
      have hcoef : (33 : ℝ) * b < h - 2 * e := by
        linarith [hb_le_h40, he_le_b10, hb_pos]
      calc 30 * (V (rd i)).val tailSlot.toSet
          ≤ 30 * ((11 / 10 : ℝ) * b * bankVal i) :=
            mul_le_mul_of_nonneg_left htail_hi (by norm_num)
        _ = (33 : ℝ) * b * bankVal i := by ring
        _ < (h - 2 * e) * bankVal i :=
            mul_lt_mul_of_pos_right hcoef hbi_pos
        _ ≤ (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (grants l))) := hmul_ge


/-! ### Subtracting one slot from a pool -/

/-- `S \ T` as two (possibly empty) slots. -/
def slotMinus (S T : CakeSlot) : List CakeSlot :=
  [⟨S.leftEnd, max S.leftEnd (min S.rightEnd T.leftEnd), S.hLeft, le_max_left _ _,
      max_le (S.hLe.trans S.hRight) ((min_le_left _ _).trans S.hRight)⟩,
   ⟨min S.rightEnd (max S.leftEnd T.rightEnd), S.rightEnd,
      le_min (S.hLeft.trans S.hLe) (S.hLeft.trans (le_max_left _ _)), min_le_left _ _, S.hRight⟩]

lemma slotListSet_slotMinus (S T : CakeSlot) :
    slotListSet (slotMinus S T) = S.toSet \ T.toSet := by
  ext x
  simp only [slotMinus, slotListSet_cons, slotListSet_nil, Set.union_empty, CakeSlot.toSet,
    mem_union, mem_Ioc, Set.mem_sdiff, not_and, not_le]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases le_max_iff.mp h2 with h | h
      · exact absurd h (not_le.mpr h1)
      · exact ⟨⟨h1, h.trans (min_le_left _ _)⟩, fun hc => absurd (h.trans (min_le_right _ _))
          (not_le.mpr hc)⟩
    · rcases min_lt_iff.mp h1 with h | h
      · exact absurd h2 (not_le.mpr h)
      · exact ⟨⟨(le_max_left _ _).trans_lt h, h2⟩, fun _ => (le_max_right _ _).trans_lt h⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hc : T.leftEnd < x
    · exact Or.inr ⟨(min_le_right _ _).trans_lt (max_lt h1 (h3 hc)), h2⟩
    · exact Or.inl ⟨h1, le_max_of_le_right (le_min h2 (not_lt.mp hc))⟩

lemma slotsDisjoint_slotMinus (S T : CakeSlot) : SlotsDisjoint (slotMinus S T) := by
  refine List.pairwise_pair.mpr ?_
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [CakeSlot.toSet, mem_Ioc] at hx₁ hx₂
  rcases le_max_iff.mp hx₁.2 with h | h
  · exact absurd h (not_le.mpr hx₁.1)
  · rcases min_lt_iff.mp hx₂.1 with h' | h'
    · exact absurd hx₂.2 (not_le.mpr h')
    · have := (le_max_right _ _).trans_lt h'
      have := h.trans (min_le_right _ _)
      linarith [T.hLe]

lemma slotMinus_subset {S T U : CakeSlot} (hU : U ∈ slotMinus S T) : U.toSet ⊆ S.toSet := by
  intro x hx
  have : x ∈ slotListSet (slotMinus S T) := Set.mem_iUnion₂.mpr ⟨U, hU, hx⟩
  rw [slotListSet_slotMinus] at this
  exact this.1

/-- The pool with one slot removed. -/
def poolMinus (L : List CakeSlot) (T : CakeSlot) : List CakeSlot :=
  L.flatMap fun S => slotMinus S T

lemma poolMinus_length (L : List CakeSlot) (T : CakeSlot) : (poolMinus L T).length = 2 * L.length := by
  unfold poolMinus
  induction L with
  | nil => rfl
  | cons S L ih => simp [List.flatMap_cons, slotMinus] at ih ⊢; omega

lemma slotListSet_poolMinus (L : List CakeSlot) (T : CakeSlot) :
    slotListSet (poolMinus L T) = slotListSet L \ T.toSet := by
  unfold poolMinus
  rw [slotListSet_flatMap]
  simp_rw [slotListSet_slotMinus]
  ext x
  simp [slotListSet]
  tauto

lemma pairwise_flatMap' {α β : Type} {R : β → β → Prop} {f : α → List β} :
    ∀ {xs : List α},
      (∀ x ∈ xs, (f x).Pairwise R) →
      xs.Pairwise (fun x₁ x₂ => ∀ y₁ ∈ f x₁, ∀ y₂ ∈ f x₂, R y₁ y₂) →
      (xs.flatMap f).Pairwise R
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hEach, hCross => by
      simp only [List.flatMap_cons]
      obtain ⟨hx_cross, hxs_pw⟩ := List.pairwise_cons.mp hCross
      refine List.pairwise_append.mpr ⟨hEach x List.mem_cons_self,
        pairwise_flatMap' (fun x' hx' => hEach x' (List.mem_cons_of_mem x hx')) hxs_pw, ?_⟩
      intro y₁ hy₁ y₂ hy₂
      rcases List.mem_flatMap.mp hy₂ with ⟨x₂, hx₂, hy₂'⟩
      exact hx_cross x₂ hx₂ y₁ hy₁ y₂ hy₂'

lemma slotsDisjoint_poolMinus {L : List CakeSlot} (hL : SlotsDisjoint L) (T : CakeSlot) :
    SlotsDisjoint (poolMinus L T) :=
  pairwise_flatMap' (fun S _ => slotsDisjoint_slotMinus S T)
    (hL.imp fun {S₁ S₂} hd => by
      intro U₁ hU₁ U₂ hU₂
      exact hd.mono (slotMinus_subset hU₁) (slotMinus_subset hU₂))

/-! ### The compact measured exit -/

/-- The outcome is a division. -/
def IsUnitDivision {k : ℕ} : UnitLastOutcome k → Prop
  | .division .. => True
  | _ => False

/-- The compact measured exit after a failed open payment: narrow the discrepant piece to one slot
`S`, record `S` and the rest of the pool in all buyers, and divide on the saved account with the
indicator of `S`. -/
noncomputable def compactExit {n k : ℕ} (rd : Fin k → Fin n) (pool : List CakeSlot)
    (poolVal : Fin k → ℝ) (L₀ : HoldLayout k) (scores : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M₀ : Fin k ≃ Fin k) (piece : List CakeSlot)
    (i₁ i₂ : Fin k) (r_range : ℝ) : RWTree n (UnitLastOutcome k) :=
  (bestDiscrepantSlot (rd i₁) (rd i₂) (poolVal i₁) (poolVal i₂) piece).bind fun best =>
    (evalValuedSlotList ((Finset.univ : Finset (Fin k)).image rd)
        (best.1 :: poolMinus pool best.1)).map fun vs =>
      measuredExit L₀.hold (best.1 :: poolMinus pool best.1)
        (fun a => vs.map fun x => x.vals (rd a)) (fun a t => scores a t + L₀.tbl a t) G M₀
        (Finset.univ.filter fun r => r.val < 1) r_range i₂ i₁

lemma card_image_rd_le {n k : ℕ} (rd : Fin k → Fin n) :
    ((Finset.univ : Finset (Fin k)).image rd).card ≤ k :=
  Finset.card_image_le.trans (by simp)

theorem compactExit_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (pool : List CakeSlot) (hpool : SlotsDisjoint pool)
    (poolVal : Fin k → ℝ) (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet pool))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (L₀ : HoldLayout k) (hL₀ : L₀.Valid V rd outside)
    (scores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (piece : List CakeSlot) (hpiece : SlotsDisjoint piece) (hpiece_sub : slotListSet piece ⊆ slotListSet pool)
    (i₁ i₂ : Fin k) {e r_range : ℝ} (he : 0 < e)
    (hgap : e ≤ |(V (rd i₂)).val (slotListSet piece) / poolVal i₂ -
      (V (rd i₁)).val (slotListSet piece) / poolVal i₁|)
    (hr_le : r_range * piece.length ≤ e)
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hlen : 1 + 2 * pool.length ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ IsUnitDivision out)
      (2 * piece.length + (1 + 2 * pool.length) * k)
      (compactExit rd pool poolVal L₀ scores G M₀ piece i₁ i₂ r_range) := by
  have hnar := singleSlotOfDiscrepantPiece_spec V (rd i₁) (rd i₂) (poolVal i₁) (poolVal i₂) piece
    hpiece he hgap
  unfold compactExit
  refine hnar.bind fun best hb => ?_
  obtain ⟨hmem, hsub, -, -, hbgap⟩ := hb
  set S := best.1
  set rest := poolMinus pool S
  have hSpool : S.toSet ⊆ slotListSet pool := hsub.trans hpiece_sub
  have hrem_set : slotListSet (S :: rest) = slotListSet pool := by
    rw [slotListSet_cons, slotListSet_poolMinus, Set.union_sdiff_cancel hSpool]
  have hrem_disj : SlotsDisjoint (S :: rest) := by
    refine List.pairwise_cons.mpr ⟨fun U hU => ?_, slotsDisjoint_poolMinus hpool S⟩
    have hUsub : U.toSet ⊆ slotListSet pool \ S.toSet := by
      rw [← slotListSet_poolMinus]
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨U, hU, hx⟩
    exact Set.disjoint_left.mpr fun x hxS hxU => (hUsub hxU).2 hxS
  have hrem_len : (S :: rest).length = 1 + 2 * pool.length := by
    simp only [List.length_cons, rest, poolMinus_length]; ring
  have hread := evalValuedSlotList_spec V ((Finset.univ : Finset (Fin k)).image rd) (S :: rest)
  have hbud : (S :: rest).length * ((Finset.univ : Finset (Fin k)).image rd).card ≤
      (1 + 2 * pool.length) * k := by
    rw [hrem_len]; exact Nat.mul_le_mul_left _ (card_image_rd_le rd)
  refine (hread.mono_budget hbud).map fun vs ⟨hmap, hvs⟩ => ?_
  have hrv : ∀ a, (V (rd a)).val (slotListSet (S :: rest)) = poolVal a := by
    intro a; rw [hrem_set, hpoolVal]
  have hS_sum : ∀ a, ∑ r ∈ (Finset.univ.filter fun r : Fin (S :: rest).length => r.val < 1),
      (V (rd a)).val ((S :: rest).get r).toSet = (V (rd a)).val S.toSet := by
    intro a
    rw [Finset.sum_filter]
    have h := sum_ite_lt_get_append (fun s => (V (rd a)).val s.toSet) [S] rest
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton] at h
    exact h
  refine ⟨?_, trivial⟩
  refine measuredExit_valid V rd hk bankSet G scores L₀.hold (S :: rest) _ _ M₀ _ r_range i₂ i₁
    hL₀.1 hrem_disj hL₀.2.1 ?_ ?_ ?_ ?_ hM₀ ?_ ?_ hr_lo ?_ (hrem_len ▸ hlen)
  · intro b
    rw [hrem_set]
    exact hout_disj.mono_left (hL₀.hold_subset b)
  · rw [hrem_set, hL₀.2.2.1]; exact hout_cover
  · intro a
    rw [← hmap, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    exact hvs x hx (rd a) (Finset.mem_image_of_mem rd (Finset.mem_univ a))
  · intro a b _
    rw [hL₀.2.2.2 a b]
  · intro a; rw [hrv]; exact hshort a
  · intro a; rw [hrv]; exact hpool_pos a
  · rw [hS_sum, hS_sum, hrv, hrv]
    have hpos_len : (0 : ℝ) < piece.length := by
      have : piece ≠ [] := List.ne_nil_of_mem hmem
      exact_mod_cast List.length_pos_iff.mpr this
    calc r_range ≤ e / piece.length := by rw [le_div_iff₀ hpos_len]; exact hr_le
      _ ≤ _ := hbgap


/-! ### Open-edge payments -/

/-- What a verified payment is for: deleting designated incidences, or splitting along a
nonelementary subgraph by paying for every incidence outside it. -/
inductive PayGoal (k : ℕ)
  | delete (D : Finset (Fin k × Fin k))
  | split (Gs : BipOpenGraph (Fin k) (Fin k))

/-- The incidences whose comparisons a payment must close. -/
def PayGoal.desig {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) :
    PayGoal k → Finset (Fin k × Fin k)
  | .delete D => D
  | .split Gs => G.edges \ Gs.edges

/-- Admissibility of a payment goal for the paid matching `M`. -/
def PayGoal.Ok {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) : PayGoal k → Prop
  | .delete D => D ⊆ G.edges ∧ D.Nonempty ∧ ∀ i, (i, M i) ∉ D
  | .split Gs => Gs.edges ⊆ G.edges ∧ ¬ Gs.IsElementary ∧ Gs.IsPerfectMatching M

/-- A continuation returned for a deletion goal deletes exactly the designated incidences, and a
splitting goal never returns a continuation. -/
def PayGoal.Extra {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) :
    PayGoal k → UnitLastOutcome k → Prop
  | .delete D, .continuation _ _ _ G' _ _ => G' = ⟨G.edges \ D⟩
  | .split _, .continuation .. => False
  | _, _ => True

/-- The outcome of a verified payment: holdings plus the paid grants, and the tail. -/
noncomputable def payVerified {k : ℕ} (L : HoldLayout k) (scores : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (goal : PayGoal k)
    (grants : Fin k → List CakeSlot) (tail : CakeSlot) (ogv : Fin k → Fin k → ℝ)
    (tv : Fin k → ℝ) : UnitLastOutcome k :=
  match goal with
  | .delete D => .continuation (fun t => L.hold t ++ grants t) tail tv ⟨G.edges \ D⟩
      (fun a t => scores a t + L.tbl a t + ogv a t) M
  | .split Gs => .division (fun t => L.hold t ++ grants t) [tail] (fun a => [tv a])
      (fun a t => scores a t + L.tbl a t + ogv a t) Gs M (fun _ _ => 0) 1 .graph

/-- **An open-edge payment on a pool** (Lemma A.3 through `payClosedComparisonsSlot`). The reference
buyer cuts a tail and the grants, every buyer reads her open grants and the tail, and the outcome is a
continuation or a graph division when every reading passes, and otherwise a compact measured division
on the saved account. -/
noncomputable def payOpen {n k : ℕ} (hk : 0 < k) (rd : Fin k → Fin n) (r₀ : Fin k)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot) (poolVal : Fin k → ℝ) (runRefVal : ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ) (L₀ : HoldLayout k)
    (M₀ : Fin k ≃ Fin k) (L : HoldLayout k) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (h : ℝ)
    (goal : PayGoal k) : RWTree n (UnitLastOutcome k) :=
  (payClosedComparisonsSlot hk rd runSlot otherSlots poolVal runRefVal G p r₀ (Equiv.refl _) h
      (tauParam k)).bind fun out =>
    match out with
    | .verified grants tail ogv tv => .pure (payVerified L scores G M goal grants tail ogv tv)
    | .discrepant piece _ i₁ i₂ =>
        compactExit rd (runSlot :: otherSlots) poolVal L₀ scores G M₀ piece i₁ i₂
          (paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀)) /
            (otherSlots.length + 2))

/-- Query bound of `payOpen` on a pool of `P` slots. -/
def payOpenBound (k e P : ℕ) : ℕ :=
  (1 + P + 3 * k + 2 * k * P + e) + (2 * (P + 1) + (1 + 2 * P) * k)

lemma payOpenBound_le (k e P : ℕ) : payOpenBound k e P ≤ e + 5 * k * (P + 1) + 3 * P + 3 := by
  unfold payOpenBound; nlinarith

section JoinRaw

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {bankSet outside : Set ℝ}
  {pool : List CakeSlot} {L : HoldLayout k} {grants : Fin k → List CakeSlot} {tail : CakeSlot}

lemma joinRaw_facts
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (hL : L.Valid V rd outside)
    (hgd : ∀ l, SlotsDisjoint (grants l)) (htsub : tail.toSet ⊆ slotListSet pool)
    (hgc : Pairwise fun l₁ l₂ : Fin k =>
      Disjoint (slotListSet (grants l₁)) (slotListSet (grants l₂)))
    (hgt : ∀ l, Disjoint (slotListSet (grants l)) tail.toSet)
    (hunion : (⋃ l : Fin k, slotListSet (grants l)) ∪ tail.toSet = slotListSet pool) :
    (∀ t, SlotsDisjoint (L.hold t ++ grants t)) ∧
    (Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (L.hold t₁ ++ grants t₁)) (slotListSet (L.hold t₂ ++ grants t₂))) ∧
    (∀ t, Disjoint (slotListSet (L.hold t ++ grants t)) tail.toSet) ∧
    (⋃ t : Fin k, slotListSet (L.hold t ++ grants t)) ∪ tail.toSet = bankSet ∧
    (∀ a t, (V (rd a)).val (slotListSet (L.hold t ++ grants t)) =
      L.tbl a t + (V (rd a)).val (slotListSet (grants t))) := by
  have hpool_sub : ∀ t, slotListSet (grants t) ⊆ slotListSet pool := by
    intro t; rw [← hunion]
    exact Set.subset_union_of_subset_left
      (Set.subset_iUnion (fun t' => slotListSet (grants t')) t) _
  have hhp : ∀ t t', Disjoint (slotListSet (L.hold t)) (slotListSet (grants t')) :=
    fun t t' => (hout_disj.mono_left (hL.hold_subset t)).mono_right (hpool_sub t')
  refine ⟨fun t => slotsDisjoint_append (hL.1 t) (hgd t) (hhp t t), ?_, fun t => ?_, ?_,
    fun a t => ?_⟩
  · intro t₁ t₂ hne
    rw [slotListSet_append, slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (hL.2.1 hne) (hhp t₁ t₂))
      (Disjoint.union_right (hhp t₂ t₁).symm (hgc hne))
  · rw [slotListSet_append]
    exact Disjoint.union_left ((hout_disj.mono_left (hL.hold_subset t)).mono_right htsub)
      (hgt t)
  · simp only [slotListSet_append, Set.iUnion_union_distrib]
    rw [hL.2.2.1, Set.union_assoc, hunion]; exact hout_cover
  · rw [slotListSet_append, (V (rd a)).val_union_disjoint (hhp t t) (measurableSet_slotListSet _),
      hL.2.2.2 a t]

end JoinRaw

theorem payOpen_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : L₀.Valid V rd outside) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (L : HoldLayout k) (hL : L.Valid V rd outside) (M : Fin k ≃ Fin k) (hM : G.IsPerfectMatching M)
    (p : Fin k → ℝ)
    (hp_supp : G.IsSupportingSubsidy (fun i l => (scores i l + L.tbl i l) / poolVal i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4) (h : ℝ) (hh : 0 < h) (goal : PayGoal k) (hgoal : goal.Ok G M)
    (hslack : ∀ i l, (i, l) ∈ goal.desig G →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => (scores i' l' + L.tbl i' l') / poolVal i') M p i l)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ goal.Extra G out)
      (payOpenBound k G.numEdges (otherSlots.length + 1))
      (payOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ L M p h goal) := by
  classical
  have hk1 : 1 ≤ k := hk
  have hτpos : 0 < tauParam k := tauParam_pos hk
  have hdesig_sub : goal.desig G ⊆ G.edges := by
    cases goal with
    | delete D => exact hgoal.1
    | split Gs => exact Finset.sdiff_subset
  obtain ⟨-, he_pos, hpay⟩ := payClosedComparisonsSlot_spec_len V hk (Fintype.card_fin k) rd r₀
    runSlot otherSlots hpool poolVal runRefVal hpoolVal hpool_pos hrunRef hrun_pos G
    (fun i l => scores i l + L.tbl i l) M p (goal.desig G) (Equiv.refl _) hM hp_supp hp_sum
    hdesig_sub hslack hh hτpos
  have hsum_le : (∑ l : Fin k, ((G.readers l).image rd).card) ≤ G.numEdges := by
    rw [← G.sum_titleDeg]
    exact Finset.sum_le_sum fun j _ => Finset.card_image_le
  unfold payOpen payOpenBound
  refine (hpay.bind (q₂ := 2 * (otherSlots.length + 1 + 1) + (1 + 2 * (otherSlots.length + 1)) * k)
    fun out hout => ?_).mono_budget (by
      have := hsum_le
      simp only [Nat.add_le_add_iff_right] at this ⊢
      omega)
  rcases out with ⟨grants, tail, ogv, tv⟩ | ⟨piece, pv, i₁, i₂⟩
  · obtain ⟨hgd, htsub, hgp, hgt, hcov, htv, hogv, htpos, hsh, hld⟩ := hout
    have htsub' : tail.toSet ⊆ slotListSet (runSlot :: otherSlots) := by
      rw [slotListSet_cons]; exact htsub.trans Set.subset_union_left
    obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinRaw_facts hout_disj hout_cover hL hgd htsub' hgp
      hgt hcov
    refine .pure ?_
    cases goal with
    | delete D =>
        obtain ⟨hD, hDne, hMD⟩ := hgoal
        refine ⟨⟨hjd, hjc, hjt, hjcov, htpos, htv, ?_, Finset.sdiff_subset,
          Finset.card_lt_card (Finset.sdiff_ssubset hD hDne), fun i => Finset.mem_sdiff.mpr ⟨hM i, hMD i⟩,
          fun a => ?_, fun a b hab hnot => ?_⟩, rfl⟩
        · intro a t hat
          rw [hjval]; dsimp only; rw [hogv a t (Finset.mem_sdiff.mp hat).1]; ring
        · refine OracleLastStep2.rowShortfall_le_of_forall _ M a
            (mul_nonneg hτpos.le ((V (rd a)).val_nonneg _)) fun l hl => ?_
          have hl' := (Finset.mem_sdiff.mp hl).1
          have h1 := hsh a l hl'
          rw [hogv a l hl', hogv a (M a) (hM a)]
          linarith
        · have hbD : (a, b) ∈ D := by
            by_contra hnD
            exact hnot (Finset.mem_sdiff.mpr ⟨hab, hnD⟩)
          have h30 := hld a b hbD
          have hpos := htpos a
          rw [hjval, hjval]
          linarith
    | split Gs =>
        obtain ⟨hGs, hnelem, hMs⟩ := hgoal
        have hrem1 : SlotsDisjoint [tail] := List.pairwise_singleton _ _
        have hres : ∀ a, slotStepIntegral [tail]
            (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin [tail].length) => (0 : ℝ)) b r)
            (V (rd a)) = (V (rd a)).val tail.toSet := by
          intro a
          rw [slotStepIntegral_zero_refund_residual (V (rd a)) hrem1, slotListSet_singleton]
        refine ⟨⟨hjd, hrem1, hjc, fun t => ?_, ?_, fun a => ?_, ?_, hGs, ?_, fun _ _ => le_rfl,
          inv_pow_84_le_one hk1, fun _ => by simp, by simp, hMs, fun a => ?_, ?_, ?_⟩, trivial⟩
        · rw [slotListSet_singleton]; exact hjt t
        · rw [slotListSet_singleton]; exact hjcov
        · simp [htv a]
        · intro a t hat
          rw [hjval]; dsimp only; rw [hogv a t (hGs hat)]; ring
        · intro a b hab hnot
          refine ⟨M a, hMs a, ?_⟩
          have h30 := hld a b (Finset.mem_sdiff.mpr ⟨hab, hnot⟩)
          have hpos := htpos a
          rw [slotListSet_singleton, hjval, hjval]
          linarith
        · have hfun : (fun a' b' => (fun a t => scores a t + L.tbl a t + ogv a t) a' b' +
              slotStepIntegral [tail] ((fun (_ : Fin k) (_ : Fin [tail].length) => (0 : ℝ)) b')
                (V (rd a'))) = (fun a t => scores a t + L.tbl a t + ogv a t) := by
            funext a' b'
            rw [slotStepIntegral_zero, add_zero]
          rw [hfun, hres a]
          refine OracleLastStep2.rowShortfall_le_of_forall _ M a
            (mul_nonneg hτpos.le ((V (rd a)).val_nonneg _)) fun l hl => ?_
          have hl' := hGs hl
          have h1 := hsh a l hl'
          rw [hogv a l hl', hogv a (M a) (hM a)]
          linarith
        · exact ⟨fun a => (hres a).symm ▸ htpos a, hnelem⟩
        · simp only [List.length_singleton]
          exact Nat.one_le_pow _ _ (by omega)
  · obtain ⟨hpd, hpsub, hpv, hgap, hplen⟩ := hout
    set e := paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀))
    have hr_nn : 0 ≤ e / (otherSlots.length + 2 : ℝ) := by positivity
    have hr_le : e / (otherSlots.length + 2 : ℝ) * piece.length ≤ e := by
      have h1 : (piece.length : ℝ) ≤ otherSlots.length + 2 := by exact_mod_cast hplen
      have h2 : (0 : ℝ) < otherSlots.length + 2 := by positivity
      calc e / (otherSlots.length + 2 : ℝ) * piece.length
          ≤ e / (otherSlots.length + 2 : ℝ) * (otherSlots.length + 2) :=
            mul_le_mul_of_nonneg_left h1 hr_nn
        _ = e := div_mul_cancel₀ e h2.ne'
    have hgap' : e ≤ |(V (rd i₂)).val (slotListSet piece) / poolVal i₂ -
        (V (rd i₁)).val (slotListSet piece) / poolVal i₁| := by
      rw [← hpv i₁, ← hpv i₂]; exact hgap
    have hc := compactExit_valid V rd hk1 bankSet outside (runSlot :: otherSlots) hpool poolVal
      hpoolVal hpool_pos hout_disj hout_cover L₀ hL₀ scores G M₀ hM₀ hshort₀ piece hpd hpsub i₁ i₂
      he_pos hgap' hr_le hfloor (by simpa using hlen)
    refine (hc.mono_budget ?_).mono_post fun out ⟨hv, hdiv⟩ => ⟨hv, ?_⟩
    · simp only [List.length_cons]
      have := Nat.mul_le_mul_left 2 hplen
      omega
    · cases goal <;> cases out <;> simp_all [PayGoal.Extra, IsUnitDivision]


/-! ### The funded signed exchange with open-edge payments -/

open Classical in
/-- **The funded signed exchange, paid on open edges.** As `OracleLastStep2.fundedExchange`, but
every payment is `payOpen`, which reads only the open grants (`O(|G| + k)` queries for a bounded
pool) and turns a failed reading into a compact measured division on the saved account. -/
noncomputable def fundedExchangeOpen {n k : ℕ} (hk : 0 < k) (I : FundedInput n k) :
    RWTree n (UnitLastOutcome k) :=
  if hMne : I.G.perfectMatchings.Nonempty then
    let Gs := LastScale.survivingGraph I.G hMne I.baseTable I.ζ
    if Gs.toSimpleGraph.Connected then
      if hex : ∃ (jl : Fin k × Fin k) (y' : Fin k → ℝ) (S : Finset (Fin k)),
          I.ExchChoice hMne jl.1 jl.2 y' S then
        let jl := Classical.choose hex
        let y' := Classical.choose (Classical.choose_spec hex)
        let S := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        let L := I.installFor jl.1 jl.2 y'
        let A' := I.layoutTable L
        let D := S.image fun u => (u, jl.1)
        let M := Classical.choose (I.G.exists_max_matching hMne A')
        let p := I.G.minSubsidy (raisedTable A' D I.hEx) M
        payOpen hk I.rd I.r₀ I.runSlot I.otherSlots I.poolVal I.runRefVal I.G I.scores I.L₀ I.M₀
          L M p (I.hEx / k) (.delete D)
      else .pure (.completion (fun _ => []) (Equiv.refl _))
    else
      let D := I.G.edges.filter fun e => I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ e.1 e.2
      let M := Classical.choose (I.G.exists_max_matching hMne I.baseTable)
      let p := I.G.minSubsidy (raisedTable I.baseTable D I.ζ) M
      payOpen hk I.rd I.r₀ I.runSlot I.otherSlots I.poolVal I.runRefVal I.G I.scores I.L₀ I.M₀
        I.L₀ M p (I.ζ / k) (.split Gs)
  else .pure (.completion (fun _ => []) (Equiv.refl _))

lemma ten_le_hundred_sq {x : ℝ} (hx : 1 ≤ x) : (10 : ℝ) * x ≤ 100 * x ^ 2 := by nlinarith

/-- The degree-halving guarantee of a continuation. -/
def HalvesDegree {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) : UnitLastOutcome k → Prop
  | .continuation _ _ _ G' _ _ => ∃ j, 1 ≤ G.titleDeg j ∧ 2 * G'.titleDeg j ≤ G.titleDeg j
  | _ => True

theorem fundedExchangeOpen_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (I : FundedInput n k) {bankSet outside : Set ℝ} {t₀ ymax e_h : ℝ}
    (hI : I.Valid V bankSet outside t₀ ymax e_h)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.ζ / k) / (I.otherSlots.length + 2))
    (hlen : 1 + 2 * (I.otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V
      (fun out => out.Valid V I.rd bankSet I.G I.scores ∧ HalvesDegree I.G out)
      (payOpenBound k I.G.numEdges (I.otherSlots.length + 1))
      (fundedExchangeOpen hk I) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk1 : 1 ≤ k := hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hM₀mem : I.M₀ ∈ I.G.perfectMatchings := I.G.mem_perfectMatchings.mpr hI.M₀_perfect
  have hMne : I.G.perfectMatchings.Nonempty := ⟨I.M₀, hM₀mem⟩
  have hbase_short : ∀ a, I.G.rowShortfall I.baseTable I.M₀ a ≤ t₀ := fun a =>
    rowShortfall_div_le _ I.poolVal I.M₀ hI.t₀_nonneg a (hI.pool_pos a) (hI.M₀_short a)
  have hsaved : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
      tauParam k * I.poolVal a :=
    fun a => (hI.M₀_short a).trans (mul_le_mul_of_nonneg_right hI.t₀_le (hI.pool_pos a).le)
  have hgpos := hI.g_pos
  have hζpos : 0 < I.ζ := by unfold FundedInput.ζ; positivity
  have hτpos : 0 < tauParam k := tauParam_pos hk
  have hymax : 0 ≤ ymax := (abs_nonneg _).trans (hI.y_le ⟨0, hk⟩)
  have h10 : (10 : ℝ) * k ≤ 100 * (k : ℝ) ^ 2 := ten_le_hundred_sq hk1R
  have hζk_le_hEx : I.ζ / k ≤ I.hEx / k := by
    unfold FundedInput.ζ FundedInput.hEx
    apply div_le_div_of_nonneg_right _ hkR.le
    exact div_le_div_of_nonneg_left hgpos.le (by positivity) h10
  have hfloor_hEx : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      I.readTol (I.hEx / k) / (I.otherSlots.length + 2) :=
    hfloor.trans (div_le_div_of_nonneg_right (paymentReadTol_mono
      (paymentRefTailFrac_mono hζk_le_hEx) (le_min hτpos.le zero_le_one)) (by positivity))
  unfold fundedExchangeOpen
  dsimp only
  split_ifs with hconn hex
  · -- Connected surviving graph: the signed exchange
    obtain ⟨hy', hlj, hSne, hSsub, hdeg, hforce⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    set jl := Classical.choose hex
    set y' := Classical.choose (Classical.choose_spec hex)
    set S := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set L := I.installFor jl.1 jl.2 y'
    set A' := I.layoutTable L
    set D := S.image fun u => (u, jl.1)
    set M := Classical.choose (I.G.exists_max_matching hMne A')
    obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (I.G.exists_max_matching hMne A')
    set p := I.G.minSubsidy (raisedTable A' D I.hEx) M
    have hjl_ne : jl.1 ≠ jl.2 := fun h => hlj h.symm
    have hLvalid : L.Valid V I.rd outside := by
      by_cases hyy : y' = I.y
      · have hL : L = I.install jl.1 jl.2 := ite_eq_left hyy
        rw [hL]; exact hI.install_valid _ _ hjl_ne
      · have hL : L = I.install jl.2 jl.1 := ite_eq_right hyy
        rw [hL]; exact hI.install_valid _ _ hlj
    have hLerr : ∀ a t, |(L.tbl a t - I.L₀.tbl a t) / I.poolVal a -
        ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0))| ≤ e_h := by
      intro a t
      by_cases hyy : y' = I.y
      · have hL : L = I.install jl.1 jl.2 := ite_eq_left hyy
        rw [hL, hyy]; exact hI.install_err _ _ hjl_ne a t
      · have hL : L = I.install jl.2 jl.1 := ite_eq_right hyy
        have hyneg : y' = -I.y := hy'.resolve_left hyy
        have h := hI.install_err _ _ hlj a t
        rw [hL, hyneg]
        have hrw : ((if t = jl.1 then (-I.y) a else 0) - (if t = jl.2 then (-I.y) a else 0)) =
            ((if t = jl.2 then I.y a else 0) - (if t = jl.1 then I.y a else 0)) := by
          split_ifs <;> simp only [Pi.neg_apply] <;> ring
        rw [hrw]; exact h
    set E : Fin k → Fin k → ℝ := fun a t => A' a t - I.baseTable a t -
      1 * ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0))
    have hE : ∀ a t, |E a t| ≤ e_h := by
      intro a t
      have hdiff : A' a t - I.baseTable a t = (L.tbl a t - I.L₀.tbl a t) / I.poolVal a := by
        unfold A' FundedInput.layoutTable FundedInput.baseTable
        field_simp [(hI.pool_pos a).ne']
        ring
      have h := hLerr a t
      unfold E
      rw [hdiff, one_mul]
      exact h
    have hexch : LastScale.exchTable I.baseTable y' 1 jl.1 jl.2 E = A' := by
      funext a t
      unfold LastScale.exchTable E
      ring
    have herrM : ∀ M ∈ I.G.perfectMatchings, ∀ M' ∈ I.G.perfectMatchings,
        |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'| ≤
          2 * (k : ℝ) * e_h := by
      intro M _ M' _
      have h1 := abs_matchingScore_le E hE M
      have h2 := abs_matchingScore_le E hE M'
      calc |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'|
          ≤ |BipOpenGraph.matchingScore E M| + |BipOpenGraph.matchingScore E M'| :=
            abs_sub _ _
        _ ≤ k * e_h + k * e_h := add_le_add h1 h2
        _ = 2 * (k : ℝ) * e_h := by ring
    have hε : 2 * (k : ℝ) * e_h ≤ I.g / (8 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h16 : 2 * (k : ℝ) * e_h * (8 * k) = 16 * (k : ℝ) ^ 2 * e_h := by ring
      linarith [hI.e_h_small]
    have hloss : ∀ u ∈ S, I.G.HasForcingLossAtLeast hMne A' I.hEx u jl.1 := by
      intro u hu
      have := hforce 1 (2 * (k : ℝ) * e_h) E (by norm_num) hε herrM u hu
      rwa [hexch] at this
    have hD : D ⊆ I.G.edges := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact I.G.mem_readers.mp (hSsub hu)
    have hlossD : ∀ i l, (i, l) ∈ D → I.G.HasForcingLossAtLeast hMne A' I.hEx i l := by
      intro i l hil
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact hloss u hu
    have hDne : D.Nonempty := hSne.image _
    have hshort' : ∀ a, I.G.rowShortfall A' I.M₀ a ≤ t₀ + 2 * ymax + 2 * e_h := by
      intro a
      refine OracleLastStep2.rowShortfall_le_of_forall _ I.M₀ a
        (by linarith [hI.t₀_nonneg, hI.e_h_nonneg]) fun l' hl' => ?_
      have hb := (I.G.sub_le_rowShortfall I.baseTable I.M₀ hl').trans (hbase_short a)
      have hA' : ∀ t, A' a t = I.baseTable a t +
          ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0)) + E a t := by
        intro t; unfold E; ring
      have hy1 := ite_sub_ite_abs_le (y' a) hlj l'
      have hy2 := ite_sub_ite_abs_le (y' a) hlj (I.M₀ a)
      have hya : |y' a| ≤ ymax := by
        rcases hy' with h | h <;> rw [h]
        · exact hI.y_le a
        · simp only [Pi.neg_apply, abs_neg]; exact hI.y_le a
      have he1 := hE a l'
      have he2 := hE a (I.M₀ a)
      rw [hA', hA']
      have := abs_le.mp hy1
      have := abs_le.mp hy2
      have := abs_le.mp he1
      have := abs_le.mp he2
      linarith
    obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := I.G.raisedTable_minSubsidy_properties hMne A'
      hM₀mem hMmem hMopt (by linarith [hI.t₀_nonneg, hI.e_h_nonneg]) hshort'
      (by unfold FundedInput.hEx; positivity) hD hlossD
    rw [hcard] at hslack hsum
    have hp_sum : ∑ l : Fin k, p l ≤ 1 / 4 := by
      refine hsum.trans (le_trans ?_ hI.afford)
      have : I.hEx / (k : ℝ) = I.g / (10 * (k : ℝ) ^ 2) := by
        unfold FundedInput.hEx; field_simp
      rw [this]
    have hMperf : I.G.IsPerfectMatching M := I.G.mem_perfectMatchings.mp hMmem
    have hpay := payOpen_spec V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots hI.pool_disj
      I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos hI.out_disj
      hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved L hLvalid M hMperf p
      hsupp hp_sum (I.hEx / k) (by unfold FundedInput.hEx; positivity) (.delete D)
      ⟨hD, hDne, hMD⟩ (fun i l hil => hslack i l hil) hfloor_hEx hlen
    refine hpay.mono_post fun out ⟨hv, hext⟩ => ⟨hv, ?_⟩
    cases out with
    | continuation grants tail tailVal G' newScores M' =>
        have hG' : G' = ⟨I.G.edges \ D⟩ := hext
        subst hG'
        have hj1 : 1 ≤ I.G.titleDeg jl.1 := by
          obtain ⟨u, hu⟩ := hSne
          exact Finset.card_pos.mpr ⟨u, hSsub hu⟩
        refine ⟨jl.1, hj1, le_trans ?_ hdeg⟩
        refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_)
        rw [BipOpenGraph.mem_readers] at hi ⊢
        obtain ⟨hiG, hiD⟩ := Finset.mem_sdiff.mp hi
        simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
        refine ⟨hiG, fun ⟨_, hiS⟩ => hiD (Finset.mem_image.mpr ⟨i, hiS, rfl⟩)⟩
    | completion => trivial
    | division => trivial
  · -- Connected but no degree-halving choice: impossible
    exfalso
    obtain ⟨-, -, -, -, hrest⟩ := LastScale.funded_exchange_degree_halving I.G hMne
      (k := k) (le_of_eq hcard) I.baseTable I.y hgpos hI.range (ζ := I.ζ) rfl
    obtain ⟨j, l, y', iHigh, uMin, S, M₀', -, hy', hiHigh, hSsub, hScard, -, -, -, -, -, -,
      hlj, hforce, hdeg, -⟩ := hrest hconn
    have hSne : S.Nonempty := by
      have h1 : 1 ≤ I.G.titleDeg j := Finset.card_pos.mpr
        ⟨iHigh, LastScale.survivingGraph_readers_subset j hiHigh⟩
      exact Finset.card_pos.mp (by omega)
    exact hex ⟨(j, l), y', S, hy', hlj, hSne, hSsub, hdeg, hforce⟩
  · -- Disconnected surviving graph: pay for the pruned edges and divide
    set D := I.G.edges.filter fun e => I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ e.1 e.2
    set M := Classical.choose (I.G.exists_max_matching hMne I.baseTable)
    obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (I.G.exists_max_matching hMne I.baseTable)
    set p := I.G.minSubsidy (raisedTable I.baseTable D I.ζ) M
    have hlossD : ∀ i l, (i, l) ∈ D → I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ i l :=
      fun i l h => (Finset.mem_filter.mp h).2
    obtain ⟨-, -, hsupp, hslack, hsum, -⟩ := I.G.raisedTable_minSubsidy_properties hMne
      I.baseTable hM₀mem hMmem hMopt hI.t₀_nonneg hbase_short hζpos (Finset.filter_subset _ _)
      hlossD
    rw [hcard] at hslack hsum
    have hp_sum : ∑ l : Fin k, p l ≤ 1 / 4 := by
      refine hsum.trans (le_trans ?_ hI.afford)
      have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have h0 : 10 * (k : ℝ) ^ 2 ≤ 100 * (k : ℝ) ^ 2 * k := by
        have := mul_le_mul_of_nonneg_left hk1R (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ) ^ 2)
        linarith
      have h1 : I.ζ / (k : ℝ) ≤ I.g / (10 * (k : ℝ) ^ 2) := by
        unfold FundedInput.ζ
        rw [div_div]
        exact div_le_div_of_nonneg_left hgpos.le (by positivity) h0
      have h2 : 0 ≤ 2 * ymax + 2 * e_h := by linarith [hI.e_h_nonneg]
      exact mul_le_mul_of_nonneg_left (by linarith) hk2pos.le
    have hMperf : I.G.IsPerfectMatching M := I.G.mem_perfectMatchings.mp hMmem
    have hMs : (LastScale.survivingGraph I.G hMne I.baseTable I.ζ).IsPerfectMatching M :=
      BipOpenGraph.mem_perfectMatchings.mp
        (LastScale.max_matching_mem_surviving I.G hMne I.baseTable hMmem hMopt hζpos)
    have hpay := payOpen_spec V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots hI.pool_disj
      I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos hI.out_disj
      hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved I.L₀ hI.L₀_valid M
      hMperf p hsupp hp_sum (I.ζ / k) (by positivity)
      (.split (LastScale.survivingGraph I.G hMne I.baseTable I.ζ))
      ⟨fun e he => (LastScale.mem_survivingGraph_edges.mp he).1, fun h => hconn h.1, hMs⟩
      (fun i l hil => by
        obtain ⟨hilG, hilS⟩ := Finset.mem_sdiff.mp hil
        refine hslack i l (Finset.mem_filter.mpr ⟨hilG, ?_⟩)
        by_contra hnl
        exact hilS (LastScale.mem_survivingGraph_edges.mpr ⟨hilG, hnl⟩))
      hfloor hlen
    refine hpay.mono_post fun out ⟨hv, hext⟩ => ⟨hv, ?_⟩
    cases out with
    | continuation => exact hext.elim
    | completion => trivial
    | division => trivial


/-! ### Paying for the fine-stock marks on the reserve -/

open Classical in
/-- **Paying for the fine-stock marks on the reserve** (Lemma C.5, the unfunded branch). The saved
layout `L₀` holds everything outside the paying pool (the calibrated reserve). In pool units its table
is within `ε` of a model with the saved matching `M₀` as exact favorite, and each mark of `D` trails
the model by at least `h`. An optimal matching is supported with the marks raised by `h / (2k)`, and
the payment of `payOpen` either deletes the marks or divides on the saved account. -/
noncomputable def payMarksOpen {n k : ℕ} (hk : 0 < k) (rd : Fin k → Fin n) (r₀ : Fin k)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot) (poolVal : Fin k → ℝ) (runRefVal : ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ) (L₀ : HoldLayout k)
    (M₀ : Fin k ≃ Fin k) (D : Finset (Fin k × Fin k)) (h : ℝ) : RWTree n (UnitLastOutcome k) :=
  if hMne : G.perfectMatchings.Nonempty then
    let A : Fin k → Fin k → ℝ := fun i l => (scores i l + L₀.tbl i l) / poolVal i
    let M := Classical.choose (G.exists_max_matching hMne A)
    payOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ L₀ M
      (G.minSubsidy (raisedTable A D (h / 2)) M) (h / (2 * k)) (.delete D)
  else .pure (.completion (fun _ => []) (Equiv.refl _))

lemma rowShortfall_le_mul_of_div {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    (Aabs : Fin k → Fin k → ℝ) (c : Fin k → ℝ) (M : Fin k ≃ Fin k) (hM : G.IsPerfectMatching M)
    {t : ℝ} (a : Fin k) (hc : 0 < c a)
    (h : G.rowShortfall (fun a' t' => Aabs a' t' / c a') M a ≤ t) :
    G.rowShortfall Aabs M a ≤ t * c a := by
  have ht : 0 ≤ t := (G.rowShortfall_nonneg_of_mem _ (hM a)).trans h
  refine OracleLastStep2.rowShortfall_le_of_forall _ M a (mul_nonneg ht hc.le) fun l hl => ?_
  have h1 : Aabs a l / c a - Aabs a (M a) / c a ≤ t :=
    (G.sub_le_rowShortfall (fun a' t' => Aabs a' t' / c a') M hl).trans h
  rw [← sub_div, div_le_iff₀ hc] at h1
  exact h1

theorem payMarksOpen_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : L₀.Valid V rd outside) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (Amodel : Fin k → Fin k → ℝ)
    (hfav : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M₀ i))
    (D : Finset (Fin k × Fin k)) (hD : D ⊆ G.edges) (hDne : D.Nonempty) {h ε : ℝ} (hh : 0 < h)
    (hgap : ∀ i l, (i, l) ∈ D → h ≤ Amodel i (M₀ i) - Amodel i l)
    (herr : ∀ i l, |(scores i l + L₀.tbl i l) / poolVal i - Amodel i l| ≤ ε)
    (hεh : ε ≤ h / (8 * (k : ℝ))) (hετ : 2 * ε ≤ tauParam k) (hh4 : 3 * (k : ℝ) * h ≤ 1)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac (h / (2 * k)) runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ (PayGoal.delete D).Extra G out)
      (payOpenBound k G.numEdges (otherSlots.length + 1))
      (payMarksOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ D h) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hM₀mem : M₀ ∈ G.perfectMatchings := G.mem_perfectMatchings.mpr hM₀
  have hMne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀mem⟩
  set A : Fin k → Fin k → ℝ := fun i l => (scores i l + L₀.tbl i l) / poolVal i with hA
  obtain ⟨-, -, hrow, -, hloss, -⟩ := LastScale.fine_stock_marks_payable G hMne hcard Amodel A
    hM₀mem hfav hD hh hgap herr hεh
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr ⟨0, hk⟩ ⟨0, hk⟩)
  set M := Classical.choose (G.exists_max_matching hMne A)
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (G.exists_max_matching hMne A)
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := G.raisedTable_minSubsidy_properties hMne A hM₀mem
    hMmem hMopt (by linarith) hrow (by positivity : 0 < h / 2) hD hloss
  rw [hcard] at hslack hsum
  have hp_sum : ∑ l : Fin k, G.minSubsidy (raisedTable A D (h / 2)) M l ≤ 1 / 4 := by
    refine hsum.trans ?_
    have h1 : (k : ℝ) ^ 2 * (2 * ε + h / 2 / k) ≤ (k : ℝ) ^ 2 * (h / (4 * k) + h / (2 * k)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 2 * ε ≤ h / (4 * k) := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hεh
        linarith
      rw [div_div]
      linarith
    have h2 : (k : ℝ) ^ 2 * (h / (4 * k) + h / (2 * k)) = 3 * k * h / 4 := by
      field_simp; ring
    linarith
  have hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a := by
    intro a
    have h1 := rowShortfall_le_mul_of_div (fun a' t => scores a' t + L₀.tbl a' t) poolVal M₀ hM₀
      a (hpool_pos a) ((hrow a).trans hετ)
    linarith [mul_comm (tauParam k) (poolVal a)]
  unfold payMarksOpen
  rw [dite_eq_left hMne]
  exact payOpen_spec V hk rd r₀ bankSet outside runSlot otherSlots hpool poolVal hpoolVal hpool_pos
    runRefVal hrunRef hrun_pos hout_disj hout_cover G scores L₀ hL₀ M₀ hM₀ hshort₀ L₀ hL₀ M
    (G.mem_perfectMatchings.mp hMmem) _ hsupp hp_sum (h / (2 * k)) (by positivity) (.delete D)
    ⟨hD, hDne, hMD⟩ (fun i l hil => by rw [← div_div]; exact hslack i l hil) hfloor hlen


/-! ### Measured exits with constant refunds (Lemma A.2) -/

lemma slotStepIntegral_const {rem : List CakeSlot} (hrem : SlotsDisjoint rem) (c : ℝ)
    (v : CakeValuation) : slotStepIntegral rem (fun _ => c) v = c * v.val (slotListSet rem) := by
  unfold slotStepIntegral
  rw [← Finset.mul_sum, sum_fin_get_eq_map_sum rem (fun s => v.val s.toSet),
    val_slotListSet_eq_sum v rem hrem]

lemma slotStepIntegral_const_mul_indicator {rem : List CakeSlot} (c : ℝ)
    (S : Finset (Fin rem.length)) (v : CakeValuation) :
    slotStepIntegral rem (fun r => c * indicatorStep rem S r) v =
      c * ∑ r ∈ S, v.val (rem.get r).toSet := by
  unfold slotStepIntegral indicatorStep
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  congr 1
  ext r
  simp

/-- A measured division on an account whose unspent slots `rem` carry constant refund rates `ρ`:
the residual density is the constant `1 - ∑ ρ`, so effective shares are physical shares. -/
noncomputable def refundedExit {k : ℕ} (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot)
    (remVals : Fin k → List ℝ) (preScores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ) (S : Finset (Fin rem.length))
    (r_range : ℝ) (i₁ i₂ : Fin k) : UnitLastOutcome k :=
  .division preGrants rem remVals preScores G M (fun b _ => ρ b) w_star
    (.measured (indicatorStep rem S) r_range i₁ i₂)

theorem refundedExit_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet : Set ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
    (preScores : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ)
    (S : Finset (Fin rem.length)) (r_range : ℝ) (i₁ i₂ : Fin k)
    (hpre : ∀ b, SlotsDisjoint (preGrants b)) (hrem : SlotsDisjoint rem)
    (hpw : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj : ∀ b, Disjoint (slotListSet (preGrants b)) (slotListSet rem))
    (hcover : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ slotListSet rem = bankSet)
    (hremVals : ∀ a, remVals a = rem.map (fun s => (V (rd a)).val s.toSet))
    (hpreScores : ∀ a b, (a, b) ∈ G.edges →
      preScores a b = scores a b + (V (rd a)).val (slotListSet (preGrants b)))
    (hρ : ∀ b, 0 ≤ ρ b)
    (hw_lo : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star) (hw : w_star ≤ 1 - ∑ b : Fin k, ρ b)
    (hcard : (Finset.univ.filter fun b : Fin k => ρ b ≠ 0).card ≤ 2 * H_levels k + 4)
    (hM : G.IsPerfectMatching M)
    (hshort : ∀ a, G.rowShortfall
        (fun a' b' => preScores a' b' + ρ b' * (V (rd a')).val (slotListSet rem)) M a ≤
      tauParam k * ((1 - ∑ b : Fin k, ρ b) * (V (rd a)).val (slotListSet rem)))
    (hpos : ∀ a, 0 < (V (rd a)).val (slotListSet rem))
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hr_gap : r_range ≤
      |(∑ r ∈ S, (V (rd i₁)).val (rem.get r).toSet) / (V (rd i₁)).val (slotListSet rem) -
        (∑ r ∈ S, (V (rd i₂)).val (rem.get r).toSet) / (V (rd i₂)).val (slotListSet rem)|)
    (hlen : rem.length ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid V rd bankSet G scores
      (refundedExit preGrants rem remVals preScores G M ρ w_star S r_range i₁ i₂) := by
  have h1000 : (0 : ℝ) < 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hΔpos : 0 < 1 - ∑ b : Fin k, ρ b :=
    lt_of_lt_of_le (lt_of_lt_of_le (zpow_pos h1000 _) hw_lo) hw
  have hres : ∀ a, slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (V (rd a)) =
      (1 - ∑ b : Fin k, ρ b) * (V (rd a)).val (slotListSet rem) :=
    fun a => slotStepIntegral_const hrem _ _
  have hmeas : ∀ a, slotStepIntegral rem
      (fun r => (1 - ∑ b : Fin k, ρ b) * indicatorStep rem S r) (V (rd a)) =
      (1 - ∑ b : Fin k, ρ b) * ∑ r ∈ S, (V (rd a)).val (rem.get r).toSet :=
    fun a => slotStepIntegral_const_mul_indicator _ _ _
  refine ⟨hpre, hrem, hpw, hdisj, hcover, hremVals, hpreScores, subset_rfl, ?_, fun b _ => hρ b,
    hw_lo, fun _ => hw, ?_, hM, fun a => ?_, ⟨fun a => ?_, fun r => ?_, hr_lo, ?_⟩, hlen⟩
  · intro a b hab hnot; exact absurd hab hnot
  · refine le_trans (Finset.card_le_card fun b hb => ?_) hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    obtain ⟨_, hr⟩ := hb
    exact hr
  · have hfun : (fun a' b' => preScores a' b' + slotStepIntegral rem (fun _ => ρ b') (V (rd a'))) =
        (fun a' b' => preScores a' b' + ρ b' * (V (rd a')).val (slotListSet rem)) := by
      funext a' b'; rw [slotStepIntegral_const hrem]
    rw [hfun, hres]; exact hshort a
  · rw [hres]; exact mul_pos hΔpos (hpos a)
  · unfold indicatorStep; split_ifs <;> norm_num
  · rw [hmeas, hmeas, hres, hres, mul_div_mul_left _ _ hΔpos.ne',
      mul_div_mul_left _ _ hΔpos.ne']
    exact hr_gap

/-! ### The rates of the two-crop refund -/

section TwoCrop

variable {k : ℕ} [NeZero k]

/-- The share of a crop in the combined bank of a row (`0` on a null row). -/
noncomputable def cropShare (X D : Fin k → ℝ) (i : Fin k) : ℝ := X i / D i

/-- The least crop share over the rows. -/
noncomputable def minShare (X D : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (cropShare X D)

lemma minShare_le (X D : Fin k → ℝ) (i : Fin k) : minShare X D ≤ cropShare X D i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_minShare (X D : Fin k → ℝ) : ∃ i, cropShare X D i = minShare X D := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cropShare X D)
  exact ⟨i, hi.symm⟩

/-- **The algebra of Lemma A.2.** Let the crops `R, Q` and the available chart `C` have values
`R_i, Q_i, c_i ≥ 0` with combined value `D_i = c_i + R_i + Q_i > 0` in every row, and suppose that
`Q_u = w R_u` for one row and `|Q_v - w R_v| > θ D_v` for another, with `0 < w ≤ 1`. With the refund
rates `min x` and `min y` of the shares `x = R / D` and `y = Q / D`, every row is refunded at most
its own withdrawal, the residual `Δ = 1 - min x - min y` is at least `θ / 2`, and one of the two
crops has share range at least `θ / 2`. -/
theorem twoCrop_rates (R Q c : Fin k → ℝ) (hR : ∀ i, 0 ≤ R i) (hQ : ∀ i, 0 ≤ Q i)
    (hc : ∀ i, 0 ≤ c i) (hD : ∀ i, 0 < c i + R i + Q i) {w θ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {u v : Fin k} (hu : Q u = w * R u)
    (hv : θ * (c v + R v + Q v) < |Q v - w * R v|) :
    (∀ i, minShare R (fun i => c i + R i + Q i) * (c i + R i + Q i) ≤ R i) ∧
    (∀ i, minShare Q (fun i => c i + R i + Q i) * (c i + R i + Q i) ≤ Q i) ∧
    0 ≤ minShare R (fun i => c i + R i + Q i) ∧ 0 ≤ minShare Q (fun i => c i + R i + Q i) ∧
    θ / 2 ≤ 1 - minShare R (fun i => c i + R i + Q i) - minShare Q (fun i => c i + R i + Q i) ∧
    ((θ / 2 ≤ |R v / (c v + R v + Q v) - R u / (c u + R u + Q u)|) ∨
      (θ / 2 ≤ |Q v / (c v + R v + Q v) - Q u / (c u + R u + Q u)|)) := by
  set D : Fin k → ℝ := fun i => c i + R i + Q i with hDdef
  have hx : ∀ i, minShare R D * D i ≤ R i := fun i => by
    have := minShare_le R D i
    unfold cropShare at this
    rwa [le_div_iff₀ (hD i)] at this
  have hy : ∀ i, minShare Q D * D i ≤ Q i := fun i => by
    have := minShare_le Q D i
    unfold cropShare at this
    rwa [le_div_iff₀ (hD i)] at this
  have hx0 : 0 ≤ minShare R D := by
    obtain ⟨i, hi⟩ := exists_minShare R D
    rw [← hi]; exact div_nonneg (hR i) (hD i).le
  have hy0 : 0 ≤ minShare Q D := by
    obtain ⟨i, hi⟩ := exists_minShare Q D
    rw [← hi]; exact div_nonneg (hQ i) (hD i).le
  -- shares at `u` and `v`
  set xu := R u / D u
  set xv := R v / D v
  set yu := Q u / D u
  set yv := Q v / D v
  have hDu := hD u
  have hDv := hD v
  have hyu : yu = w * xu := by
    simp only [yu, xu]; rw [hu]; ring
  have hsep : θ < |yv - w * xv| := by
    have : yv - w * xv = (Q v - w * R v) / D v := by simp only [yv, xv]; field_simp
    rw [this, abs_div, abs_of_pos hDv, lt_div_iff₀ hDv]
    exact hv
  have hrange : θ / 2 ≤ |xv - xu| ∨ θ / 2 ≤ |yv - yu| := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have : |yv - w * xv| ≤ |yv - yu| + w * |xv - xu| := by
      have e : yv - w * xv = (yv - yu) - w * (xv - xu) := by rw [hyu]; ring
      rw [e]
      calc |(yv - yu) - w * (xv - xu)| ≤ |yv - yu| + |w * (xv - xu)| := abs_sub _ _
        _ = |yv - yu| + w * |xv - xu| := by rw [abs_mul, abs_of_pos hw]
    have : w * |xv - xu| ≤ |xv - xu| := by
      have := abs_nonneg (xv - xu)
      nlinarith
    linarith
  -- `Δ` bounds both share ranges
  have hsum_le : ∀ i, R i / D i + Q i / D i ≤ 1 := fun i => by
    rw [← add_div, div_le_one (hD i)]; linarith [hc i]
  have hΔx : ∀ i j, R i / D i - R j / D j ≤ 1 - minShare R D - minShare Q D := by
    intro i j
    have h1 := minShare_le R D j
    have h2 := minShare_le Q D i
    have h3 := hsum_le i
    unfold cropShare at h1 h2
    linarith
  have hΔy : ∀ i j, Q i / D i - Q j / D j ≤ 1 - minShare R D - minShare Q D := by
    intro i j
    have h1 := minShare_le Q D j
    have h2 := minShare_le R D i
    have h3 := hsum_le i
    unfold cropShare at h1 h2
    linarith
  refine ⟨hx, hy, hx0, hy0, ?_, hrange⟩
  rcases hrange with h | h
  · rcases le_abs'.mp h with h' | h'
    · linarith [hΔx u v]
    · linarith [hΔx v u]
  · rcases le_abs'.mp h with h' | h'
    · linarith [hΔy u v]
    · linarith [hΔy v u]

end TwoCrop


/-! ### Reading unit-level guarantees off lifted outcomes -/

/-- A lifted continuation carries the graph, scores and matching of a unit continuation. -/
lemma sameShape_continuation {k : ℕ} {u : UnitLastOutcome k} {grants : Fin k → Chart}
    {tail : Chart} {tailVals : Fin k → List ℝ} {G' : BipOpenGraph (Fin k) (Fin k)}
    {ns : Fin k → Fin k → ℝ} {M' : Fin k ≃ Fin k}
    (h : SameShape u (.continuation grants tail tailVals G' ns M')) :
    ∃ g t tv, u = .continuation g t tv G' ns M' := by
  cases u with
  | continuation g t tv G'' ns' M'' =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨g, t, tv, rfl⟩
  | completion => exact h.elim
  | division => exact h.elim

/-- Degree halving of a unit continuation survives the lift. -/
lemma halvesDegree_of_sameShape {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {u : UnitLastOutcome k} {out : TrialOutcome k} (hu : HalvesDegree G u)
    (h : SameShape u out) :
    match out with
    | .continuation _ _ _ G' _ _ => ∃ j, 1 ≤ G.titleDeg j ∧ 2 * G'.titleDeg j ≤ G.titleDeg j
    | _ => True := by
  cases out with
  | continuation grants tail tailVals G' ns M' =>
      obtain ⟨g, t, tv, rfl⟩ := sameShape_continuation h
      exact hu
  | completion => trivial
  | division => trivial

/-- The deletion guarantee of a unit continuation survives the lift. -/
lemma deletes_of_sameShape {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {D : Finset (Fin k × Fin k)} {u : UnitLastOutcome k} {out : TrialOutcome k}
    (hu : (PayGoal.delete D).Extra G u) (h : SameShape u out) :
    match out with
    | .continuation _ _ _ G' _ _ => G' = ⟨G.edges \ D⟩
    | _ => True := by
  cases out with
  | continuation grants tail tailVals G' ns M' =>
      obtain ⟨g, t, tv, rfl⟩ := sameShape_continuation h
      exact hu
  | completion => trivial
  | division => trivial

end LeanCubic.UpperBound.OracleLastStep2c
