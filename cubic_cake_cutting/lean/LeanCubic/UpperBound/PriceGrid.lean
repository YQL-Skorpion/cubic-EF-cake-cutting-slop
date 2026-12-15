import LeanCubic.Model
import LeanCubic.AppendixI.Markets
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import Mathlib

/-!
# Appendix B.2: Accurate allocation around fixed holdings (`Lemma B.1`, `res:B.1`)

This module formalizes Section B.2 (PDF pp. 28–30) of *Optimal Query Complexity of Exact
Envy-Free Cake Cutting*: allocating a recorded bank accurately around existing holdings with a
price grid.

* **Charts and primitives.** Recorded charts (`RChart`: segments `[a, b]`/`[a, b)` with recorded
  values in every row), splitting at a position, and Robertson–Webb primitives in `RWTree`
  (`markPos`: a chart cut with one cut query; `readLeft`: reading a left piece in all rows).
* **Constructing the grid.** Equal-income markets on recorded cells plus a private good worth
  `δ₀ = P/(4k)` (`eqU`, `eqPrice`, `gridOwner`, `grid_market_facts`), the grid loop
  (`buildGrid`, `spec_buildGrid`): every row with enough value left marks `P u_i / 2`, the cell ends
  at the earliest mark or at the prescribed join; a mark-stopped cell raises `∑ log u_i` by at least
  `log(1 + P/2)` (`mark_stopped_potential`, `mark_stopped_count`), each cell costs at most `P/2`,
  and whole cells are assigned by Lemma I.3 into stacks of price in `[1 − 3P/4, 1 + P/2]`
  (`stack_facts`).
* **Withdrawing whole cells.** The circular price-window withdrawal with the exponential-moment
  argument and a union bound over rows (`exists_circular_withdrawal`).
* **Uniform-fraction stack rounding.** Moment-preserving rounding: vertex reduction to at most
  `k` fractional cells (`exists_vertex_weights`) and weighted-median half-value bisection reducing
  the active mass by a factor `3/4` per level (`roundStack`, `spec_roundStack`).
* **One round and Lemma B.1.** Parameters `J, a, s, P, π, γ` (`prmJ`, `prmA`, ...), the round
  (`roundStep`, `spec_roundStep`), the quadratic column correction
  (`quadratic_correction_identity`, `next_round_support`, `support_propagates`), the two-step bank
  decay, the final allocation, and **Lemma B.1** (`LeanCubic.UpperBound.lemma_B_1_accurate_allocation`,
  `LeanCubic.UpperBound.lemma_B_1_subsidy_range_variant`) with query bound
  `O((b + 1) k^{45/16} log(2k))` (`b1Budget_bound`).
-/

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory

/-! ### A. Segments and recorded charts -/

/-- A segment of the cake: `[a, b]` if `rc = true` and `[a, b)` if `rc = false`. -/
structure Seg where
  a : ℝ
  b : ℝ
  rc : Bool

namespace Seg

/-- The set of points of a segment. -/
def toSet (s : Seg) : Set ℝ := if s.rc then Icc s.a s.b else Ico s.a s.b

/-- A segment is valid if `0 ≤ a ≤ b ≤ 1`. -/
def Valid (s : Seg) : Prop := 0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 1

lemma toSet_subset_Icc (s : Seg) : s.toSet ⊆ Icc s.a s.b := by
  unfold toSet; split_ifs
  · exact le_rfl
  · exact Ico_subset_Icc_self

lemma Ico_subset_toSet (s : Seg) : Ico s.a s.b ⊆ s.toSet := by
  unfold toSet; split_ifs
  · exact Ico_subset_Icc_self
  · exact le_rfl

lemma measurableSet_toSet (s : Seg) : MeasurableSet s.toSet := by
  unfold toSet; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

lemma val_toSet (v : CakeValuation) (s : Seg) : v.val s.toSet = v.val (Icc s.a s.b) := by
  apply le_antisymm (v.val_mono s.toSet_subset_Icc)
  by_cases hab : s.a ≤ s.b
  · calc v.val (Icc s.a s.b) = v.val (Ico s.a s.b ∪ {s.b}) := by
          rw [Ico_union_right hab]
      _ ≤ v.val (Ico s.a s.b) + v.val {s.b} := by
          unfold CakeValuation.val
          exact measureReal_union_le _ _
      _ = v.val (Ico s.a s.b) := by rw [v.val_singleton, add_zero]
      _ ≤ v.val s.toSet := v.val_mono s.Ico_subset_toSet
  · rw [Icc_eq_empty hab, v.val_empty]; exact v.val_nonneg _

lemma Valid.subset_cake {s : Seg} (hs : s.Valid) : s.toSet ⊆ Cake := fun _ hx =>
  ⟨hs.1.trans (s.toSet_subset_Icc hx).1, (s.toSet_subset_Icc hx).2.trans hs.2.2⟩

lemma Valid.isCakeInterval {s : Seg} (hs : s.Valid) : IsCakeInterval s.toSet := by
  refine ⟨hs.subset_cake, s.a, s.b, ?_⟩
  unfold toSet; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Left piece `[a, x)` of a segment. -/
def left (s : Seg) (x : ℝ) : Seg := ⟨s.a, x, false⟩

/-- Right piece `[x, b]` or `[x, b)` of a segment. -/
def right (s : Seg) (x : ℝ) : Seg := ⟨x, s.b, s.rc⟩

lemma left_toSet (s : Seg) (x : ℝ) : (s.left x).toSet = Ico s.a x := by
  simp [left, toSet]

lemma right_toSet (s : Seg) (x : ℝ) :
    (s.right x).toSet = if s.rc then Icc x s.b else Ico x s.b := rfl

lemma disjoint_left_right (s : Seg) (x : ℝ) : Disjoint (s.left x).toSet (s.right x).toSet := by
  rw [left_toSet, Set.disjoint_left]
  intro y hy hy'
  have := (s.right x).toSet_subset_Icc hy'
  simp only [right] at this
  exact absurd this.1 (not_le.mpr hy.2)

lemma left_union_right (s : Seg) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.left x).toSet ∪ (s.right x).toSet = s.toSet := by
  rw [left_toSet, right_toSet]
  unfold toSet
  split_ifs
  · exact Ico_union_Icc_eq_Icc hax hxb
  · exact Ico_union_Ico_eq_Ico hax hxb

lemma left_subset (s : Seg) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.left x).toSet ⊆ s.toSet := by
  rw [← s.left_union_right hax hxb]; exact subset_union_left

lemma right_subset (s : Seg) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.right x).toSet ⊆ s.toSet := by
  rw [← s.left_union_right hax hxb]; exact subset_union_right

lemma Valid.left {s : Seg} (hs : s.Valid) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.left x).Valid := ⟨hs.1, hax, hxb.trans hs.2.2⟩

lemma Valid.right {s : Seg} (hs : s.Valid) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.right x).Valid := ⟨hs.1.trans hax, hxb, hs.2.2⟩

lemma val_left (v : CakeValuation) (s : Seg) (x : ℝ) :
    v.val (s.left x).toSet = v.val (Icc s.a x) := by
  rw [val_toSet]; rfl

lemma val_left_add_right (v : CakeValuation) (s : Seg) {x : ℝ} (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    v.val (s.left x).toSet + v.val (s.right x).toSet = v.val s.toSet := by
  rw [← s.left_union_right hax hxb, v.val_union_disjoint (s.disjoint_left_right x)
    (s.right x).measurableSet_toSet]

lemma val_left_mono (v : CakeValuation) (s : Seg) {x y : ℝ} (hxy : x ≤ y) :
    v.val (s.left x).toSet ≤ v.val (s.left y).toSet := by
  rw [left_toSet, left_toSet]
  exact v.val_mono (Ico_subset_Ico_right hxy)

end Seg

/-- A segment carrying recorded values `rv i` for each buyer row `i`. -/
structure RSeg (Buyer : Type) where
  seg : Seg
  rv : Buyer → ℝ

/-- A recorded chart: a list of recorded segments, in chart order. -/
abbrev RChart (Buyer : Type) := List (RSeg Buyer)

namespace RChart

variable {Buyer : Type}

/-- The set covered by a recorded chart. -/
def toSet (C : RChart Buyer) : Set ℝ := ⋃ s ∈ C, s.seg.toSet

/-- Recorded total value of a chart for buyer `i`. -/
def rval (C : RChart Buyer) (i : Buyer) : ℝ := (C.map (fun s => s.rv i)).sum

@[simp] lemma toSet_nil : toSet ([] : RChart Buyer) = ∅ := by simp [toSet]

@[simp] lemma toSet_cons (s : RSeg Buyer) (C : RChart Buyer) :
    toSet (s :: C) = s.seg.toSet ∪ toSet C := by simp [toSet]

@[simp] lemma toSet_append (C D : RChart Buyer) : toSet (C ++ D) = toSet C ∪ toSet D := by
  induction C with
  | nil => simp
  | cons s C ih => rw [List.cons_append, toSet_cons, toSet_cons, ih, union_assoc]

@[simp] lemma rval_nil (i : Buyer) : rval ([] : RChart Buyer) i = 0 := by simp [rval]

@[simp] lemma rval_cons (s : RSeg Buyer) (C : RChart Buyer) (i : Buyer) :
    rval (s :: C) i = s.rv i + rval C i := by simp [rval]

@[simp] lemma rval_append (C D : RChart Buyer) (i : Buyer) :
    rval (C ++ D) i = rval C i + rval D i := by simp [rval]

lemma measurableSet_toSet (C : RChart Buyer) : MeasurableSet (toSet C) := by
  induction C with
  | nil => simp
  | cons s C ih => rw [toSet_cons]; exact s.seg.measurableSet_toSet.union ih

lemma subset_toSet {C : RChart Buyer} {s : RSeg Buyer} (hs : s ∈ C) :
    s.seg.toSet ⊆ toSet C := by
  intro y hy
  simp only [toSet, mem_iUnion]
  exact ⟨s, hs, hy⟩

lemma toSet_mono_sublist {C D : RChart Buyer} (h : C.Sublist D) : toSet C ⊆ toSet D := by
  intro y hy
  simp only [toSet, mem_iUnion] at hy ⊢
  obtain ⟨s, hs, hy⟩ := hy
  exact ⟨s, h.subset hs, hy⟩

/-- A recorded chart is correct for profile `V` and readers `rd`: valid, pairwise disjoint
segments whose recorded values are the true values. -/
structure OK {n : ℕ} (V : Fin n → CakeValuation) (rd : Buyer → Fin n) (C : RChart Buyer) :
    Prop where
  valid : ∀ s ∈ C, s.seg.Valid
  disj : C.Pairwise (fun s t => Disjoint s.seg.toSet t.seg.toSet)
  recd : ∀ s ∈ C, ∀ i, s.rv i = (V (rd i)).val s.seg.toSet

variable {n : ℕ} {V : Fin n → CakeValuation} {rd : Buyer → Fin n}

lemma ok_nil : OK V rd ([] : RChart Buyer) := ⟨by simp, List.Pairwise.nil, by simp⟩

lemma OK.tail {s : RSeg Buyer} {C : RChart Buyer} (h : OK V rd (s :: C)) : OK V rd C :=
  ⟨fun t ht => h.valid t (List.mem_cons_of_mem _ ht), (List.pairwise_cons.mp h.disj).2,
    fun t ht => h.recd t (List.mem_cons_of_mem _ ht)⟩

lemma OK.disjoint_head {s : RSeg Buyer} {C : RChart Buyer} (h : OK V rd (s :: C)) :
    Disjoint s.seg.toSet (toSet C) := by
  rw [toSet, Set.disjoint_iUnion₂_right]
  exact fun t ht => (List.pairwise_cons.mp h.disj).1 t ht

lemma ok_cons {s : RSeg Buyer} {C : RChart Buyer} (hs : s.seg.Valid)
    (hrec : ∀ i, s.rv i = (V (rd i)).val s.seg.toSet) (hC : OK V rd C)
    (hd : Disjoint s.seg.toSet (toSet C)) : OK V rd (s :: C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hs
    · exact hC.valid t ht
  · refine List.pairwise_cons.mpr ⟨fun t ht => ?_, hC.disj⟩
    exact hd.mono_right (subset_toSet ht)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hrec
    · exact hC.recd t ht

lemma OK.append {C D : RChart Buyer} (hC : OK V rd C) (hD : OK V rd D)
    (hd : Disjoint (toSet C) (toSet D)) : OK V rd (C ++ D) := by
  induction C with
  | nil => simpa using hD
  | cons s C ih =>
      rw [toSet_cons, Set.disjoint_union_left] at hd
      rw [List.cons_append]
      refine ok_cons (hC.valid s List.mem_cons_self) (hC.recd s List.mem_cons_self)
        (ih hC.tail hd.2) ?_
      rw [toSet_append, Set.disjoint_union_right]
      exact ⟨hC.disjoint_head, hd.1⟩

lemma OK.left {C D : RChart Buyer} (h : OK V rd (C ++ D)) : OK V rd C :=
  ⟨fun s hs => h.valid s (List.mem_append_left _ hs), (List.pairwise_append.mp h.disj).1,
    fun s hs => h.recd s (List.mem_append_left _ hs)⟩

lemma OK.right {C D : RChart Buyer} (h : OK V rd (C ++ D)) : OK V rd D :=
  ⟨fun s hs => h.valid s (List.mem_append_right _ hs), (List.pairwise_append.mp h.disj).2.1,
    fun s hs => h.recd s (List.mem_append_right _ hs)⟩

lemma OK.disjoint_append {C D : RChart Buyer} (h : OK V rd (C ++ D)) :
    Disjoint (toSet C) (toSet D) := by
  rw [toSet, Set.disjoint_iUnion₂_left]
  intro s hs
  rw [toSet, Set.disjoint_iUnion₂_right]
  intro t ht
  exact (List.pairwise_append.mp h.disj).2.2 s hs t ht

/-- The true value of a correct chart is its recorded total. -/
lemma OK.val_eq {C : RChart Buyer} (h : OK V rd C) (i : Buyer) :
    (V (rd i)).val (toSet C) = rval C i := by
  induction C with
  | nil => simp
  | cons s C ih =>
      rw [toSet_cons, (V (rd i)).val_union_disjoint h.disjoint_head (measurableSet_toSet C),
        ih h.tail, rval_cons, h.recd s List.mem_cons_self i]

lemma OK.rval_nonneg {C : RChart Buyer} (h : OK V rd C) (i : Buyer) : 0 ≤ rval C i := by
  rw [← h.val_eq i]; exact (V (rd i)).val_nonneg _

lemma OK.subset_cake {C : RChart Buyer} (h : OK V rd C) : toSet C ⊆ Cake := by
  intro x hx
  simp only [toSet, mem_iUnion] at hx
  obtain ⟨s, hs, hx⟩ := hx
  exact (h.valid s hs).subset_cake hx

lemma OK.isCakeBundle {C : RChart Buyer} (h : OK V rd C) : IsCakeBundle (toSet C) := by
  refine ⟨C.map (fun s => s.seg.toSet), ?_, ?_⟩
  · intro I hI
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI
    exact (h.valid s hs).isCakeInterval
  · ext x; simp [toSet]

/-- Concatenation of a list of charts. -/
def join (L : List (RChart Buyer)) : RChart Buyer := L.flatten

@[simp] lemma toSet_join (L : List (RChart Buyer)) : toSet (join L) = ⋃ C ∈ L, toSet C := by
  induction L with
  | nil => simp [join]
  | cons C L ih =>
      simp only [join, List.flatten_cons, toSet_append] at ih ⊢
      rw [ih]; simp

@[simp] lemma rval_join (L : List (RChart Buyer)) (i : Buyer) :
    rval (join L) i = (L.map (fun C => rval C i)).sum := by
  induction L with
  | nil => simp [join]
  | cons C L ih => simp only [join, List.flatten_cons, rval_append] at ih ⊢; rw [ih]; simp

lemma ok_join {L : List (RChart Buyer)} (hL : ∀ C ∈ L, OK V rd C)
    (hd : L.Pairwise (fun C D => Disjoint (toSet C) (toSet D))) : OK V rd (join L) := by
  induction L with
  | nil => exact ok_nil
  | cons C L ih =>
      simp only [join, List.flatten_cons]
      refine OK.append (hL C List.mem_cons_self)
        (ih (fun D hD => hL D (List.mem_cons_of_mem _ hD)) (List.pairwise_cons.mp hd).2) ?_
      change Disjoint (toSet C) (toSet (join L))
      rw [toSet_join, Set.disjoint_iUnion₂_right]
      exact fun D hD => (List.pairwise_cons.mp hd).1 D hD

/-! #### Splitting a chart at a position `(j, x)` -/

/-- Left part of a chart split at position `(j, x)`: the first `j` segments and `[a_j, x)`. -/
def splitL (C : RChart Buyer) (j : ℕ) (x : ℝ) (lv : Buyer → ℝ) : RChart Buyer :=
  C.take j ++ (match C[j]? with
    | some s => [⟨s.seg.left x, lv⟩]
    | none => [])

/-- Right part of a chart split at position `(j, x)`: `[x, b_j]` and the later segments. -/
def splitR (C : RChart Buyer) (j : ℕ) (x : ℝ) (lv : Buyer → ℝ) : RChart Buyer :=
  (match C[j]? with
    | some s => [⟨s.seg.right x, fun i => s.rv i - lv i⟩]
    | none => []) ++ C.drop (j + 1)

/-- A position `(j, x)` is legal in `C` if `j < C.length` and `a_j ≤ x ≤ b_j`. -/
def PosOK (C : RChart Buyer) (p : ℕ × ℝ) : Prop :=
  ∃ h : p.1 < C.length, C[p.1].seg.a ≤ p.2 ∧ p.2 ≤ C[p.1].seg.b

lemma splitL_eq (C : RChart Buyer) {j : ℕ} (hj : j < C.length) (x : ℝ) (lv : Buyer → ℝ) :
    splitL C j x lv = C.take j ++ [⟨C[j].seg.left x, lv⟩] := by
  simp [splitL, List.getElem?_eq_getElem hj]

lemma splitR_eq (C : RChart Buyer) {j : ℕ} (hj : j < C.length) (x : ℝ) (lv : Buyer → ℝ) :
    splitR C j x lv = ⟨C[j].seg.right x, fun i => C[j].rv i - lv i⟩ :: C.drop (j + 1) := by
  simp [splitR, List.getElem?_eq_getElem hj]

lemma decomp (C : RChart Buyer) {j : ℕ} (hj : j < C.length) :
    C = C.take j ++ C[j] :: C.drop (j + 1) := by
  simp

lemma toSet_split (C : RChart Buyer) {j : ℕ} (hj : j < C.length) {x : ℝ}
    (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b) (lv : Buyer → ℝ) :
    toSet (splitL C j x lv) ∪ toSet (splitR C j x lv) = toSet C := by
  rw [splitL_eq C hj, splitR_eq C hj]
  conv_rhs => rw [decomp C hj]
  simp only [toSet_append, toSet_cons, toSet_nil, union_empty]
  rw [← C[j].seg.left_union_right hax hxb]
  ext y; simp only [mem_union]; tauto

lemma splitL_subset (C : RChart Buyer) {j : ℕ} (hj : j < C.length) {x : ℝ}
    (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b) (lv : Buyer → ℝ) :
    toSet (splitL C j x lv) ⊆ toSet C := by
  rw [← toSet_split C hj hax hxb lv]; exact subset_union_left

lemma splitR_subset (C : RChart Buyer) {j : ℕ} (hj : j < C.length) {x : ℝ}
    (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b) (lv : Buyer → ℝ) :
    toSet (splitR C j x lv) ⊆ toSet C := by
  rw [← toSet_split C hj hax hxb lv]; exact subset_union_right

lemma ok_split (C : RChart Buyer) (hC : OK V rd C) {j : ℕ} (hj : j < C.length) {x : ℝ}
    (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b)
    {lv : Buyer → ℝ} (hlv : ∀ i, lv i = (V (rd i)).val (Icc C[j].seg.a x)) :
    OK V rd (splitL C j x lv) ∧ OK V rd (splitR C j x lv) ∧
      Disjoint (toSet (splitL C j x lv)) (toSet (splitR C j x lv)) := by
  have hdec := decomp C hj
  rw [hdec] at hC
  have hT := hC.left
  have hR := hC.right
  have hjv : C[j].seg.Valid := hR.valid _ List.mem_cons_self
  have hjrec := hR.recd _ List.mem_cons_self
  have hD := hR.tail
  have hTd : Disjoint (toSet (C.take j)) (toSet (C[j] :: C.drop (j + 1))) := hC.disjoint_append
  rw [toSet_cons, Set.disjoint_union_right] at hTd
  have hjD := hR.disjoint_head
  have hsl : (C[j].seg.left x).toSet ⊆ C[j].seg.toSet := C[j].seg.left_subset hax hxb
  have hsr : (C[j].seg.right x).toSet ⊆ C[j].seg.toSet := C[j].seg.right_subset hax hxb
  have hlrec : ∀ i, lv i = (V (rd i)).val (C[j].seg.left x).toSet := by
    intro i; rw [hlv i, Seg.val_left]
  have hrrec : ∀ i, C[j].rv i - lv i = (V (rd i)).val (C[j].seg.right x).toSet := by
    intro i
    rw [hjrec i, hlrec i, ← Seg.val_left_add_right (V (rd i)) C[j].seg hax hxb]; ring
  rw [splitL_eq C hj, splitR_eq C hj]
  refine ⟨?_, ?_, ?_⟩
  · refine hT.append (ok_cons (hjv.left hax hxb) hlrec ok_nil (by simp)) ?_
    simpa using hTd.1.mono_right hsl
  · exact ok_cons (hjv.right hax hxb) hrrec hD (hjD.mono_left hsr)
  · simp only [toSet_append, toSet_cons, toSet_nil, union_empty, Set.disjoint_union_left,
      Set.disjoint_union_right]
    exact ⟨⟨hTd.1.mono_right hsr, C[j].seg.disjoint_left_right x⟩, hTd.2, hjD.mono_left hsl⟩

lemma rval_splitL (C : RChart Buyer) {j : ℕ} (hj : j < C.length) (x : ℝ) (lv : Buyer → ℝ)
    (i : Buyer) : rval (splitL C j x lv) i = rval (C.take j) i + lv i := by
  rw [splitL_eq C hj]; simp

lemma rval_splitR (C : RChart Buyer) {j : ℕ} (hj : j < C.length) (x : ℝ) (lv : Buyer → ℝ)
    (i : Buyer) : rval (splitR C j x lv) i = C[j].rv i - lv i + rval (C.drop (j + 1)) i := by
  rw [splitR_eq C hj]; simp

/-- Lexicographic order of positions. -/
def PosLE (p q : ℕ × ℝ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- The left part grows with the position (for any recorded values). -/
lemma splitL_mono (C : RChart Buyer) {p q : ℕ × ℝ} (hp : PosOK C p) (hq : PosOK C q)
    (hpq : PosLE p q) (lv lw : Buyer → ℝ) :
    toSet (splitL C p.1 p.2 lv) ⊆ toSet (splitL C q.1 q.2 lw) := by
  obtain ⟨hj, hax, hxb⟩ := hp
  obtain ⟨hj', _, _⟩ := hq
  rw [splitL_eq C hj, splitL_eq C hj']
  rcases hpq with hlt | ⟨heq, hle⟩
  · intro y hy
    simp only [toSet_append, toSet_cons, toSet_nil, union_empty, mem_union] at hy ⊢
    left
    have hsub : (C.take p.1 ++ [C[p.1]]).Sublist (C.take q.1) := by
      rw [← List.take_succ_eq_append_getElem hj]
      exact List.take_sublist_take_left (by omega)
    rcases hy with hy | hy
    · exact toSet_mono_sublist (List.take_sublist_take_left (by omega : p.1 ≤ q.1)) hy
    · have hy' := C[p.1].seg.left_subset hax hxb hy
      refine toSet_mono_sublist hsub ?_
      simp only [toSet_append, toSet_cons, toSet_nil, union_empty, mem_union]
      exact Or.inr hy'
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at heq hle hj hj' ⊢
    subst heq
    intro y hy
    simp only [toSet_append, toSet_cons, toSet_nil, union_empty, mem_union] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl hy
    · right
      rw [Seg.left_toSet] at hy ⊢
      exact ⟨hy.1, lt_of_lt_of_le hy.2 hle⟩

end RChart

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### B. Robertson–Webb primitives on recorded charts -/

section Prims

variable {n : ℕ} {Buyer : Type}

/-- `Spec` composition with an arbitrary budget bound. -/
lemma spec_bind_le {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → Prop} {postB : β → Prop} {q₁ q₂ q : ℕ}
    {t₁ : RWTree n α} {t₂ : α → RWTree n β}
    (h₁ : Spec V postA q₁ t₁) (h₂ : ∀ x, postA x → Spec V postB q₂ (t₂ x)) (hq : q₁ + q₂ ≤ q) :
    Spec V postB q (t₁.bind t₂) :=
  (Spec.bind h₁ h₂).mono_budget hq

lemma spec_pure_of {V : Fin n → CakeValuation} {α : Type} {post : α → Prop} {q : ℕ} {x : α}
    (h : post x) : Spec V post q (RWTree.pure x) := .pure h

/-- Ask every listed row one real-valued query and collect the replies as a function. -/
noncomputable def readAll [DecidableEq Buyer] (f : Buyer → RWTree n ℝ) :
    List Buyer → RWTree n (Buyer → ℝ)
  | [] => .pure (fun _ => 0)
  | i :: l => (f i).bind fun r => (readAll f l).bind fun g => .pure (Function.update g i r)

lemma spec_readAll [DecidableEq Buyer] {V : Fin n → CakeValuation} (f : Buyer → RWTree n ℝ)
    (post : Buyer → ℝ → Prop) (hf : ∀ i, Spec V (post i) 1 (f i)) :
    ∀ l : List Buyer, l.Nodup → Spec V (fun g => ∀ i ∈ l, post i (g i)) l.length (readAll f l)
  | [], _ => .pure (by simp)
  | i :: l, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have hrest := spec_readAll f post hf l hnd'.2
      refine spec_bind_le (q₂ := l.length) (hf i)
        (fun r hr => spec_bind_le (q₂ := 0) hrest (fun g hg => .pure ?_) (by simp))
        (by simp [add_comm])
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa using hr
      · have hne : j ≠ i := fun h => hnd'.1 (h ▸ hj)
        simpa [Function.update_of_ne hne] using hg j hj

/-- List of all rows. -/
noncomputable def allRows [Fintype Buyer] : List Buyer := Finset.univ.toList

lemma allRows_nodup [Fintype Buyer] : (allRows : List Buyer).Nodup := Finset.nodup_toList _

lemma mem_allRows [Fintype Buyer] (i : Buyer) : i ∈ (allRows : List Buyer) := by
  simp [allRows]

lemma allRows_length [Fintype Buyer] : (allRows : List Buyer).length = Fintype.card Buyer := by
  simp [allRows]

/-- Read `V_h([a, x])` for every row `h`. -/
noncomputable def readIcc [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n) (a x : ℝ) :
    RWTree n (Buyer → ℝ) :=
  readAll (fun h => askEval (rd h) a x) allRows

lemma spec_readIcc [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation}
    (rd : Buyer → Fin n) {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1) :
    Spec V (fun g => ∀ h, g h = (V (rd h)).val (Icc a x)) (Fintype.card Buyer)
      (readIcc rd a x) := by
  have := spec_readAll (V := V) (fun h => askEval (rd h) a x)
    (fun h r => r = (V (rd h)).val (Icc a x)) (fun h => Spec.askEval (rd h) ha hax hx)
    allRows allRows_nodup
  rw [allRows_length] at this
  exact this.mono_post fun g hg h => hg h (mem_allRows h)

/-- Record the left part `[a_j, x]` of segment `j` of a chart in every row. -/
noncomputable def readLeft [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    (C : RChart Buyer) (j : ℕ) (x : ℝ) : RWTree n (Buyer → ℝ) :=
  match C[j]? with
  | some s => readIcc rd s.seg.a x
  | none => .pure (fun _ => 0)

lemma spec_readLeft [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation}
    (rd : Buyer → Fin n) {C : RChart Buyer} (hC : RChart.OK V rd C) {j : ℕ}
    (hj : j < C.length) {x : ℝ} (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b) :
    Spec V (fun g => ∀ h, g h = (V (rd h)).val (Icc C[j].seg.a x)) (Fintype.card Buyer)
      (readLeft rd C j x) := by
  have hv := hC.valid C[j] (List.getElem_mem hj)
  simp only [readLeft, List.getElem?_eq_getElem hj]
  exact spec_readIcc rd hv.1 hax (hxb.trans hv.2.2)

/-- Mark the point where row `i`'s value of the chart, read from its start, reaches `t`.
Returns a position `(j, x)`; uses at most one cut query. -/
noncomputable def markPos (rd : Buyer → Fin n) (i : Buyer) (t : ℝ) :
    RChart Buyer → ℕ → ℝ → RWTree n (ℕ × ℝ)
  | [], j, _ => .pure (j, 0)
  | s :: C, j, cum =>
      if t ≤ cum + s.rv i then
        (if t = cum + s.rv i then .pure (j, s.seg.b)
         else (askCut (rd i) s.seg.a (t - cum)).bind fun x => .pure (j, x))
      else markPos rd i t C (j + 1) (cum + s.rv i)

/-- The value of the left part at position `(j, x)` (true values). -/
noncomputable def posVal (V : Fin n → CakeValuation) (rd : Buyer → Fin n) (C : RChart Buyer)
    (i : Buyer) (p : ℕ × ℝ) : ℝ :=
  (V (rd i)).val (RChart.toSet (RChart.splitL C p.1 p.2 (fun _ => 0)))

lemma posVal_eq {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {C : RChart Buyer}
    (hC : RChart.OK V rd C) (i : Buyer) {j : ℕ} (hj : j < C.length) {x : ℝ}
    (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b) :
    posVal V rd C i (j, x) = RChart.rval (C.take j) i + (V (rd i)).val (Icc C[j].seg.a x) := by
  have hok := (RChart.ok_split (lv := fun h => (V (rd h)).val (Icc C[j].seg.a x)) C hC hj hax hxb
    (fun _ => rfl)).1
  have h1 := hok.val_eq i
  rw [RChart.rval_splitL C hj] at h1
  unfold posVal
  rw [← h1]
  simp only [RChart.splitL_eq C hj, RChart.toSet_append, RChart.toSet_cons, RChart.toSet_nil]

lemma spec_markPos_aux {V : Fin n → CakeValuation} (rd : Buyer → Fin n) (i : Buyer) (t : ℝ) :
    ∀ (D : RChart Buyer) (C₀ : RChart Buyer), RChart.OK V rd (C₀ ++ D) → D ≠ [] →
      ∀ (cum : ℝ), cum = RChart.rval C₀ i → cum ≤ t → t ≤ cum + RChart.rval D i →
      Spec V (fun p : ℕ × ℝ => RChart.PosOK (C₀ ++ D) p ∧
          posVal V rd (C₀ ++ D) i p = t) 1 (markPos rd i t D C₀.length cum)
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | s :: D, C₀, hok, _, cum, hcum, hle, hge => by
      have hj : C₀.length < (C₀ ++ s :: D).length := by simp
      have hget : (C₀ ++ s :: D)[C₀.length] = s := by simp
      have hs : s.seg.Valid := hok.valid s (by simp)
      have hsv : s.rv i = (V (rd i)).val (Icc s.seg.a s.seg.b) := by
        rw [hok.recd s (by simp) i, Seg.val_toSet]
      have htake : (C₀ ++ s :: D).take C₀.length = C₀ := by simp
      simp only [markPos]
      split_ifs with h1 h2
      · refine .pure ⟨⟨hj, ?_, ?_⟩, ?_⟩
        · simp only [hget]; exact hs.2.1
        · simp only [hget]; exact le_rfl
        · rw [posVal_eq hok i hj (by simp only [hget]; exact hs.2.1) (by simp only [hget]; rfl)]
          simp only [htake, hget]
          rw [← hsv, ← hcum, h2]
      · have hlt : t < cum + s.rv i := lt_of_le_of_ne h1 h2
        have hcut : t - cum ≤ (V (rd i)).val (Icc s.seg.a 1) := by
          have := (V (rd i)).val_mono (Icc_subset_Icc_right hs.2.2 : Icc s.seg.a s.seg.b ⊆ _)
          linarith
        refine spec_bind_le (q₂ := 0) (Spec.askCut (V := V) (rd i) hs.1 (hs.2.1.trans hs.2.2)
          (by linarith) hcut) (fun x hx => .pure ?_) (by simp)
        obtain ⟨hax, _, hval⟩ := hx
        have hxb : x ≤ s.seg.b := by
          by_contra hcon
          have := (V (rd i)).val_mono (Icc_subset_Icc_right (le_of_lt (not_le.mp hcon)) :
            Icc s.seg.a s.seg.b ⊆ Icc s.seg.a x)
          linarith
        refine ⟨⟨hj, by simp only [hget]; exact hax, by simp only [hget]; exact hxb⟩, ?_⟩
        rw [posVal_eq hok i hj (by simp only [hget]; exact hax) (by simp only [hget]; exact hxb)]
        simp only [htake, hget]
        rw [hval, ← hcum]; ring
      · have hgt : cum + s.rv i < t := lt_of_not_ge h1
        have hD : D ≠ [] := by
          rintro rfl
          simp only [RChart.rval_cons, RChart.rval_nil, add_zero] at hge
          linarith
        have h := spec_markPos_aux rd i t D (C₀ ++ [s]) (by simpa using hok) hD (cum + s.rv i)
          (by rw [RChart.rval_append, hcum]; simp) hgt.le
          (by simp only [RChart.rval_cons] at hge; linarith)
        simpa using h

/-- Specification of `markPos` on a whole chart. -/
lemma spec_markPos {V : Fin n → CakeValuation} (rd : Buyer → Fin n) (i : Buyer) {t : ℝ}
    {C : RChart Buyer} (hC : RChart.OK V rd C) (hne : C ≠ []) (ht0 : 0 ≤ t)
    (ht : t ≤ RChart.rval C i) :
    Spec V (fun p : ℕ × ℝ => RChart.PosOK C p ∧ posVal V rd C i p = t) 1
      (markPos rd i t C 0 0) := by
  simpa using spec_markPos_aux rd i t C [] (by simpa using hC) hne 0 (by simp) ht0
    (by simpa using ht)

end Prims

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open scoped BigOperators
open AppendixI

/-! ### C. Equal-income markets on a list of cells plus private goods -/

section Markets
variable {Buyer : Type} [Fintype Buyer] [DecidableEq Buyer]

/-- The grid market: real cells `Fin cs.length` (cell `j` worth `cs[j] i` to buyer `i`) and one
private good per buyer, worth `δ` to its owner only. -/
noncomputable def mktVal (cs : List (Buyer → ℝ)) (δ : ℝ) :
    Buyer → (Fin cs.length ⊕ Buyer) → ℝ
  | i, Sum.inl j => cs[j] i
  | i, Sum.inr h => if h = i then δ else 0

open Classical in
/-- Equilibrium utilities of the grid market (unique by Lemma I.2). -/
noncomputable def eqU (cs : List (Buyer → ℝ)) (δ : ℝ) : Buyer → ℝ :=
  if h : ∃ (x : Buyer → (Fin cs.length ⊕ Buyer) → ℝ) (u : Buyer → ℝ) (p : (Fin cs.length ⊕ Buyer) → ℝ),
      IsEqualIncomeEquilibrium (mktVal cs δ) x u p then h.choose_spec.choose else fun _ => δ

/-- Equilibrium price of real cell `j` (the largest bang-per-buck ratio). -/
noncomputable def eqPrice (cs : List (Buyer → ℝ)) (δ : ℝ) (j : Fin cs.length) : ℝ :=
  ⨆ i : Buyer, cs[j] i / eqU cs δ i

omit [Fintype Buyer] in
theorem mkt_val_nonneg (cs : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i)
    (hδ : 0 < δ) : ∀ i g, 0 ≤ mktVal cs δ i g := by
  intro i g
  rcases g with j | h
  · exact hcs _ (List.getElem_mem _) i
  · simp only [mktVal]
    split_ifs <;> linarith

omit [Fintype Buyer] in
theorem mkt_hasPriv (cs : List (Buyer → ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    HasPrivateGoods (mktVal cs δ) :=
  HasPrivateGoods.of_fn (fun i => Sum.inr i) (fun i => by simp [mktVal, hδ])
    (fun i j hji => by simp [mktVal, Ne.symm hji])

theorem mkt_exists (cs : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i)
    (hδ : 0 < δ) :
    ∃ (x : Buyer → (Fin cs.length ⊕ Buyer) → ℝ) (u : Buyer → ℝ)
      (p : (Fin cs.length ⊕ Buyer) → ℝ), IsEqualIncomeEquilibrium (mktVal cs δ) x u p :=
  exists_equalIncomeEquilibrium _ (mkt_val_nonneg cs δ hcs hδ) (mkt_hasPriv cs δ hδ)

theorem mkt_sum_val (cs : List (Buyer → ℝ)) (δ : ℝ) (i : Buyer) :
    ∑ g, mktVal cs δ i g = (cs.map (fun c => c i)).sum + δ := by
  rw [Fintype.sum_sum_type]
  simp only [mktVal, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  exact Fin.sum_univ_fun_getElem cs (fun c => c i)

theorem mkt_nil_equilibrium (δ : ℝ) (hδ : 0 < δ) :
    IsEqualIncomeEquilibrium (mktVal ([] : List (Buyer → ℝ)) δ)
      (fun i g => if g = Sum.inr i then 1 else 0) (fun _ => δ) (fun _ => 1) where
  alloc_nonneg := fun _ _ => by split_ifs <;> norm_num
  alloc_sum_le_one := fun g => by
    rcases g with j | h
    · exact j.elim0
    · simp
  util_eq := fun i => by
    rw [Fintype.sum_sum_type]
    simp [mktVal]
  util_pos := fun _ => hδ
  price_nonneg := fun _ => zero_le_one
  ratio_le_price := fun i g => by
    rcases g with j | h
    · exact j.elim0
    · simp only [mktVal]
      split_ifs
      · rw [div_self hδ.ne']
      · simp
  exists_attainer := fun g _ => by
    rcases g with j | h
    · exact j.elim0
    · exact ⟨h, by simp [mktVal, hδ.ne']⟩
  buyer_spends_one := fun i => by simp
  exhausted_of_price_pos := fun g _ => by
    rcases g with j | h
    · exact j.elim0
    · simp
  attains_of_alloc_pos := fun i g _ hx => by
    rcases g with j | h
    · exact j.elim0
    · simp only [Sum.inr.injEq] at hx
      split_ifs at hx with hhi
      · subst hhi
        simp [mktVal, hδ.ne']
      · norm_num at hx

/-- Goods of the market `cs ++ [c]` are the old goods plus one new cell (`none`). -/
def mkt_snocEquiv (cs : List (Buyer → ℝ)) (c : Buyer → ℝ) :
    Option (Fin cs.length ⊕ Buyer) ≃ (Fin (cs ++ [c]).length ⊕ Buyer) where
  toFun
    | none => Sum.inl ⟨cs.length, by simp⟩
    | some (Sum.inl j) => Sum.inl ⟨j, by simp⟩
    | some (Sum.inr h) => Sum.inr h
  invFun
    | Sum.inl j => if hj : j.1 < cs.length then some (Sum.inl ⟨j, hj⟩) else none
    | Sum.inr h => some (Sum.inr h)
  left_inv := by
    intro g
    rcases g with _ | j | h
    · simp
    · simp
    · simp
  right_inv := by
    intro g
    rcases g with j | h
    · by_cases hj : j.1 < cs.length
      · simp [hj]
      · have hj' : j.1 = cs.length := by
          have := j.2
          simp at this
          omega
        simp [hj]
        ext
        exact hj'.symm
    · simp

omit [DecidableEq Buyer] in
/-- Equilibria transport along a relabelling of the goods. -/
theorem mkt_equilibrium_equiv {G G' : Type} [Fintype G] [Fintype G']
    {v x : Buyer → G → ℝ} {u : Buyer → ℝ} {p : G → ℝ}
    (heq : IsEqualIncomeEquilibrium v x u p) (e : G' ≃ G) :
    IsEqualIncomeEquilibrium (fun i g' => v i (e g')) (fun i g' => x i (e g')) u
      (fun g' => p (e g')) where
  alloc_nonneg := fun i g' => heq.alloc_nonneg i (e g')
  alloc_sum_le_one := fun g' => heq.alloc_sum_le_one (e g')
  util_eq := fun i => by
    rw [heq.util_eq i]
    exact (e.sum_comp (fun g => v i g * x i g)).symm
  util_pos := heq.util_pos
  price_nonneg := fun g' => heq.price_nonneg (e g')
  ratio_le_price := fun i g' => heq.ratio_le_price i (e g')
  exists_attainer := fun g' h => heq.exists_attainer (e g') h
  buyer_spends_one := fun i => by
    rw [← heq.buyer_spends_one i]
    exact e.sum_comp (fun g => p g * x i g)
  exhausted_of_price_pos := fun g' h => heq.exhausted_of_price_pos (e g') h
  attains_of_alloc_pos := fun i g' h1 h2 => heq.attains_of_alloc_pos i (e g') h1 h2

theorem eqU_spec (cs : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hδ : 0 < δ) :
    ∃ x p, IsEqualIncomeEquilibrium (mktVal cs δ) x (eqU cs δ) p := by
  have h := mkt_exists cs δ hcs hδ
  unfold eqU
  rw [dite_eq_left h]
  exact ⟨h.choose, h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec⟩

theorem eqU_nil (δ : ℝ) (hδ : 0 < δ) : eqU ([] : List (Buyer → ℝ)) δ = fun _ => δ := by
  obtain ⟨x, p, heq⟩ := eqU_spec ([] : List (Buyer → ℝ)) δ (by simp) hδ
  exact (heq.unique_util_and_price (mkt_nil_equilibrium δ hδ)).1

theorem eqU_pos (cs : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hδ : 0 < δ)
    (i : Buyer) : 0 < eqU cs δ i := by
  obtain ⟨x, p, heq⟩ := eqU_spec cs δ hcs hδ
  exact heq.util_pos i

theorem eqU_le_sum (cs : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hδ : 0 < δ)
    (i : Buyer) : eqU cs δ i ≤ (cs.map (fun c => c i)).sum + δ := by
  obtain ⟨x, p, heq⟩ := eqU_spec cs δ hcs hδ
  rw [← mkt_sum_val cs δ i]
  exact heq.util_le_sum_val (fun g => mkt_val_nonneg cs δ hcs hδ i g)

theorem eqU_mono_append (cs ds : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i)
    (hds : ∀ c ∈ ds, ∀ i, 0 ≤ c i) (hδ : 0 < δ) (i : Buyer) :
    eqU cs δ i ≤ eqU (cs ++ ds) δ i := by
  obtain ⟨x, p, heq⟩ := eqU_spec cs δ hcs hδ
  obtain ⟨x', p', heq'⟩ := eqU_spec (cs ++ ds) δ (by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    exacts [hcs c h, hds c h]) hδ
  let emb : Fin cs.length ⊕ Buyer → Fin (cs ++ ds).length ⊕ Buyer :=
    Sum.map (Fin.castLE (by simp)) id
  refine util_le_of_injective_embedding emb ?_ ?_ heq heq' i
  · exact Sum.map_injective.mpr ⟨Fin.castLE_injective _, Function.injective_id⟩
  · intro i g
    rcases g with j | h
    · simp [emb, mktVal, List.getElem_append_left]
    · simp [emb, mktVal]

theorem sum_log_eqU_snoc (cs : List (Buyer → ℝ)) (c : Buyer → ℝ) (δ : ℝ)
    (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hc : ∀ i, 0 ≤ c i) (hδ : 0 < δ) (i₀ : Buyer) :
    (∑ i, Real.log (eqU cs δ i)) + Real.log (1 + c i₀ / eqU cs δ i₀) ≤
      ∑ i, Real.log (eqU (cs ++ [c]) δ i) := by
  obtain ⟨x, p, heq⟩ := eqU_spec cs δ hcs hδ
  have hcs' : ∀ c' ∈ cs ++ [c], ∀ i, 0 ≤ c' i := by
    intro c' hc'
    rcases List.mem_append.mp hc' with h | h
    · exact hcs c' h
    · rw [List.mem_singleton.mp h]
      exact hc
  obtain ⟨x', p', heq'⟩ := eqU_spec (cs ++ [c]) δ hcs' hδ
  have heq'' := mkt_equilibrium_equiv heq' (mkt_snocEquiv cs c)
  have hval : ∀ i g, mktVal (cs ++ [c]) δ i (mkt_snocEquiv cs c (some g)) = mktVal cs δ i g := by
    intro i g
    rcases g with j | h
    · simp [mkt_snocEquiv, mktVal, List.getElem_append_left]
    · simp [mkt_snocEquiv, mktVal]
  have hnone : mktVal (cs ++ [c]) δ i₀ (mkt_snocEquiv cs c none) = c i₀ := by
    simp [mkt_snocEquiv, mktVal]
  have := sum_log_util_add_good_ge (v' := fun i g' => mktVal (cs ++ [c]) δ i (mkt_snocEquiv cs c g'))
    hval heq heq'' i₀ (by rw [hnone]; exact hc i₀)
  simpa only [hnone] using this

open Classical in
/-- A whole-cell owner function (Lemma I.3 with price bound `Δ`), restricted to real cells. -/
noncomputable def gridOwner (cs : List (Buyer → ℝ)) (δ Δ : ℝ) (default : Buyer) :
    Fin cs.length → Buyer :=
  if h : ∃ (x : Buyer → (Fin cs.length ⊕ Buyer) → ℝ) (p : (Fin cs.length ⊕ Buyer) → ℝ)
      (owner : (Fin cs.length ⊕ Buyer) → Buyer),
      IsEqualIncomeEquilibrium (mktVal cs δ) x (eqU cs δ) p ∧
      IsWholeGoodAssignment (mktVal cs δ) x (eqU cs δ) p Δ owner
  then fun j => h.choose_spec.choose_spec.choose (Sum.inl j) else fun _ => default

omit [DecidableEq Buyer] in
theorem mkt_ratio_bdd (cs : List (Buyer → ℝ)) (u : Buyer → ℝ) (j : Fin cs.length) :
    BddAbove (Set.range fun i => cs[j] i / u i) :=
  (Set.finite_range _).bddAbove

/-- The equilibrium price of a real cell is the largest bang-per-buck ratio `eqPrice`. -/
theorem mkt_eqPrice_eq [Nonempty Buyer] (cs : List (Buyer → ℝ)) (δ : ℝ)
    (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) {x : Buyer → (Fin cs.length ⊕ Buyer) → ℝ}
    {p : (Fin cs.length ⊕ Buyer) → ℝ}
    (heq : IsEqualIncomeEquilibrium (mktVal cs δ) x (eqU cs δ) p) (j : Fin cs.length) :
    eqPrice cs δ j = p (Sum.inl j) := by
  apply le_antisymm
  · exact ciSup_le fun i => heq.ratio_le_price i (Sum.inl j)
  · rcases eq_or_lt_of_le (heq.price_nonneg (Sum.inl j)) with h0 | hpos
    · rw [← h0]
      obtain ⟨i⟩ := ‹Nonempty Buyer›
      exact le_ciSup_of_le (mkt_ratio_bdd cs (eqU cs δ) j) i
        (div_nonneg (hcs _ (List.getElem_mem _) i) (heq.util_pos i).le)
    · obtain ⟨i, hi⟩ := heq.exists_attainer _ hpos
      rw [← hi]
      exact le_ciSup (mkt_ratio_bdd cs (eqU cs δ) j) i

theorem mkt_gridOwner_spec (cs : List (Buyer → ℝ)) (δ Δ : ℝ) (default : Buyer)
    (h : ∃ (x : Buyer → (Fin cs.length ⊕ Buyer) → ℝ) (p : (Fin cs.length ⊕ Buyer) → ℝ)
      (owner : (Fin cs.length ⊕ Buyer) → Buyer),
      IsEqualIncomeEquilibrium (mktVal cs δ) x (eqU cs δ) p ∧
      IsWholeGoodAssignment (mktVal cs δ) x (eqU cs δ) p Δ owner) :
    ∃ (x : Buyer → (Fin cs.length ⊕ Buyer) → ℝ) (p : (Fin cs.length ⊕ Buyer) → ℝ)
      (owner : (Fin cs.length ⊕ Buyer) → Buyer),
      IsEqualIncomeEquilibrium (mktVal cs δ) x (eqU cs δ) p ∧
      IsWholeGoodAssignment (mktVal cs δ) x (eqU cs δ) p Δ owner ∧
      ∀ j, gridOwner cs δ Δ default j = owner (Sum.inl j) := by
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1, h.choose_spec.choose_spec.choose_spec.2,
    fun j => ?_⟩
  unfold gridOwner
  rw [dite_eq_left h]

/-- Final grid facts (Section B.2, "Constructing the grid", last paragraph). -/
theorem grid_market_facts (cs : List (Buyer → ℝ)) (P δ : ℝ) (k : ℕ) (default : Buyer)
    (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hsum : ∀ i, (cs.map (fun c => c i)).sum = 1)
    (hP : 0 < P) (_hP1 : P ≤ 1) (hk : Fintype.card Buyer ≤ k) (hδ : δ = P / (4 * k))
    (hcost : ∀ j : Fin cs.length, ∀ i, cs[j] i ≤ P / 2 * eqU (cs.take j) δ i) :
    (∀ i, 1 / (k : ℝ) ≤ eqU cs δ i ∧ eqU cs δ i ≤ 1 + δ) ∧
    (∀ j, 0 ≤ eqPrice cs δ j ∧ eqPrice cs δ j ≤ P / 2) ∧
    (∀ j i, cs[j] i ≤ eqU cs δ i * eqPrice cs δ j) ∧
    (∑ j, eqPrice cs δ j ≤ Fintype.card Buyer) ∧
    (∀ j, cs[j] (gridOwner cs δ (P / 2) default j) =
        eqU cs δ (gridOwner cs δ (P / 2) default j) * eqPrice cs δ j) ∧
    (∀ i, 1 - 3 * P / 4 ≤ ∑ j with gridOwner cs δ (P / 2) default j = i, eqPrice cs δ j ∧
          ∑ j with gridOwner cs δ (P / 2) default j = i, eqPrice cs δ j ≤ 1 + P / 2) := by
  have : Nonempty Buyer := ⟨default⟩
  have hcard : 1 ≤ Fintype.card Buyer := Fintype.card_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hcard.trans hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * k = P / 4 := by rw [hδ]; field_simp
  have hcardk : (Fintype.card Buyer : ℝ) ≤ k := by exact_mod_cast hk
  have hv := mkt_val_nonneg cs δ hcs hδpos
  obtain ⟨x, p, heq⟩ := eqU_spec cs δ hcs hδpos
  have hupos : ∀ i, 0 < eqU cs δ i := heq.util_pos
  -- (1) bounds on the utilities
  have hlow : ∀ i, 1 / (k : ℝ) ≤ eqU cs δ i := by
    intro i
    have h1 := heq.sum_val_le_card_mul_util i
    rw [mkt_sum_val, hsum i] at h1
    have hu := hupos i
    rw [div_le_iff₀ hkpos]
    nlinarith
  have hup : ∀ i, eqU cs δ i ≤ 1 + δ := by
    intro i
    have := eqU_le_sum cs δ hcs hδpos i
    rwa [hsum i] at this
  -- utilities only grow along prefixes
  have hmono : ∀ (n : ℕ) i, eqU (cs.take n) δ i ≤ eqU cs δ i := by
    intro n i
    have := eqU_mono_append (cs.take n) (cs.drop n) δ
      (fun c hc => hcs c (List.mem_of_mem_take hc))
      (fun c hc => hcs c (List.mem_of_mem_drop hc)) hδpos i
    rwa [List.take_append_drop] at this
  have hratio : ∀ (j : Fin cs.length) i, cs[j] i / eqU cs δ i ≤ P / 2 := by
    intro j i
    rw [div_le_iff₀ (hupos i)]
    calc cs[j] i ≤ P / 2 * eqU (cs.take j) δ i := hcost j i
      _ ≤ P / 2 * eqU cs δ i := by
        apply mul_le_mul_of_nonneg_left (hmono j i)
        linarith
  have hprice : ∀ j, eqPrice cs δ j = p (Sum.inl j) := mkt_eqPrice_eq cs δ hcs heq
  -- private goods
  have hpriv : ∀ h, 0 < p (Sum.inr h) ∧ p (Sum.inr h) = δ / eqU cs δ h := by
    intro h
    have hpos : 0 < mktVal cs δ h (Sum.inr h) := by simp [mktVal, hδpos]
    have hzero : ∀ j, j ≠ h → mktVal cs δ j (Sum.inr h) = 0 := by
      intro j hj
      simp [mktVal, Ne.symm hj]
    obtain ⟨h1, h2, -, -⟩ := heq.unique_pos_val_props hpos hzero
    refine ⟨h1, ?_⟩
    rw [h2]
    simp [mktVal]
  have hpriv_le : ∀ h, p (Sum.inr h) ≤ P / 4 := by
    intro h
    rw [(hpriv h).2, div_le_iff₀ (hupos h)]
    have := hlow h
    rw [div_le_iff₀ hkpos] at this
    nlinarith
  have hreal_le : ∀ j, p (Sum.inl j) ≤ P / 2 := by
    intro j
    rw [← hprice j]
    exact ciSup_le fun i => hratio j i
  have hΔ : ∀ g, p g ≤ P / 2 := by
    intro g
    rcases g with j | h
    · exact hreal_le j
    · linarith [hpriv_le h]
  obtain ⟨owner, hown⟩ := exists_whole_good_assignment heq hv hΔ
  obtain ⟨x', p', owner', heq', hown', hgo⟩ :=
    mkt_gridOwner_spec cs δ (P / 2) default ⟨x, p, owner, heq, hown⟩
  have hpp : p' = p := (heq'.unique_util_and_price heq).2
  subst hpp
  clear hown owner
  refine ⟨fun i => ⟨hlow i, hup i⟩, fun j => ⟨?_, ?_⟩, fun j i => ?_, ?_, fun j => ?_,
    fun i => ?_⟩
  · rw [hprice j]
    exact heq.price_nonneg _
  · rw [hprice j]
    exact hreal_le j
  · rw [hprice j]
    exact heq.val_le_util_mul_price i (Sum.inl j)
  · calc ∑ j, eqPrice cs δ j = ∑ j, p' (Sum.inl j) := Finset.sum_congr rfl fun j _ => hprice j
      _ ≤ ∑ j, p' (Sum.inl j) + ∑ h, p' (Sum.inr h) := by
        have : 0 ≤ ∑ h, p' (Sum.inr h) := Finset.sum_nonneg fun h _ => heq.price_nonneg _
        linarith
      _ = ∑ g, p' g := (Fintype.sum_sum_type _).symm
      _ = Fintype.card Buyer := heq.sum_price_eq_card_buyer
  · rw [hgo j, hprice j]
    exact hown'.val_owner_eq (Sum.inl j)
  · have hown_priv : ∀ h, owner' (Sum.inr h) = h := by
      intro h
      have hpos : 0 < mktVal cs δ h (Sum.inr h) := by simp [mktVal, hδpos]
      have hzero : ∀ j, j ≠ h → mktVal cs δ j (Sum.inr h) = 0 := by
        intro j hj
        simp [mktVal, Ne.symm hj]
      exact (hown'.owner_eq_of_unique_pos_val heq' hpos hzero).2
    have hsplit : ∑ g with owner' g = i, p' g =
        (∑ j with gridOwner cs δ (P / 2) default j = i, eqPrice cs δ j) + p' (Sum.inr i) := by
      rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by rw [hgo j, hprice j]
      · simp [hown_priv]
    have hl := hown'.spending_lower i
    have hu := hown'.spending_upper i
    rw [hsplit] at hl hu
    have h1 := (hpriv i).1
    have h2 := hpriv_le i
    constructor <;> linarith

end Markets


end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open scoped BigOperators
open AppendixI

/-! ### V. Vertex of the moment polytope -/

theorem vtx_exists_dependence {ι Row : Type} [Fintype ι] [DecidableEq ι] [Fintype Row]
    (vec : ι → Row → ℝ) (S : Finset ι) (hS : Fintype.card Row < S.card) :
    ∃ y : ι → ℝ, (∀ c, c ∉ S → y c = 0) ∧ (∃ c, y c ≠ 0) ∧
      ∀ h, ∑ c, y c * vec c h = 0 := by
  have hdep : ¬ LinearIndependent ℝ (fun c : S => vec c.1) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨fun c => if hc : c ∈ S then g ⟨c, hc⟩ else 0, ?_, ?_, ?_⟩
  · intro c hc
    simp [hc]
  · refine ⟨i0.1, ?_⟩
    simpa [i0.2] using hi0
  · intro h
    have hgh := congrFun hg h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgh
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => by simp [hc]),
      ← Finset.sum_attach, ← hgh]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [c.2]

theorem vtx_step {ι Row : Type} [Fintype ι] [DecidableEq ι] [Fintype Row]
    (vec : ι → Row → ℝ) (w y : ι → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 1)
    (hy0 : ∀ c, ¬ (0 < w c ∧ w c < 1) → y c = 0) (hyne : ∃ c, y c ≠ 0)
    (hymom : ∀ h, ∑ c, y c * vec c h = 0) :
    ∃ w' : ι → ℝ, (∀ c, 0 ≤ w' c ∧ w' c ≤ 1) ∧
      (∀ h, ∑ c, w' c * vec c h = ∑ c, w c * vec c h) ∧
      (∀ c, ¬ (0 < w c ∧ w c < 1) → w' c = w c) ∧
      (Finset.univ.filter (fun c => 0 < w' c ∧ w' c < 1)).card <
        (Finset.univ.filter (fun c => 0 < w c ∧ w c < 1)).card := by
  classical
  set T := Finset.univ.filter (fun c => y c ≠ 0) with hT
  obtain ⟨i0, hi0⟩ := hyne
  have hTne : T.Nonempty := ⟨i0, by simp [hT, hi0]⟩
  let f : ι → ℝ := fun c => if 0 < y c then (1 - w c) / y c else w c / (-y c)
  set t := T.inf' hTne f with ht
  obtain ⟨c0, hc0T, hc0⟩ := Finset.exists_mem_eq_inf' hTne f
  have htle : ∀ c, y c ≠ 0 → t ≤ f c := fun c hc =>
    Finset.inf'_le f (by simp [hT, hc])
  have hfrac : ∀ c, y c ≠ 0 → 0 < w c ∧ w c < 1 := fun c hc => by
    by_contra hn
    exact hc (hy0 c hn)
  have hfpos : ∀ c, y c ≠ 0 → 0 < f c := by
    intro c hc
    obtain ⟨h1, h2⟩ := hfrac c hc
    simp only [f]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have : y c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
      exact div_pos h1 (by linarith)
  have hc0y : y c0 ≠ 0 := by simpa [hT] using hc0T
  have htpos : 0 ≤ t := by rw [ht, hc0]; exact (hfpos c0 hc0y).le
  refine ⟨fun c => w c + t * y c, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : y c = 0
    · simp [hc, hw c]
    have hle := htle c hc
    obtain ⟨h1, h2⟩ := hfrac c hc
    simp only [f] at hle
    split_ifs at hle with hpos
    · rw [le_div_iff₀ hpos] at hle
      constructor <;> nlinarith
    · have hneg : y c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
      rw [le_div_iff₀ (by linarith)] at hle
      constructor <;> nlinarith
  · intro h
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, hymom h, mul_zero, add_zero]
  · intro c hc
    simp [hy0 c hc]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨c0, ?_, ?_⟩
      · simpa using hfrac c0 hc0y
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
        have hfc0 : f c0 = t := by rw [ht, hc0]
        simp only [f] at hfc0
        split_ifs at hfc0 with hpos
        · right
          rw [← hfc0, div_mul_cancel₀ _ hpos.ne']
          linarith
        · left
          have hneg : -y c0 ≠ 0 := neg_ne_zero.mpr hc0y
          have hmul : w c0 / -y c0 * y c0 = -w c0 := by
            field_simp
          rw [← hfc0, hmul]
          linarith
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      by_contra hn
      rw [hy0 c hn, mul_zero, add_zero] at hc
      exact hn hc

theorem vtx_reduce {ι Row : Type} [Fintype ι] [DecidableEq ι] [Fintype Row]
    (vec : ι → Row → ℝ) (n : ℕ) :
    ∀ w : ι → ℝ, (∀ c, 0 ≤ w c ∧ w c ≤ 1) →
      (Finset.univ.filter (fun c => 0 < w c ∧ w c < 1)).card = n →
      ∃ w' : ι → ℝ, (∀ c, 0 ≤ w' c ∧ w' c ≤ 1) ∧
        (∀ h, ∑ c, w' c * vec c h = ∑ c, w c * vec c h) ∧
        (∀ c, ¬ (0 < w c ∧ w c < 1) → w' c = w c) ∧
        (Finset.univ.filter (fun c => 0 < w' c ∧ w' c < 1)).card ≤ Fintype.card Row := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  by_cases hle : (Finset.univ.filter (fun c => 0 < w c ∧ w c < 1)).card ≤ Fintype.card Row
  · exact ⟨w, hw, fun _ => rfl, fun _ _ => rfl, hle⟩
  obtain ⟨y, hyS, hyne, hymom⟩ :=
    vtx_exists_dependence vec (Finset.univ.filter (fun c => 0 < w c ∧ w c < 1)) (not_le.mp hle)
  have hy0 : ∀ c, ¬ (0 < w c ∧ w c < 1) → y c = 0 := fun c hc =>
    hyS c (by simpa using hc)
  obtain ⟨w1, hw1, hmom1, hagree1, hcard1⟩ := vtx_step vec w y hw hy0 hyne hymom
  obtain ⟨w2, hw2, hmom2, hagree2, hcard2⟩ := ih _ (hn ▸ hcard1) w1 hw1 rfl
  refine ⟨w2, hw2, fun h => (hmom2 h).trans (hmom1 h), fun c hc => ?_, hcard2⟩
  have h1 : w1 c = w c := hagree1 c hc
  rw [hagree2 c (by rw [h1]; exact hc), h1]

theorem exists_vertex_weights {ι Row : Type} [Fintype ι] [DecidableEq ι] [Fintype Row]
    (vec : ι → Row → ℝ) (w : ι → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 1) :
    ∃ w' : ι → ℝ, (∀ c, 0 ≤ w' c ∧ w' c ≤ 1) ∧
      (∀ h, ∑ c, w' c * vec c h = ∑ c, w c * vec c h) ∧
      (∀ c, (w c = 0 ∨ w c = 1) → w' c = w c) ∧
      (Finset.univ.filter (fun c => 0 < w' c ∧ w' c < 1)).card ≤ Fintype.card Row := by
  obtain ⟨w', hw', hmom, hagree, hcard⟩ := vtx_reduce vec _ w hw rfl
  refine ⟨w', hw', hmom, fun c hc => hagree c ?_, hcard⟩
  rcases hc with hc | hc <;> rw [hc] <;> norm_num

/-! ### G. Why the next round starts supported -/

theorem supp_key {s J π ri di dj rj : ℝ} (hs : 0 < s) (hπ : 0 ≤ π)
    (hdi : (ri ≤ J ∧ s * ri ≤ di ∧ di ≤ s * ri + π) ∨ (J < ri ∧ di = s * J + 3 * π))
    (hdj : (rj ≤ J ∧ s * rj ≤ dj ∧ dj ≤ s * rj + π) ∨ (J < rj ∧ dj = s * J + 3 * π)) :
    ri * (dj - di) + di ^ 2 / (2 * s) - dj ^ 2 / (2 * s) ≤ 9 * π ^ 2 / (2 * s) := by
  have h2s : 0 < 2 * s := by linarith
  have heq : ri * (dj - di) + di ^ 2 / (2 * s) - dj ^ 2 / (2 * s) =
      (2 * s * ri * (dj - di) + di ^ 2 - dj ^ 2) / (2 * s) := by
    field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ h2s.le
  rcases hdi with ⟨hri, hdi1, hdi2⟩ | ⟨hri, hdi⟩
  · have hsq : 2 * s * ri * (dj - di) + di ^ 2 - dj ^ 2 =
        (di - s * ri) ^ 2 - (dj - s * ri) ^ 2 := by ring
    rw [hsq]
    have h1 : (di - s * ri) ^ 2 ≤ π ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    nlinarith [sq_nonneg (dj - s * ri), sq_nonneg π]
  · have hdj_le : dj ≤ di := by
      rcases hdj with ⟨hrj, _, hdj2⟩ | ⟨_, hdj⟩
      · rw [hdi]; nlinarith
      · rw [hdi, hdj]
    have hstep : 2 * s * ri * (dj - di) ≤ 2 * s * J * (dj - di) := by
      have : 0 ≤ 2 * s * (di - dj) := by nlinarith
      nlinarith
    have hsq : 2 * s * J * (dj - di) + di ^ 2 - dj ^ 2 =
        (di - s * J) ^ 2 - (dj - s * J) ^ 2 := by ring
    have hdi' : (di - s * J) ^ 2 = 9 * π ^ 2 := by rw [hdi]; ring
    nlinarith [sq_nonneg (dj - s * J)]

theorem supp_matchingScore_colShift {Buyer Title : Type} [Fintype Buyer] [Fintype Title]
    (A : Buyer → Title → ℝ) (φ : Title → ℝ) (N : Buyer ≃ Title) :
    BipOpenGraph.matchingScore (fun i l => A i l - φ l) N =
      BipOpenGraph.matchingScore A N - ∑ l, φ l := by
  unfold BipOpenGraph.matchingScore
  rw [Finset.sum_sub_distrib, Equiv.sum_comp N φ]

theorem supp_opt_colShift
    {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) (φ : Title → ℝ) {M' : Buyer ≃ Title} (hM' : M' ∈ G.perfectMatchings)
    (hopt : BipOpenGraph.matchingScore A M' = G.maxMatchingScore hne A) :
    BipOpenGraph.matchingScore (fun i l => A i l - φ l) M' =
      G.maxMatchingScore hne (fun i l => A i l - φ l) := by
  apply le_antisymm (G.matchingScore_le_maxMatchingScore hne _ hM')
  refine Finset.sup'_le hne _ fun N hN => ?_
  rw [supp_matchingScore_colShift, supp_matchingScore_colShift, hopt]
  have := G.matchingScore_le_maxMatchingScore hne A hN
  linarith

theorem next_round_support
    {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hne : G.perfectMatchings.Nonempty)
    (M : Buyer ≃ Title) (hM : G.IsPerfectMatching M)
    (Tstar : Buyer → Title → ℝ) (d r : Buyer → ℝ) (s J π η : ℝ)
    (hs : 0 < s) (hπ : 0 ≤ π) (hJ : 0 ≤ J) (hη : 0 ≤ η)
    (hr : ∀ i, 0 < r i)
    (hadv : ∀ i j, (i, M j) ∈ G.edges →
      Tstar i (M j) - Tstar i (M i) ≤ r i * (d j - d i) + η * r i)
    (hd : ∀ i, (r i ≤ J ∧ s * r i ≤ d i ∧ d i ≤ s * r i + π) ∨
               (J < r i ∧ d i = s * J + 3 * π))
    {M' : Buyer ≃ Title} (hM' : M' ∈ G.perfectMatchings)
    (hopt : BipOpenGraph.matchingScore Tstar M' = G.maxMatchingScore hne Tstar) (l : Title) :
    G.minSubsidy Tstar M' l ≤
      (Fintype.card Buyer : ℝ) * (9 * π ^ 2 / (2 * s)) + η * ∑ i, r i +
        (s * J + 3 * π) ^ 2 / (2 * s) := by
  set φ : Title → ℝ := fun l => d (M.symm l) ^ 2 / (2 * s) with hφ
  set T' : Buyer → Title → ℝ := fun i l => Tstar i l - φ l with hT'
  have h2s : 0 < 2 * s := by linarith
  -- bounds on `d`
  have hd0 : ∀ i, 0 ≤ d i ∧ d i ≤ s * J + 3 * π := by
    intro i
    rcases hd i with ⟨hri, h1, h2⟩ | ⟨_, h⟩
    · have := hr i
      constructor <;> nlinarith
    · rw [h]; constructor <;> nlinarith
  have hφ_le : ∀ l, 0 ≤ φ l ∧ φ l ≤ (s * J + 3 * π) ^ 2 / (2 * s) := by
    intro l
    obtain ⟨h1, h2⟩ := hd0 (M.symm l)
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ h2s.le⟩
    exact pow_le_pow_left₀ h1 h2 2
  -- (a) `M'` stays optimal on the corrected table
  have hopt' : BipOpenGraph.matchingScore T' M' = G.maxMatchingScore hne T' :=
    supp_opt_colShift hne Tstar φ hM' hopt
  -- (b) each row shortfall of `M` on the corrected table
  have hrow : ∀ i, G.rowShortfall T' M i ≤ 9 * π ^ 2 / (2 * s) + η * r i := by
    intro i
    unfold BipOpenGraph.rowShortfall
    split_ifs with hN
    · refine Finset.sup'_le hN _ fun l hl => ?_
      have hedge : (i, M (M.symm l)) ∈ G.edges := by
        simpa using (G.mem_neighbors.mp hl)
      have h1 := hadv i (M.symm l) hedge
      have h2 := supp_key (rj := r (M.symm l)) hs hπ (hd i) (hd (M.symm l))
      simp only [hT', hφ, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1 ⊢
      linarith
    · have := hr i
      positivity
  -- (c) the minimal subsidy on the corrected table
  have hM_mem : M ∈ G.perfectMatchings := G.mem_perfectMatchings.mpr hM
  have hsum : ∀ l, G.minSubsidy T' M' l ≤
      (Fintype.card Buyer : ℝ) * (9 * π ^ 2 / (2 * s)) + η * ∑ i, r i := by
    intro l
    refine (G.minSubsidy_le_sum_entrance_rowShortfall hne T' hM_mem hM' hopt' l).trans ?_
    refine (Finset.sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  -- (d) undo the column corrections
  have hsupp' := G.isSupportingSubsidy_minSubsidy hne T' hM' hopt'
  set q : Title → ℝ := fun l =>
    G.minSubsidy T' M' l - φ l + (s * J + 3 * π) ^ 2 / (2 * s) with hq
  have hq_supp : G.IsSupportingSubsidy Tstar M' q := by
    refine ⟨fun l => ?_, fun i l hil => ?_⟩
    · have := hsupp'.1 l
      have := (hφ_le l).2
      simp only [hq]
      linarith
    · have := hsupp'.2 i l hil
      simp only [hq, hT'] at this ⊢
      linarith
  have hle := G.minSubsidy_le_of_isSupportingSubsidy hq_supp l
  have := hsum l
  have := (hφ_le l).1
  simp only [hq] at hle
  linarith


end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open scoped BigOperators
open AppendixI

/-! ### F. Circular whole-cell withdrawal -/

/-- Start position of cell `c` of a stack laid out in order (sum of the prices of earlier cells). -/
noncomputable def circStart {m : ℕ} (pr : Fin m → ℝ) (c : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < c), pr j

/-- Cell `c` of a stack of total price `g` lies in the circular window `[x, x + w]`
(either its first copy or its copy shifted by one full turn `g`). -/
def circInWindow {m : ℕ} (pr : Fin m → ℝ) (g w x : ℝ) (c : Fin m) : Prop :=
  (x ≤ circStart pr c ∧ circStart pr c + pr c ≤ x + w) ∨
  (x ≤ circStart pr c + g ∧ circStart pr c + pr c + g ≤ x + w)

/-- The whole cells contained in the circular window of length `w` starting at offset `x`. -/
noncomputable def circWindow {m : ℕ} (pr : Fin m → ℝ) (w x : ℝ) : Finset (Fin m) := by
  classical exact Finset.univ.filter (circInWindow pr (∑ j, pr j) w x)

theorem circ_start_nonneg {m : ℕ} {pr : Fin m → ℝ} (hpr : ∀ c, 0 ≤ pr c) (c : Fin m) :
    0 ≤ circStart pr c :=
  Finset.sum_nonneg (fun j _ => hpr j)

theorem circ_start_add_le {m : ℕ} {pr : Fin m → ℝ} (hpr : ∀ c, 0 ≤ pr c) {c c' : Fin m}
    (hcc : c < c') : circStart pr c + pr c ≤ circStart pr c' := by
  unfold circStart
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter (fun j : Fin m => j < c)) (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact hcc
    · exact hj.trans hcc
  · intro j _ _; exact hpr j

theorem circ_start_add_le_total {m : ℕ} {pr : Fin m → ℝ} (hpr : ∀ c, 0 ≤ pr c) (c : Fin m) :
    circStart pr c + pr c ≤ ∑ j, pr j := by
  unfold circStart
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter (fun j : Fin m => j < c)) (by simp)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hpr j)

theorem circ_telescope {m : ℕ} (pr : Fin m → ℝ) (f : ℝ → ℝ) :
    ∑ c, (f (circStart pr c + pr c) - f (circStart pr c)) = f (∑ j, pr j) - f 0 := by
  classical
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < n), pr j
    with hS
  have h1 : ∀ c : Fin m, circStart pr c = S c := fun c => rfl
  have h2 : ∀ c : Fin m, circStart pr c + pr c = S ((c : ℕ) + 1) := by
    intro c
    rw [h1]
    simp only [hS]
    have : Finset.univ.filter (fun j : Fin m => (j : ℕ) < (c : ℕ) + 1) =
        insert c (Finset.univ.filter (fun j : Fin m => (j : ℕ) < c)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
      tauto
    rw [this, Finset.sum_insert (by simp), add_comm]
  have h0 : S 0 = 0 := by simp [hS]
  have hm : S m = ∑ j, pr j := by
    simp only [hS]
    congr 1
    ext j
    simp
  calc ∑ c, (f (circStart pr c + pr c) - f (circStart pr c))
      = ∑ c : Fin m, (f (S ((c : ℕ) + 1)) - f (S c)) := by
        refine Finset.sum_congr rfl (fun c _ => ?_); rw [h2, h1]
    _ = ∑ n ∈ Finset.range m, (f (S (n + 1)) - f (S n)) :=
        Fin.sum_univ_eq_sum_range (fun n => f (S (n + 1)) - f (S n)) m
    _ = f (S m) - f (S 0) := Finset.sum_range_sub (fun n => f (S n)) m
    _ = _ := by rw [h0, hm]

theorem circ_clamp_mono {x w y y' : ℝ} (h : y ≤ y') :
    min (max y x) (x + w) ≤ min (max y' x) (x + w) :=
  min_le_min_right _ (max_le_max_right _ h)

theorem circ_clamp_lip (x w a p : ℝ) (hp : 0 ≤ p) :
    min (max (a + p) x) (x + w) - min (max a x) (x + w) ≤ p := by
  simp only [min_def, max_def]; split_ifs <;> linarith

theorem circ_piece_le (x w a b p : ℝ) (hp : 0 ≤ p) (hb : b = a + p) :
    min (max b x) (x + w) - min (max a x) (x + w) ≤
      ((if x ≤ a ∧ b ≤ x + w then p else 0) + (if a < x ∧ x < b then p else 0)) +
        (if a < x + w ∧ x + w < b then p else 0) := by
  have hL := circ_clamp_lip x w a p hp
  rw [← hb] at hL
  have hnn : ∀ (Q : Prop) [Decidable Q], 0 ≤ (if Q then p else 0) := fun _ _ => by
    split_ifs <;> linarith
  by_cases H1 : x ≤ a ∧ b ≤ x + w
  · rw [ite_eq_left H1]; linarith [hnn (a < x ∧ x < b), hnn (a < x + w ∧ x + w < b)]
  by_cases H2 : a < x ∧ x < b
  · rw [ite_eq_left H2]; linarith [hnn (x ≤ a ∧ b ≤ x + w), hnn (a < x + w ∧ x + w < b)]
  by_cases H3 : a < x + w ∧ x + w < b
  · rw [ite_eq_left H3]; linarith [hnn (a < x ∧ x < b), hnn (x ≤ a ∧ b ≤ x + w)]
  rw [ite_eq_right H1, ite_eq_right H2, ite_eq_right H3]
  rcases lt_or_ge a x with h | h
  · have hbx : b ≤ x := le_of_not_gt (fun hc => H2 ⟨h, hc⟩)
    rw [max_eq_right h.le, max_eq_right hbx]; simp
  · have h' : x + w < b := lt_of_not_ge (fun hc => H1 ⟨h, hc⟩)
    have h'' : x + w ≤ a := le_of_not_gt (fun hc => H3 ⟨hc, h'⟩)
    rw [max_eq_left h, max_eq_left (by linarith), min_eq_right h'', min_eq_right (by linarith)]
    simp

theorem circ_sum_le_of_unique_pos {β : Type*} [Fintype β] (F : β → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hF0 : ∀ b, 0 ≤ F b) (hFP : ∀ b, F b ≤ P) (hu : ∀ b b', 0 < F b → 0 < F b' → b = b') :
    ∑ b, F b ≤ P := by
  by_cases h : ∃ b, 0 < F b
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single b]
    · exact hFP b
    · intro b' _ hne
      rcases (hF0 b').lt_or_eq with h' | h'
      · exact absurd (hu b' b h' hb) hne
      · exact h'.symm
    · simp
  · push Not at h
    calc ∑ b, F b ≤ ∑ _b : β, (0:ℝ) := Finset.sum_le_sum (fun b _ => h b)
      _ = 0 := by simp
      _ ≤ P := hP

theorem circ_cell_unique {m : ℕ} {pr : Fin m → ℝ} (hpr0 : ∀ c, 0 ≤ pr c) {q : ℝ} {c c' : Fin m}
    (h : circStart pr c < q ∧ q < circStart pr c + pr c)
    (h' : circStart pr c' < q ∧ q < circStart pr c' + pr c') : c = c' := by
  rcases lt_trichotomy c c' with hc | hc | hc
  · have := circ_start_add_le hpr0 hc; linarith [h.2, h'.1]
  · exact hc
  · have := circ_start_add_le hpr0 hc; linarith [h.1, h'.2]

theorem circ_point_unique {m : ℕ} {pr : Fin m → ℝ} {P : ℝ} (hP : 0 ≤ P) (hpr0 : ∀ c, 0 ≤ pr c)
    (hprP : ∀ c, pr c ≤ P) (q : ℝ) :
    ∑ c, ((if circStart pr c < q ∧ q < circStart pr c + pr c then pr c else 0) +
        (if circStart pr c + ∑ j, pr j < q ∧ q < circStart pr c + pr c + ∑ j, pr j
          then pr c else 0)) ≤ P := by
  classical
  set g := ∑ j, pr j with hg
  let F : Fin m × Bool → ℝ := fun b =>
    if b.2 then (if circStart pr b.1 < q ∧ q < circStart pr b.1 + pr b.1 then pr b.1 else 0)
    else (if circStart pr b.1 + g < q ∧ q < circStart pr b.1 + pr b.1 + g then pr b.1 else 0)
  have hF : ∑ b, F b = ∑ c, ((if circStart pr c < q ∧ q < circStart pr c + pr c then pr c else 0) +
        (if circStart pr c + g < q ∧ q < circStart pr c + pr c + g then pr c else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.sum_bool]
    rfl
  rw [← hF]
  have hcases : ∀ b : Fin m × Bool, 0 < F b →
      (b.2 = true ∧ circStart pr b.1 < q ∧ q < circStart pr b.1 + pr b.1) ∨
      (b.2 = false ∧ circStart pr b.1 < q - g ∧ q - g < circStart pr b.1 + pr b.1) := by
    rintro ⟨c, e⟩ hb
    cases e
    · right
      have hb' : 0 < (if circStart pr c + g < q ∧ q < circStart pr c + pr c + g
          then pr c else 0) := hb
      split_ifs at hb' with H
      · exact ⟨rfl, by linarith [H.1], by linarith [H.2]⟩
      · exact absurd hb' (lt_irrefl 0)
    · left
      have hb' : 0 < (if circStart pr c < q ∧ q < circStart pr c + pr c then pr c else 0) := hb
      split_ifs at hb' with H
      · exact ⟨rfl, H⟩
      · exact absurd hb' (lt_irrefl 0)
  apply circ_sum_le_of_unique_pos F P hP
  · rintro ⟨c, e⟩; simp only [F]; split_ifs <;> first | exact hpr0 c | exact le_refl 0
  · rintro ⟨c, e⟩; simp only [F]; split_ifs <;> first | exact hprP c | exact hP
  · rintro ⟨c, e⟩ ⟨c', e'⟩ hb hb'
    have hgc : ∀ d : Fin m, circStart pr d + pr d ≤ g := fun d => circ_start_add_le_total hpr0 d
    have hs0 : ∀ d : Fin m, 0 ≤ circStart pr d := fun d => circ_start_nonneg hpr0 d
    rcases hcases _ hb with ⟨he, h1⟩ | ⟨he, h1⟩ <;>
      rcases hcases _ hb' with ⟨he', h1'⟩ | ⟨he', h1'⟩ <;> simp only at he he' h1 h1' <;>
      subst he he'
    · rw [circ_cell_unique hpr0 h1 h1']
    · linarith [hgc c, hs0 c', h1.2, h1'.1]
    · linarith [hgc c', hs0 c, h1'.2, h1.1]
    · rw [circ_cell_unique hpr0 h1 h1']

theorem circ_window_price {m : ℕ} (pr : Fin m → ℝ) (P w x : ℝ) (hP : 0 ≤ P)
    (hpr0 : ∀ c, 0 ≤ pr c) (hprP : ∀ c, pr c ≤ P) (hw0 : 0 ≤ w) (hwg : w ≤ ∑ j, pr j)
    (hx0 : 0 ≤ x) (hxg : x ≤ ∑ j, pr j) :
    w - 2 * P ≤ ∑ c ∈ circWindow pr w x, pr c ∧ ∑ c ∈ circWindow pr w x, pr c ≤ w := by
  classical
  have hmem : ∀ c, c ∈ circWindow pr w x ↔ circInWindow pr (∑ j, pr j) w x c := by
    intro c; simp [circWindow]
  set g := ∑ j, pr j with hg
  set cl : ℝ → ℝ := fun y => min (max y x) (x + w) with hcl
  have h1 := circ_telescope pr cl
  have h2 := circ_telescope pr (fun y => cl (y + g))
  beta_reduce at h2
  have hid : ∑ c, ((cl (circStart pr c + pr c) - cl (circStart pr c)) +
      (cl (circStart pr c + pr c + g) - cl (circStart pr c + g))) = w := by
    have e1 : cl 0 = x := by
      simp only [hcl]; rw [max_eq_right hx0, min_eq_left (by linarith)]
    have e2 : cl (g + g) = x + w := by
      simp only [hcl]; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    rw [Finset.sum_add_distrib, h1, h2, ← hg, zero_add, e1, e2]
    ring
  have hℓ0 : ∀ a b, a ≤ b → 0 ≤ cl b - cl a := fun a b h => sub_nonneg.mpr (circ_clamp_mono h)
  have hpc : ∀ c, 0 ≤ circStart pr c := fun c => circ_start_nonneg hpr0 c
  constructor
  · have hpiece : ∀ c, ((cl (circStart pr c + pr c) - cl (circStart pr c)) +
        (cl (circStart pr c + pr c + g) - cl (circStart pr c + g))) ≤
        ((if x ≤ circStart pr c ∧ circStart pr c + pr c ≤ x + w then pr c else 0) +
          (if x ≤ circStart pr c + g ∧ circStart pr c + pr c + g ≤ x + w then pr c else 0)) +
        ((if circStart pr c < x ∧ x < circStart pr c + pr c then pr c else 0) +
          (if circStart pr c + g < x ∧ x < circStart pr c + pr c + g then pr c else 0)) +
        ((if circStart pr c < x + w ∧ x + w < circStart pr c + pr c then pr c else 0) +
          (if circStart pr c + g < x + w ∧ x + w < circStart pr c + pr c + g
            then pr c else 0)) := by
      intro c
      have k1 := circ_piece_le x w (circStart pr c) (circStart pr c + pr c) (pr c) (hpr0 c) rfl
      have k2 := circ_piece_le x w (circStart pr c + g) (circStart pr c + pr c + g) (pr c)
        (hpr0 c) (by ring)
      simp only [hcl]
      linarith
    have hA : ∀ c, ((if x ≤ circStart pr c ∧ circStart pr c + pr c ≤ x + w then pr c else 0) +
          (if x ≤ circStart pr c + g ∧ circStart pr c + pr c + g ≤ x + w then pr c else 0)) ≤
          (if c ∈ circWindow pr w x then pr c else 0) := by
      intro c
      by_cases H0 : x ≤ circStart pr c ∧ circStart pr c + pr c ≤ x + w
      · have hc : c ∈ circWindow pr w x := (hmem c).2 (Or.inl H0)
        rw [ite_eq_left H0, ite_eq_left hc]
        by_cases H1 : x ≤ circStart pr c + g ∧ circStart pr c + pr c + g ≤ x + w
        · rw [ite_eq_left H1]; linarith [H0.1, H1.2, hpr0 c]
        · rw [ite_eq_right H1]; linarith
      · rw [ite_eq_right H0]
        by_cases H1 : x ≤ circStart pr c + g ∧ circStart pr c + pr c + g ≤ x + w
        · have hc : c ∈ circWindow pr w x := (hmem c).2 (Or.inr H1)
          rw [ite_eq_left H1, ite_eq_left hc]; linarith
        · rw [ite_eq_right H1]
          split_ifs <;> linarith [hpr0 c]
    have hB := circ_point_unique hP hpr0 hprP x
    have hC := circ_point_unique hP hpr0 hprP (x + w)
    rw [← hg] at hB hC
    have hW : ∑ c ∈ circWindow pr w x, pr c =
        ∑ c, (if c ∈ circWindow pr w x then pr c else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hpiece c)
    rw [hid, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hA' := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hA c)
    rw [hW]
    linarith
  · calc ∑ c ∈ circWindow pr w x, pr c
        ≤ ∑ c ∈ circWindow pr w x, ((cl (circStart pr c + pr c) - cl (circStart pr c)) +
            (cl (circStart pr c + pr c + g) - cl (circStart pr c + g))) := by
          apply Finset.sum_le_sum
          intro c hc
          rw [hmem] at hc
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : cl (circStart pr c + pr c) - cl (circStart pr c) = pr c := by
              simp only [hcl]
              rw [max_eq_left (by linarith [hpr0 c]), max_eq_left h1, min_eq_left h2,
                min_eq_left (by linarith [hpr0 c])]
              ring
            linarith [hℓ0 (circStart pr c + g) (circStart pr c + pr c + g) (by linarith [hpr0 c])]
          · have : cl (circStart pr c + pr c + g) - cl (circStart pr c + g) = pr c := by
              simp only [hcl]
              rw [max_eq_left (by linarith [hpr0 c]), max_eq_left h1, min_eq_left h2,
                min_eq_left (by linarith [hpr0 c])]
              ring
            linarith [hℓ0 (circStart pr c) (circStart pr c + pr c) (by linarith [hpr0 c])]
      _ ≤ ∑ c, ((cl (circStart pr c + pr c) - cl (circStart pr c)) +
            (cl (circStart pr c + pr c + g) - cl (circStart pr c + g))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro c _ _
          linarith [hℓ0 (circStart pr c + g) (circStart pr c + pr c + g) (by linarith [hpr0 c]),
            hℓ0 (circStart pr c) (circStart pr c + pr c) (by linarith [hpr0 c])]
      _ = w := hid

theorem circ_count_le (N : ℕ) (δ a b L : ℝ) (hδ : 0 < δ) (hL0 : 0 ≤ L)
    (hab : b + δ ≤ a + L * δ) (Q : Fin N → Prop) [DecidablePred Q]
    (hQ : ∀ n : Fin N, Q n → (a ≤ ((n : ℕ) : ℝ) * δ ∧ ((n : ℕ) : ℝ) * δ ≤ b) ∨
      (a ≤ ((n : ℕ) : ℝ) * δ - N * δ ∧ ((n : ℕ) : ℝ) * δ - N * δ ≤ b)) :
    ((Finset.univ.filter Q).card : ℝ) ≤ L := by
  set cl : ℝ → ℝ := fun y => min (max y a) (a + L * δ) with hcl
  have hmono : ∀ y y', y ≤ y' → 0 ≤ cl y' - cl y := fun y y' h =>
    sub_nonneg.mpr (min_le_min_right _ (max_le_max_right _ h))
  have hD1 : ∀ y y', y' = y + δ → a ≤ y → y ≤ b → cl y' - cl y = δ := by
    intro y y' hy h1 h2
    subst hy
    simp only [hcl]
    rw [max_eq_left (by linarith), max_eq_left h1, min_eq_left (by linarith),
      min_eq_left (by nlinarith)]
    ring
  have hsum : ((Finset.univ.filter Q).card : ℝ) * δ ≤
      ∑ n : Fin N, ((cl (((n : ℕ) + 1 : ℕ) * δ) - cl (((n : ℕ) : ℝ) * δ)) +
        (cl ((((n : ℕ) + 1 : ℕ) : ℝ) * δ - N * δ) - cl (((n : ℕ) : ℝ) * δ - N * δ))) := by
    have : ((Finset.univ.filter Q).card : ℝ) * δ = ∑ n : Fin N, (if Q n then δ else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    apply Finset.sum_le_sum
    intro n _
    have e1 : ((((n : ℕ) + 1 : ℕ) : ℝ) * δ) = ((n : ℕ) : ℝ) * δ + δ := by push_cast; ring
    have e2 : ((((n : ℕ) + 1 : ℕ) : ℝ) * δ - N * δ) = (((n : ℕ) : ℝ) * δ - N * δ) + δ := by
      push_cast; ring
    have m1 := hmono _ _ (show ((n : ℕ) : ℝ) * δ ≤ (((n : ℕ) + 1 : ℕ) : ℝ) * δ by
      rw [e1]; linarith)
    have m2 := hmono _ _ (show ((n : ℕ) : ℝ) * δ - N * δ ≤ (((n : ℕ) + 1 : ℕ) : ℝ) * δ - N * δ by
      rw [e2]; linarith)
    split_ifs with hq
    · rcases hQ n hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hD1 _ _ e1 h1 h2]; linarith
      · rw [hD1 _ _ e2 h1 h2]; linarith
    · linarith
  have htel : ∑ n : Fin N, ((cl (((n : ℕ) + 1 : ℕ) * δ) - cl (((n : ℕ) : ℝ) * δ)) +
        (cl ((((n : ℕ) + 1 : ℕ) : ℝ) * δ - N * δ) - cl (((n : ℕ) : ℝ) * δ - N * δ))) =
      cl (N * δ) - cl (-(N * δ)) := by
    rw [Finset.sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => cl (((i + 1 : ℕ) : ℝ) * δ) - cl ((i : ℝ) * δ)) N,
      Fin.sum_univ_eq_sum_range
        (fun i : ℕ => cl (((i + 1 : ℕ) : ℝ) * δ - N * δ) - cl ((i : ℝ) * δ - N * δ)) N,
      Finset.sum_range_sub (fun i : ℕ => cl ((i : ℝ) * δ)) N,
      Finset.sum_range_sub (fun i : ℕ => cl ((i : ℝ) * δ - N * δ)) N]
    simp only [Nat.cast_zero, zero_mul, sub_self, zero_sub]
    ring
  have hub : cl (N * δ) ≤ a + L * δ := min_le_right _ _
  have hlb : a ≤ cl (-(N * δ)) := le_min (le_max_right _ _) (by nlinarith)
  have : ((Finset.univ.filter Q).card : ℝ) * δ ≤ L * δ := by linarith
  exact le_of_mul_le_mul_right this hδ

theorem circ_exp_avg {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (hN : 0 < N)
    (X : ι → Fin N → ℝ) (hX0 : ∀ i τ, 0 ≤ X i τ) (hX1 : ∀ i τ, X i τ ≤ 1)
    (hE : ∑ i, ∑ τ, X i τ ≤ N / 2) :
    ∑ t : ι → Fin N, Real.exp (∑ i, X i (t i)) ≤ (N : ℝ) ^ Fintype.card ι * Real.exp 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun i τ => Real.exp (X i τ))]
  have hi : ∀ i, ∑ τ, Real.exp (X i τ) ≤ N * Real.exp (2 * (∑ τ, X i τ) / N) := by
    intro i
    have h1 : ∀ τ, Real.exp (X i τ) ≤ 1 + 2 * X i τ := by
      intro τ
      have := Real.abs_exp_sub_one_le (x := X i τ)
        (by rw [abs_of_nonneg (hX0 i τ)]; exact hX1 i τ)
      rw [abs_of_nonneg (hX0 i τ)] at this
      linarith [le_abs_self (Real.exp (X i τ) - 1)]
    calc ∑ τ, Real.exp (X i τ) ≤ ∑ τ, (1 + 2 * X i τ) := Finset.sum_le_sum (fun τ _ => h1 τ)
      _ = N + 2 * ∑ τ, X i τ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ = N * (2 * (∑ τ, X i τ) / N + 1) := by field_simp; ring
      _ ≤ N * Real.exp (2 * (∑ τ, X i τ) / N) := by
          gcongr; exact Real.add_one_le_exp _
  calc ∏ i, ∑ τ, Real.exp (X i τ) ≤ ∏ i, ((N : ℝ) * Real.exp (2 * (∑ τ, X i τ) / N)) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun τ _ => (Real.exp_pos _).le))
          (fun i _ => hi i)
    _ = (N : ℝ) ^ Fintype.card ι * Real.exp (∑ i, 2 * (∑ τ, X i τ) / N) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]; rfl
    _ ≤ (N : ℝ) ^ Fintype.card ι * Real.exp 1 := by
        gcongr
        rw [← Finset.sum_div, ← Finset.mul_sum, div_le_one hNr]
        linarith

theorem circ_cell_count {m : ℕ} (pr : Fin m → ℝ) (hpr0 : ∀ c, 0 ≤ pr c) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (N : ℕ) (hN : 0 < N) (c : Fin m) (hpc : 0 < pr c) :
    ((Finset.univ.filter (fun τ : Fin N => c ∈ circWindow pr (lam * ∑ j, pr j)
      (((τ : ℕ) : ℝ) * ((∑ j, pr j) / N)))).card : ℝ) ≤ lam * N + 1 := by
  classical
  have hmem : ∀ w x, c ∈ circWindow pr w x ↔ circInWindow pr (∑ j, pr j) w x c := by
    intro w x; simp [circWindow]
  set g := ∑ j, pr j with hg
  have hgpos : 0 < g := lt_of_lt_of_le hpc
    (Finset.single_le_sum (fun j _ => hpr0 j) (Finset.mem_univ c))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < g / N := div_pos hgpos hNr
  have hNδ : (N : ℝ) * (g / N) = g := by field_simp
  apply circ_count_le N (g / N) (circStart pr c + pr c - lam * g) (circStart pr c) (lam * N + 1)
    hδ (by positivity)
  · have : (lam * N + 1) * (g / N) = lam * g + g / N := by rw [add_mul, mul_assoc, hNδ, one_mul]
    rw [this]; linarith [hpr0 c]
  · intro τ hτ
    rw [hmem, hNδ] at *
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith

theorem circ_stack_avg {m : ℕ} (pr : Fin m → ℝ) (hpr0 : ∀ c, 0 ≤ pr c) (v : Fin m → ℝ)
    (U : ℝ) (hv0 : ∀ c, 0 ≤ v c) (hv : ∀ c, v c ≤ U * pr c) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (N : ℕ) (hN : 0 < N) :
    ∑ τ : Fin N, ∑ c ∈ circWindow pr (lam * ∑ j, pr j) (((τ : ℕ) : ℝ) * ((∑ j, pr j) / N)), v c
      ≤ (lam * N + 1) * ∑ c, v c := by
  classical
  have h1 : ∀ τ : Fin N, ∑ c ∈ circWindow pr (lam * ∑ j, pr j) (((τ : ℕ) : ℝ) * ((∑ j, pr j) / N)),
      v c = ∑ c, (if c ∈ circWindow pr (lam * ∑ j, pr j) (((τ : ℕ) : ℝ) * ((∑ j, pr j) / N))
        then v c else 0) := by
    intro τ; rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  have hms : (lam * N + 1) * ∑ c, v c = ∑ c, (lam * N + 1) * v c := Finset.mul_sum _ _ _
  rw [Finset.sum_comm, hms]
  apply Finset.sum_le_sum
  intro c _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rcases (hpr0 c).lt_or_eq with hpc | hpc
  · exact mul_le_mul_of_nonneg_right (circ_cell_count pr hpr0 lam hlam0 N hN c hpc) (hv0 c)
  · have : v c = 0 := le_antisymm (by have := hv c; rw [← hpc, mul_zero] at this; exact this)
      (hv0 c)
    rw [this]; simp

theorem circ_exists_circular_withdrawal_of_nonneg
    {ι Row : Type} [Fintype ι] [Fintype Row]
    (m : ι → ℕ) (pr : (i : ι) → Fin (m i) → ℝ) (val : Row → (i : ι) → Fin (m i) → ℝ)
    (P z : ℝ) (lam : ι → ℝ) (u Vg : Row → ℝ) (k : ℕ)
    (hP : 0 ≤ P) (hpr0 : ∀ i c, 0 ≤ pr i c) (hprP : ∀ i c, pr i c ≤ P)
    (hg : ∀ i, ∑ c, pr i c ≤ 2)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlamz : ∀ i, lam i ≤ z) (hz1 : z ≤ 1) (hz0 : 0 ≤ z)
    (hval0 : ∀ h i c, 0 ≤ val h i c) (hval : ∀ h i c, val h i c ≤ u h * pr i c)
    (hu : ∀ h, u h ≤ 2 * Vg h)
    (hsum : ∀ h, ∑ i, ∑ c, val h i c ≤ Vg h)
    (hk : Fintype.card Row ≤ k) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧
      (∀ i, lam i * (∑ c, pr i c) - 2 * P ≤
              ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (x i), pr i c ∧
            ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (x i), pr i c ≤
              lam i * ∑ c, pr i c) ∧
      (∀ h, ∑ i, ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (x i), val h i c ≤
              12 * z * Real.log (2 * k) * Vg h) := by
  classical
  have hg0 : ∀ i, 0 ≤ ∑ c, pr i c := fun i => Finset.sum_nonneg (fun c _ => hpr0 i c)
  have hVg0 : ∀ h, 0 ≤ Vg h := fun h => le_trans
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun c _ => hval0 h i c))) (hsum h)
  have hlam1 : ∀ i, lam i ≤ 1 := fun i => (hlamz i).trans hz1
  have hprice : ∀ i (x : ℝ), 0 ≤ x → x ≤ ∑ c, pr i c →
      lam i * (∑ c, pr i c) - 2 * P ≤
              ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) x, pr i c ∧
            ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) x, pr i c ≤
              lam i * ∑ c, pr i c := by
    intro i x hx0 hxg
    exact circ_window_price (pr i) P (lam i * ∑ c, pr i c) x hP (hpr0 i) (hprP i)
      (mul_nonneg (hlam0 i) (hg0 i)) (by nlinarith [hlam1 i, hg0 i]) hx0 hxg
  have hval2 : ∀ h i c, val h i c ≤ 2 * Vg h * pr i c := fun h i c =>
    (hval h i c).trans (mul_le_mul_of_nonneg_right (hu h) (hpr0 i c))
  -- the value of one admissible window is at most `4 z Vg h`
  have hwin : ∀ h i (x : ℝ), 0 ≤ x → x ≤ ∑ c, pr i c →
      ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) x, val h i c ≤ 4 * z * Vg h := by
    intro h i x hx0 hxg
    have hp := (hprice i x hx0 hxg).2
    calc ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) x, val h i c
        ≤ ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) x, 2 * Vg h * pr i c :=
          Finset.sum_le_sum (fun c _ => hval2 h i c)
      _ = 2 * Vg h * ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) x, pr i c :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * Vg h * (lam i * ∑ c, pr i c) := by
          exact mul_le_mul_of_nonneg_left hp (by linarith [hVg0 h])
      _ ≤ 2 * Vg h * (z * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hVg0 h])
          exact mul_le_mul (hlamz i) (hg i) (hg0 i) hz0
      _ = 4 * z * Vg h := by ring
  rcases hz0.lt_or_eq with hz | hz
  swap
  · -- `z = 0`
    refine ⟨fun _ => 0, fun _ => le_rfl, fun i => hprice i 0 le_rfl (hg0 i), fun h => ?_⟩
    calc ∑ i, ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) 0, val h i c
        ≤ ∑ _i : ι, 4 * z * Vg h := Finset.sum_le_sum (fun i _ => hwin h i 0 le_rfl (hg0 i))
      _ = 12 * z * Real.log (2 * k) * Vg h := by rw [← hz]; simp
  -- `z > 0`: discretize the offsets
  obtain ⟨N, hN, hNz⟩ : ∃ N : ℕ, 0 < N ∧ 1 ≤ z * N := by
    refine ⟨⌈1 / z⌉₊, Nat.ceil_pos.mpr (by positivity), ?_⟩
    have := Nat.le_ceil (1 / z)
    rw [div_le_iff₀ hz] at this
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hxadm : ∀ i (τ : Fin N), 0 ≤ ((τ : ℕ) : ℝ) * ((∑ c, pr i c) / N) ∧
      ((τ : ℕ) : ℝ) * ((∑ c, pr i c) / N) ≤ ∑ c, pr i c := by
    intro i τ
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hg0 i) hNr.le)
    · have hτ : ((τ : ℕ) : ℝ) ≤ N := by exact_mod_cast τ.isLt.le
      calc ((τ : ℕ) : ℝ) * ((∑ c, pr i c) / N) ≤ N * ((∑ c, pr i c) / N) :=
            mul_le_mul_of_nonneg_right hτ (div_nonneg (hg0 i) hNr.le)
        _ = ∑ c, pr i c := by field_simp
  obtain ⟨V, hV⟩ : ∃ V : Row → (i : ι) → Fin N → ℝ, ∀ h i τ, V h i τ =
      ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (((τ : ℕ) : ℝ) * ((∑ c, pr i c) / N)),
        val h i c := ⟨fun h i τ => _, fun _ _ _ => rfl⟩
  have hV0 : ∀ h i τ, 0 ≤ V h i τ := fun h i τ => by
    rw [hV]; exact Finset.sum_nonneg (fun c _ => hval0 h i c)
  have hV4 : ∀ h i τ, V h i τ ≤ 4 * z * Vg h := fun h i τ => by
    rw [hV]; exact hwin h i _ (hxadm i τ).1 (hxadm i τ).2
  have hVavg : ∀ h i, ∑ τ, V h i τ ≤ 2 * z * N * ∑ c, val h i c := by
    intro h i
    rw [Finset.sum_congr rfl (fun τ _ => hV h i τ)]
    calc _ ≤ (lam i * N + 1) * ∑ c, val h i c :=
          circ_stack_avg (pr i) (hpr0 i) (val h i) (u h) (hval0 h i) (hval h i) (lam i)
            (hlam0 i) N hN
      _ ≤ 2 * z * N * ∑ c, val h i c := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun c _ => hval0 h i c))
        have := mul_le_mul_of_nonneg_right (hlamz i) hNr.le
        linarith
  obtain ⟨X, hX⟩ : ∃ X : Row → (i : ι) → Fin N → ℝ, ∀ h i τ,
      X h i τ = V h i τ / (4 * z * Vg h) := ⟨fun h i τ => V h i τ / (4 * z * Vg h),
        fun _ _ _ => rfl⟩
  have hX0 : ∀ h i τ, 0 ≤ X h i τ := fun h i τ => by
    rw [hX]; exact div_nonneg (hV0 h i τ) (by have := hVg0 h; positivity)
  have hX1 : ∀ h i τ, X h i τ ≤ 1 := by
    intro h i τ
    rw [hX]
    rcases (hVg0 h).lt_or_eq with hv | hv
    · rw [div_le_one (by positivity)]; exact hV4 h i τ
    · rw [← hv, mul_zero, div_zero]; exact zero_le_one
  have hXE : ∀ h, ∑ i, ∑ τ, X h i τ ≤ N / 2 := by
    intro h
    rcases (hVg0 h).lt_or_eq with hv | hv
    · have hD : 0 < 4 * z * Vg h := by positivity
      simp_rw [hX, ← Finset.sum_div]
      rw [div_le_iff₀ hD]
      calc ∑ i, ∑ τ, V h i τ ≤ ∑ i, 2 * z * N * ∑ c, val h i c :=
            Finset.sum_le_sum (fun i _ => hVavg h i)
        _ = 2 * z * N * ∑ i, ∑ c, val h i c := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * z * N * Vg h := mul_le_mul_of_nonneg_left (hsum h) (by positivity)
        _ = N / 2 * (4 * z * Vg h) := by ring
    · simp_rw [hX, ← hv, mul_zero, div_zero, Finset.sum_const_zero]; positivity
  have hexp : ∀ h, ∑ t : ι → Fin N, Real.exp (∑ i, X h i (t i)) ≤
      (N : ℝ) ^ Fintype.card ι * Real.exp 1 :=
    fun h => circ_exp_avg N hN (X h) (hX0 h) (hX1 h) (hXE h)
  have htot : ∑ t : ι → Fin N, ∑ h, Real.exp (∑ i, X h i (t i)) ≤
      ∑ _t : ι → Fin N, ((Fintype.card Row : ℝ) * Real.exp 1) := by
    rw [Finset.sum_comm]
    calc ∑ h, ∑ t : ι → Fin N, Real.exp (∑ i, X h i (t i))
        ≤ ∑ _h : Row, (N : ℝ) ^ Fintype.card ι * Real.exp 1 :=
          Finset.sum_le_sum (fun h _ => hexp h)
      _ = ∑ _t : ι → Fin N, ((Fintype.card Row : ℝ) * Real.exp 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le
    ⟨fun _ => ⟨0, hN⟩, Finset.mem_univ _⟩ htot
  refine ⟨fun i => ((t i : ℕ) : ℝ) * ((∑ c, pr i c) / N), fun i => (hxadm i (t i)).1,
    fun i => hprice i _ (hxadm i (t i)).1 (hxadm i (t i)).2, fun h => ?_⟩
  rw [Finset.sum_congr rfl (fun i _ => (hV h i (t i)).symm)]
  rcases (hVg0 h).lt_or_eq with hv | hv
  swap
  · calc ∑ i, V h i (t i) ≤ ∑ _i : ι, 4 * z * Vg h :=
          Finset.sum_le_sum (fun i _ => hV4 h i (t i))
      _ = 12 * z * Real.log (2 * k) * Vg h := by rw [← hv]; simp
  have hk1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ Fintype.card Row := Fintype.card_pos_iff.mpr ⟨h⟩
    exact_mod_cast this.trans hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hexph : Real.exp (∑ i, X h i (t i)) ≤ k * Real.exp 1 := by
    calc Real.exp (∑ i, X h i (t i)) ≤ ∑ h', Real.exp (∑ i, X h' i (t i)) :=
          Finset.single_le_sum (f := fun h' => Real.exp (∑ i, X h' i (t i)))
            (fun h' _ => (Real.exp_pos _).le) (Finset.mem_univ h)
      _ ≤ (Fintype.card Row : ℝ) * Real.exp 1 := ht
      _ ≤ k * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Real.exp_pos 1).le
  have hlog : ∑ i, X h i (t i) ≤ Real.log k + 1 := by
    have := (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < k * Real.exp 1)).mpr hexph
    rwa [Real.log_mul hk0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  have hlog2 : Real.log (2 * k) = Real.log 2 + Real.log k :=
    Real.log_mul (by norm_num) hk0.ne'
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
  have h2 := Real.log_two_gt_d9
  have hD : 0 < 4 * z * Vg h := by positivity
  have hXs : ∑ i, X h i (t i) = (∑ i, V h i (t i)) / (4 * z * Vg h) := by
    simp_rw [hX]; rw [Finset.sum_div]
  rw [hXs, div_le_iff₀ hD] at hlog
  have hfin : Real.log k + 1 ≤ 3 * Real.log (2 * k) := by rw [hlog2]; norm_num at h2; linarith
  have := mul_le_mul_of_nonneg_right hfin hD.le
  linarith

theorem exists_circular_withdrawal
    {ι Row : Type} [Fintype ι] [Fintype Row]
    (m : ι → ℕ) (pr : (i : ι) → Fin (m i) → ℝ) (val : Row → (i : ι) → Fin (m i) → ℝ)
    (P z : ℝ) (lam : ι → ℝ) (u Vg : Row → ℝ) (k : ℕ)
    (hP : 0 ≤ P) (hpr0 : ∀ i c, 0 ≤ pr i c) (hprP : ∀ i c, pr i c ≤ P)
    (hg : ∀ i, ∑ c, pr i c ≤ 2)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlamz : ∀ i, lam i ≤ z) (hz1 : z ≤ 1) (hz0 : 0 ≤ z)
    (hval0 : ∀ h i c, 0 ≤ val h i c) (hval : ∀ h i c, val h i c ≤ u h * pr i c)
    (hu : ∀ h, u h ≤ 2 * Vg h)
    (hsum : ∀ h, ∑ i, ∑ c, val h i c ≤ Vg h)
    (hk : Fintype.card Row ≤ k) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧
      (∀ i, lam i * (∑ c, pr i c) - 2 * P ≤
              ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (x i), pr i c ∧
            ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (x i), pr i c ≤
              lam i * ∑ c, pr i c) ∧
      (∀ h, ∑ i, ∑ c ∈ circWindow (pr i) (lam i * ∑ c, pr i c) (x i), val h i c ≤
              12 * z * Real.log (2 * k) * Vg h) :=
  circ_exists_circular_withdrawal_of_nonneg m pr val P z lam u Vg k hP hpr0 hprP hg hlam0 hlamz hz1
    hz0 hval0 hval hu hsum hk



end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

/-! ### H. Parameters of Lemma B.1 and their inequalities -/

/-- `J = ⌈k^{1/4}⌉`. -/
noncomputable def prmJ (k : ℕ) : ℝ := (⌈(k : ℝ) ^ ((1 : ℝ) / 4)⌉₊ : ℝ)
/-- `a = 10⁻⁵ k^{-1/16}`. -/
noncomputable def prmA (k : ℕ) : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 16) / 10 ^ 5
/-- `s = a / (10⁴ J²)`. -/
noncomputable def prmS (k : ℕ) : ℝ := prmA k / (10 ^ 4 * prmJ k ^ 2)
/-- `P = a / (10⁶ J √k)`. -/
noncomputable def prmP (k : ℕ) : ℝ := prmA k / (10 ^ 6 * prmJ k * Real.sqrt k)
/-- `π = 2P`. -/
noncomputable def prmPi (k : ℕ) : ℝ := 2 * prmP k
/-- `γ = a / (10⁶ k¹⁰)`. -/
noncomputable def prmGamma (k : ℕ) : ℝ := prmA k / (10 ^ 6 * (k : ℝ) ^ 10)
/-- `δ₀ = P / (4k)`. -/
noncomputable def prmDelta (k : ℕ) : ℝ := prmP k / (4 * k)
/-- `ξ = C' a log(2k)` with `C' = 120`. -/
noncomputable def prmXi (k : ℕ) : ℝ := 120 * prmA k * Real.log (2 * k)
/-- Number of rounds `⌈50(b+1)⌉`. -/
noncomputable def numRounds (b : ℝ) : ℕ := ⌈50 * (b + 1)⌉₊

theorem prm_aux_rpow_eq (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (k : ℝ) ^ (-(n : ℝ) / 400) = (((k : ℝ) ^ ((1 : ℝ) / 400)) ^ n)⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_neg hk0.le]
  congr 1; ring

theorem prm_aux_u_ge (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 400) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.one_le_rpow hk1 (by norm_num)

theorem prm_aux_kinv_le (k : ℕ) (hk : 1 ≤ k) : (k : ℝ)⁻¹ ≤ (k : ℝ) ^ (-(1 : ℝ) / 16) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)

theorem prm_aux_A_pos (k : ℕ) (hk : 1 ≤ k) : 0 < prmA k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold prmA; positivity

theorem prm_aux_A_le (k : ℕ) (hk : 1 ≤ k) : prmA k ≤ 1 / 10 ^ 5 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold prmA
  have : (k : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  gcongr

theorem prm_aux_A_ge (k : ℕ) (hk : 1 ≤ k) : 1 / (10 ^ 5 * (k : ℝ)) ≤ prmA k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := prm_aux_kinv_le k hk
  unfold prmA
  rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
  gcongr

/-- `ξ ≤ k^{-1/25}/18`. -/
theorem prm_aux_xi_le (k : ℕ) (hk : 1 ≤ k) :
    prmXi k ≤ (k : ℝ) ^ (-(1 : ℝ) / 25) / 18 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set u := (k : ℝ) ^ ((1 : ℝ) / 400) with hu
  have hu1 : 1 ≤ u := prm_aux_u_ge k hk
  have hu0 : 0 < u := by linarith
  have e16 : (k : ℝ) ^ (-(1 : ℝ) / 16) = (u ^ 25)⁻¹ := by
    rw [← prm_aux_rpow_eq k hk 25]; norm_num
  have e25 : (k : ℝ) ^ (-(1 : ℝ) / 25) = (u ^ 16)⁻¹ := by
    rw [← prm_aux_rpow_eq k hk 16]; norm_num
  have hlogu : Real.log u = Real.log k / 400 := by
    rw [hu, Real.log_rpow hk0]; ring
  have hlog9 : 9 * Real.log u ≤ u ^ 9 - 1 := by
    have := Real.log_le_sub_one_of_pos (pow_pos hu0 9)
    rwa [Real.log_pow] at this
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2k : Real.log (2 * k) ≤ 400 / 9 * u ^ 9 := by
    rw [Real.log_mul (by norm_num) hk0.ne']
    have : Real.log k = 400 * Real.log u := by rw [hlogu]; ring
    rw [this]; nlinarith
  have hlogpos : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith [(by exact_mod_cast hk : (1:ℝ) ≤ k)])
  unfold prmXi prmA
  rw [e16, e25]
  have hu25 : 0 < u ^ 25 := by positivity
  have hu16 : 0 < u ^ 16 := by positivity
  have : u ^ 25 = u ^ 16 * u ^ 9 := by ring
  rw [this]
  rw [div_eq_mul_inv, mul_inv]
  have hu9 : 0 < u ^ 9 := by positivity
  calc 120 * ((u ^ 16)⁻¹ * (u ^ 9)⁻¹ * (10 ^ 5)⁻¹) * Real.log (2 * ↑k)
      = 120 * (u ^ 16)⁻¹ * (10 ^ 5)⁻¹ * (Real.log (2 * ↑k) / u ^ 9) := by ring
    _ ≤ 120 * (u ^ 16)⁻¹ * (10 ^ 5)⁻¹ * (400 / 9) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hu9]; linarith
    _ ≤ (u ^ 16)⁻¹ / 18 := by
        have : 0 < (u ^ 16)⁻¹ := by positivity
        nlinarith

theorem prm_aux_J (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ prmJ k ∧ (k : ℝ) ^ ((1 : ℝ) / 4) ≤ prmJ k ∧ prmJ k ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hk1 (by norm_num)
  have h2 : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ prmJ k := Nat.le_ceil _
  have h3 : prmJ k < (k : ℝ) ^ ((1 : ℝ) / 4) + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨by linarith, h2, by linarith⟩

theorem prm_basic (k : ℕ) (hk : 1 ≤ k) :
    0 < prmA k ∧ prmA k ≤ 1 / 10 ^ 5 ∧ 1 ≤ prmJ k ∧ (k : ℝ) ^ ((1 : ℝ) / 4) ≤ prmJ k ∧
    prmJ k ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 4) ∧ 0 < prmS k ∧ 0 < prmP k ∧
    prmP k ≤ prmA k / 10 ^ 6 ∧ 0 < prmGamma k ∧ prmGamma k ≤ prmA k / 10 ^ 6 ∧
    0 < prmDelta k ∧ 0 < prmXi k ∧ prmXi k ≤ 1 / 10 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hA := prm_aux_A_pos k hk
  have hA' := prm_aux_A_le k hk
  obtain ⟨hJ1, hJ2, hJ3⟩ := prm_aux_J k hk
  have hsq : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk1
  have hP : 0 < prmP k := by unfold prmP; positivity
  have hxi := prm_aux_xi_le k hk
  have hk25 : (k : ℝ) ^ (-(1 : ℝ) / 25) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  refine ⟨hA, hA', hJ1, hJ2, hJ3, ?_, hP, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · unfold prmS; positivity
  · unfold prmP
    apply div_le_div_of_nonneg_left hA.le (by norm_num)
    nlinarith
  · unfold prmGamma; positivity
  · unfold prmGamma
    apply div_le_div_of_nonneg_left hA.le (by norm_num)
    have : 1 ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk1
    nlinarith
  · unfold prmDelta; positivity
  · unfold prmXi
    have : 0 < Real.log (2 * k) := Real.log_pos (by linarith)
    positivity

/-- Initial conversion: summed grid-unit shortfall `3k²(1000k)⁻⁸` is below `a/20`. -/
theorem prm_init_range (k : ℕ) (hk : 1 ≤ k) :
    3 * (k : ℝ) ^ 2 * ((1000 * (k : ℝ))⁻¹) ^ 8 < prmA k / 20 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hA := prm_aux_A_ge k hk
  have e : 3 * (k : ℝ) ^ 2 * ((1000 * (k : ℝ))⁻¹) ^ 8 = 3 / (10 ^ 24 * (k : ℝ) ^ 6) := by
    field_simp; ring
  rw [e]
  have h5 : 1 ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk1
  calc 3 / (10 ^ 24 * (k : ℝ) ^ 6) < 1 / (10 ^ 5 * k) / 20 := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have : (k : ℝ) ^ 6 = k ^ 5 * k := by ring
        rw [this]
        nlinarith
    _ ≤ prmA k / 20 := by gcongr

theorem prm_aux_support_e1 (A J r k : ℝ) (hA : 0 < A) (hJ : 0 < J) (hr : 0 < r) (hk : r ^ 2 = k) :
    k * (9 * (2 * (A / (10 ^ 6 * J * r))) ^ 2 / (2 * (A / (10 ^ 4 * J ^ 2)))) = 18 * A / 10 ^ 8 := by
  rw [← hk]
  field_simp
  ring

theorem prm_aux_support_e2 (A k : ℝ) (hA : 0 < A) (hk : 0 < k) :
    2 * (A / (10 ^ 6 * k ^ 10)) * (2 * k / A) = 4 / (10 ^ 6 * k ^ 9) := by
  field_simp
  ring

theorem prm_aux_support_e3 (A J r : ℝ) (hA : 0 < A) (hJ : 0 < J) (hr : 0 < r) :
    (A / (10 ^ 4 * J ^ 2) * J + 3 * (2 * (A / (10 ^ 6 * J * r)))) ^ 2 /
      (2 * (A / (10 ^ 4 * J ^ 2))) = A * (1 / 10 ^ 4 + 6 / (10 ^ 6 * r)) ^ 2 * 10 ^ 4 / 2 := by
  field_simp
  ring

/-- Next-round supporting range (Section B.2, "Why the next round starts supported"). -/
theorem prm_support (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) * (9 * prmPi k ^ 2 / (2 * prmS k)) + 2 * prmGamma k * (2 * k / prmA k) +
      (prmS k * prmJ k + 3 * prmPi k) ^ 2 / (2 * prmS k) ≤ prmA k / 20 := by
  have hk1' : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hA, hA', hJ1, -⟩ := prm_basic k hk1'
  have hAge := prm_aux_A_ge k hk1'
  have hr2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hr1 : 1 ≤ Real.sqrt k := by
    have : (1 : ℝ) ≤ k := by linarith
    simpa using Real.sqrt_le_sqrt this
  have hJ0 : 0 < prmJ k := by linarith
  unfold prmPi prmP prmS prmGamma
  rw [prm_aux_support_e1 _ _ _ _ hA hJ0 (by linarith) hr2, prm_aux_support_e2 _ _ hA hk0,
    prm_aux_support_e3 _ _ _ hA hJ0 (by linarith)]
  have hx : 6 / (10 ^ 6 * Real.sqrt k) ≤ 6 / 10 ^ 6 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  have h3 : prmA k * (1 / 10 ^ 4 + 6 / (10 ^ 6 * Real.sqrt k)) ^ 2 * 10 ^ 4 / 2 ≤
      prmA k * (1 / 10 ^ 4 + 6 / 10 ^ 6) ^ 2 * 10 ^ 4 / 2 := by
    gcongr
  have h8 : (2 : ℝ) ^ 8 ≤ (k : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hk2 8
  have h2 : 4 / (10 ^ 6 * (k : ℝ) ^ 9) ≤ 1 / (10 ^ 5 * k) / 100 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) ^ 9 = k ^ 8 * k := by ring
    rw [this]
    nlinarith
  nlinarith

/-- `2√ξ ≤ k^{-1/50}` for every `k ≥ 1`. -/
theorem prm_xi_decay (k : ℕ) (hk : 1 ≤ k) :
    2 * Real.sqrt (prmXi k) ≤ (k : ℝ) ^ (-(1 : ℝ) / 50) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxi := prm_aux_xi_le k hk
  have hxi0 : 0 ≤ prmXi k := by
    unfold prmXi prmA
    have : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith)
    positivity
  have e : (k : ℝ) ^ (-(1 : ℝ) / 25) = ((k : ℝ) ^ (-(1 : ℝ) / 50)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hw : 0 ≤ (k : ℝ) ^ (-(1 : ℝ) / 50) := by positivity
  have hs := Real.sq_sqrt hxi0
  have hs0 := Real.sqrt_nonneg (prmXi k)
  by_contra h
  rw [not_le] at h
  have := mul_self_lt_mul_self hw h
  nlinarith

/-- Two-step decay `y_{t+1} ≤ ξ (y_t + y_{t-1})` gives `y_t ≤ (2√ξ)^t y_0`. -/
theorem decay_of_two_step (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (y : ℕ → ℝ)
    (hy0 : ∀ t, 0 ≤ y t) (h1 : y 1 ≤ ξ * y 0)
    (h2 : ∀ t, y (t + 2) ≤ ξ * (y (t + 1) + y t)) :
    ∀ t, y t ≤ (2 * Real.sqrt ξ) ^ t * y 0 := by
  have hs := Real.sq_sqrt hξ0
  have hs0 := Real.sqrt_nonneg ξ
  have hs1 : Real.sqrt ξ ≤ 1 := by nlinarith
  set c := 2 * Real.sqrt ξ with hc
  have hc0 : 0 ≤ c := by positivity
  have hξc : ξ ≤ c := by nlinarith
  have hkey : ξ * (c + 1) ≤ c ^ 2 := by nlinarith
  have hyz := hy0 0
  have key : ∀ t, y t ≤ c ^ t * y 0 ∧ y (t + 1) ≤ c ^ (t + 1) * y 0 := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, pow_one]
      nlinarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      calc y (n + 1 + 1) ≤ ξ * (y (n + 1) + y n) := h2 n
        _ ≤ ξ * (c ^ (n + 1) * y 0 + c ^ n * y 0) := by
            gcongr
            · exact ih.2
            · exact ih.1
        _ = c ^ n * y 0 * (ξ * (c + 1)) := by ring
        _ ≤ c ^ n * y 0 * c ^ 2 := by gcongr
        _ = c ^ (n + 1 + 1) * y 0 := by ring
  exact fun t => (key t).1

theorem prm_aux_numRounds (b : ℝ) (hb : 0 < b) : 1 ≤ numRounds b ∧ (numRounds b : ℝ) ≤ 51 * (b + 1) := by
  unfold numRounds
  have hx : 0 < 50 * (b + 1) := by linarith
  refine ⟨Nat.ceil_pos.mpr hx, ?_⟩
  have := Nat.ceil_lt_add_one hx.le
  linarith

/-- Final regret after `⌈50(b+1)⌉` rounds. -/
theorem prm_final_regret (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb : 0 < b) :
    (1 + prmA k / 10) * (2 * Real.sqrt (prmXi k)) ^ numRounds b +
      prmXi k * (2 * Real.sqrt (prmXi k)) ^ (numRounds b - 1) ≤ (k : ℝ) ^ (-b) := by
  have hk1' : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  obtain ⟨hA, hA', -, -, -, -, -, -, -, -, -, hxi0, hxi1⟩ := prm_basic k hk1'
  have hc := prm_xi_decay k hk1'
  obtain ⟨hT1, -⟩ := prm_aux_numRounds b hb
  have hTge : 50 * (b + 1) ≤ (numRounds b : ℝ) := Nat.le_ceil _
  have hw1 : (k : ℝ) ^ (-(1 : ℝ) / 50) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hcsq : (2 * Real.sqrt (prmXi k)) ^ 2 = 4 * prmXi k := by
    rw [mul_pow, Real.sq_sqrt hxi0.le]; norm_num
  set c := 2 * Real.sqrt (prmXi k) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := le_trans hc hw1
  obtain ⟨m, hm⟩ : ∃ m, numRounds b = m + 1 := ⟨numRounds b - 1, by omega⟩
  have e2 : prmXi k * c ^ (numRounds b - 1) ≤ c ^ numRounds b / 4 := by
    rw [hm, Nat.add_sub_cancel]
    have hcm : 0 ≤ c ^ m := pow_nonneg hc0 m
    have : prmXi k * c ^ m = c ^ (m + 1) * c / 4 := by
      rw [show prmXi k = c ^ 2 / 4 by linarith]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 (m + 1))
    linarith
  have hcT : c ^ numRounds b ≤ (k : ℝ) ^ (-b) * (k : ℝ)⁻¹ := by
    calc c ^ numRounds b ≤ ((k : ℝ) ^ (-(1 : ℝ) / 50)) ^ numRounds b :=
          pow_le_pow_left₀ hc0 hc _
      _ = (k : ℝ) ^ (-(1 : ℝ) / 50 * (numRounds b : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
      _ ≤ (k : ℝ) ^ (-b + -1) := by
          apply Real.rpow_le_rpow_of_exponent_le hk1
          linarith
      _ = (k : ℝ) ^ (-b) * (k : ℝ)⁻¹ := by
          rw [Real.rpow_add hk0, Real.rpow_neg_one]
  have hkinv : (k : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hk2
  have hY : 0 < (k : ℝ) ^ (-b) := by positivity
  have hX : 0 ≤ c ^ numRounds b := pow_nonneg hc0 _
  have i1 := mul_le_mul_of_nonneg_left hA' hX
  have i2 := mul_le_mul_of_nonneg_left hkinv hY.le
  nlinarith

/-- First-round gain. -/
theorem prm_gain (k : ℕ) (hk : 1 ≤ k) :
    1 / 2 ≤ 1 - 4 * prmA k - 2 * prmGamma k - 3 * (k : ℝ) ^ 2 * ((1000 * (k : ℝ))⁻¹) ^ 8 := by
  have h1 := prm_init_range k hk
  obtain ⟨hA, hA', -, -, -, -, -, -, -, hG, -⟩ := prm_basic k hk
  linarith

theorem prm_aux_sJ (k : ℕ) (hk : 1 ≤ k) : prmS k * prmJ k ≤ prmA k / 10 ^ 4 := by
  obtain ⟨hA, -, hJ1, -⟩ := prm_basic k hk
  unfold prmS
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hJ1 (mul_nonneg hA.le (by positivity : (0 : ℝ) ≤ prmJ k))]

/-- Prices of the round: entitlement, remaining stack, desired grant, withdrawal fraction. -/
theorem prm_round_prices (k : ℕ) (hk : 1 ≤ k) (g wR q bb : ℝ)
    (hg : 1 - prmP k ≤ g ∧ g ≤ 1 + prmP k)
    (hwR : prmA k * g - 2 * prmP k ≤ wR ∧ wR ≤ prmA k * g)
    (hq : 0 ≤ q ∧ q ≤ prmA k / 20)
    (hbb : 0 ≤ bb ∧ bb ≤ prmS k * prmJ k + 3 * prmPi k) :
    prmA k / 2 ≤ prmA k * g - 2 * prmP k ∧
    0 < g - wR ∧ g - wR ≤ 2 ∧
    0 ≤ ((g - wR) - (1 - 4 * prmA k + q + bb)) / (g - wR) ∧
    ((g - wR) - (1 - 4 * prmA k + q + bb)) / (g - wR) ≤ 7 * prmA k ∧
    7 * prmA k ≤ 1 := by
  obtain ⟨hA, hA', -, -, -, -, hP, hPA, -⟩ := prm_basic k hk
  have hsJ := prm_aux_sJ k hk
  have hPi : prmPi k = 2 * prmP k := rfl
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hw1, hw2⟩ := hwR
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hb1, hb2⟩ := hbb
  rw [hPi] at hb2
  have h1A : 0 ≤ 1 - prmA k := by linarith
  have hPApos := mul_pos hP hA
  have hAg : prmA k * (1 - prmP k) ≤ prmA k * g := mul_le_mul_of_nonneg_left hg1 hA.le
  have h1 : prmA k / 2 ≤ prmA k * g - 2 * prmP k := by nlinarith
  have hlo := mul_le_mul_of_nonneg_right hg1 h1A
  have hhi := mul_le_mul_of_nonneg_right hg2 h1A
  have hρ1 : 1 - prmP k - prmA k ≤ g - wR := by nlinarith
  have hρ2 : g - wR ≤ 1 + 3 * prmP k - prmA k := by nlinarith
  have hρh : 1 / 2 ≤ g - wR := by linarith
  have hAρ := mul_le_mul_of_nonneg_left hρh hA.le
  refine ⟨h1, by linarith, by linarith, ?_, ?_, by linarith⟩
  · apply div_nonneg _ (by linarith)
    linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem numRounds_pos (b : ℝ) (hb : 0 < b) : 1 ≤ numRounds b ∧ (numRounds b : ℝ) ≤ 51 * (b + 1) := by
  exact prm_aux_numRounds b hb

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### D. Constructing the price grid -/

section Grid

variable {n : ℕ} {Buyer : Type}

/-- Lexicographic minimum of two positions. -/
noncomputable def lexMin (p q : ℕ × ℝ) : ℕ × ℝ :=
  open Classical in if RChart.PosLE p q then p else q

/-- Lexicographic minimum of a list of positions (`(0, 0)` for the empty list). -/
noncomputable def posMin : List (ℕ × ℝ) → ℕ × ℝ
  | [] => (0, 0)
  | p :: ps => ps.foldl lexMin p

/-- Normalized values of a recorded chart: row `i` divides by `T i`. -/
noncomputable def nv (T : Buyer → ℝ) (C : RChart Buyer) : Buyer → ℝ :=
  fun i => RChart.rval C i / T i

/-- Normalized value vectors of a list of grid cells (block index, cell). -/
noncomputable def cellVals (T : Buyer → ℝ) (cells : List (ℕ × RChart Buyer)) :
    List (Buyer → ℝ) :=
  cells.map (fun c => nv T c.2)

/-- Every listed row marks its target value `tgt i` on the chart `C`. -/
noncomputable def markAll (rd : Buyer → Fin n) (C : RChart Buyer) (tgt : Buyer → ℝ) :
    List Buyer → RWTree n (List (ℕ × ℝ))
  | [] => .pure []
  | i :: l => (markPos rd i (tgt i) C 0 0).bind fun p =>
      (markAll rd C tgt l).bind fun ps => .pure (p :: ps)

open Classical in
/-- The grid loop (Section B.2, "Constructing the grid"). `done` lists the finished cells with
their block index, `cur` is the rest of block `b`, `rest` the later blocks. Every row with
sufficient value left in the block marks `P u_i / 2` (normalized) from the current start; the
new cell ends at the earliest mark, or at the end of the block if no row marks. -/
noncomputable def gridLoop [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n) (P δ : ℝ)
    (T : Buyer → ℝ) :
    ℕ → List (ℕ × RChart Buyer) → ℕ → RChart Buyer → List (RChart Buyer) →
      RWTree n (List (ℕ × RChart Buyer))
  | 0, done, b, cur, _ => .pure (done ++ [(b, cur)])
  | fuel + 1, done, b, cur, rest =>
      let u := eqU (cellVals T done) δ
      let tgt : Buyer → ℝ := fun i => P * u i / 2 * T i
      let S := allRows.filter (fun i => decide (tgt i ≤ RChart.rval cur i))
      if S = [] then
        match rest with
        | [] => .pure (done ++ [(b, cur)])
        | B :: rest' => gridLoop rd P δ T fuel (done ++ [(b, cur)]) (b + 1) B rest'
      else
        (markAll rd cur tgt S).bind fun ps =>
          (readLeft rd cur (posMin ps).1 (posMin ps).2).bind fun lv =>
            gridLoop rd P δ T fuel
              (done ++ [(b, RChart.splitL cur (posMin ps).1 (posMin ps).2 lv)]) b
              (RChart.splitR cur (posMin ps).1 (posMin ps).2 lv) rest

/-- Bound on the number of mark-stopped cells: `p log((1+δ)/δ) / log(1+P/2)`. -/
noncomputable def gridNm (p : ℕ) (P δ : ℝ) : ℕ :=
  ⌊(p : ℝ) * Real.log ((1 + δ) / δ) / Real.log (1 + P / 2)⌋₊

/-- Build the price grid on the blocks (cells never cross a block boundary). -/
noncomputable def buildGrid [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n) (P δ : ℝ)
    (T : Buyer → ℝ) : List (RChart Buyer) → RWTree n (List (ℕ × RChart Buyer))
  | [] => .pure []
  | B :: rest => gridLoop rd P δ T ((B :: rest).length + gridNm (Fintype.card Buyer) P δ + 1)
      [] 0 B rest

/-- Output guarantees of the grid construction. -/
structure GridOK [Fintype Buyer] [DecidableEq Buyer] (V : Fin n → CakeValuation)
    (rd : Buyer → Fin n) (P δ : ℝ) (T : Buyer → ℝ) (blocks : List (RChart Buyer))
    (cells : List (ℕ × RChart Buyer)) : Prop where
  ok : ∀ c ∈ cells, RChart.OK V rd c.2
  disj : cells.Pairwise (fun c d => Disjoint (RChart.toSet c.2) (RChart.toSet d.2))
  blk_lt : ∀ c ∈ cells, c.1 < blocks.length
  cover : ∀ (b : ℕ) (hb : b < blocks.length),
    RChart.toSet blocks[b] = ⋃ c ∈ cells.filter (fun c => c.1 = b), RChart.toSet c.2
  sum_rval : ∀ i, (cells.map (fun c => RChart.rval c.2 i)).sum =
    (blocks.map (fun B => RChart.rval B i)).sum
  cost : ∀ (j : ℕ) (hj : j < cells.length) (i : Buyer),
    nv T cells[j].2 i ≤ P / 2 * eqU (cellVals T (cells.take j)) δ i


/-! #### Helper lemmas for `spec_buildGrid` -/

lemma grid_posLE_refl (p : ℕ × ℝ) : RChart.PosLE p p := Or.inr ⟨rfl, le_rfl⟩

lemma grid_posLE_trans {p q r : ℕ × ℝ} (h1 : RChart.PosLE p q) (h2 : RChart.PosLE q r) :
    RChart.PosLE p r := by
  unfold RChart.PosLE at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

lemma grid_posLE_total (p q : ℕ × ℝ) : RChart.PosLE p q ∨ RChart.PosLE q p := by
  unfold RChart.PosLE
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

lemma grid_lexMin (p q : ℕ × ℝ) :
    (lexMin p q = p ∨ lexMin p q = q) ∧ RChart.PosLE (lexMin p q) p ∧
      RChart.PosLE (lexMin p q) q := by
  unfold lexMin
  split_ifs with h
  · exact ⟨Or.inl rfl, grid_posLE_refl p, h⟩
  · exact ⟨Or.inr rfl, (grid_posLE_total p q).resolve_left h, grid_posLE_refl q⟩

lemma grid_foldl_lexMin : ∀ (ps : List (ℕ × ℝ)) (p : ℕ × ℝ),
    ps.foldl lexMin p ∈ p :: ps ∧ ∀ q ∈ p :: ps, RChart.PosLE (ps.foldl lexMin p) q
  | [], p => by simp [grid_posLE_refl]
  | r :: ps, p => by
      obtain ⟨h1, h2⟩ := grid_foldl_lexMin ps (lexMin p r)
      obtain ⟨hm, hp, hr⟩ := grid_lexMin p r
      simp only [List.foldl_cons]
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp h1 with h | h
        · rw [h]
          rcases hm with hm | hm <;> rw [hm] <;> simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact grid_posLE_trans (h2 _ List.mem_cons_self) hp
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact grid_posLE_trans (h2 _ List.mem_cons_self) hr
          · exact h2 q (List.mem_cons_of_mem _ hq)

lemma grid_posMin {ps : List (ℕ × ℝ)} (hps : ps ≠ []) :
    posMin ps ∈ ps ∧ ∀ q ∈ ps, RChart.PosLE (posMin ps) q := by
  cases ps with
  | nil => exact absurd rfl hps
  | cons p ps => exact grid_foldl_lexMin ps p

lemma grid_spec_markAll {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    {C : RChart Buyer} (hC : RChart.OK V rd C) (hne : C ≠ []) (tgt : Buyer → ℝ) :
    ∀ l : List Buyer, (∀ i ∈ l, 0 ≤ tgt i ∧ tgt i ≤ RChart.rval C i) →
      Spec V (fun ps : List (ℕ × ℝ) =>
        (∀ p ∈ ps, ∃ i ∈ l, RChart.PosOK C p ∧ posVal V rd C i p = tgt i) ∧
        (∀ i ∈ l, ∃ p ∈ ps, RChart.PosOK C p ∧ posVal V rd C i p = tgt i)) l.length
        (markAll rd C tgt l)
  | [], _ => .pure (by simp)
  | i :: l, hl => by
      have hi := hl i List.mem_cons_self
      have ih := grid_spec_markAll rd hC hne tgt l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      simp only [markAll]
      refine spec_bind_le (q₂ := l.length) (spec_markPos rd i hC hne hi.1 hi.2)
        (fun p hp => spec_bind_le (q₂ := 0) ih (fun ps hps => .pure ?_) (by simp))
        (by simp [add_comm])
      refine ⟨fun r hr => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨i, List.mem_cons_self, hp⟩
        · obtain ⟨j, hj, h⟩ := hps.1 r hr
          exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨p, List.mem_cons_self, hp⟩
        · obtain ⟨r, hr, h⟩ := hps.2 j hj
          exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

lemma grid_toSet_splitL (C : RChart Buyer) (j : ℕ) (x : ℝ) (lv lw : Buyer → ℝ) :
    RChart.toSet (RChart.splitL C j x lv) = RChart.toSet (RChart.splitL C j x lw) := by
  unfold RChart.splitL
  rcases C[j]? with _ | s <;> simp

lemma grid_rval_add {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {L R C : RChart Buyer}
    (hL : RChart.OK V rd L) (hR : RChart.OK V rd R) (hC : RChart.OK V rd C)
    (hLR : Disjoint (RChart.toSet L) (RChart.toSet R))
    (hU : RChart.toSet L ∪ RChart.toSet R = RChart.toSet C) (i : Buyer) :
    RChart.rval L i + RChart.rval R i = RChart.rval C i := by
  rw [← hL.val_eq, ← hR.val_eq, ← hC.val_eq, ← hU,
    (V (rd i)).val_union_disjoint hLR (RChart.measurableSet_toSet R)]

lemma grid_pairwise_split {D E : List (RChart Buyer)} {C L R : RChart Buyer}
    (h : (D ++ C :: E).Pairwise (fun X Y => Disjoint (RChart.toSet X) (RChart.toSet Y)))
    (hL : RChart.toSet L ⊆ RChart.toSet C) (hR : RChart.toSet R ⊆ RChart.toSet C)
    (hLR : Disjoint (RChart.toSet L) (RChart.toSet R)) :
    (D ++ L :: R :: E).Pairwise (fun X Y => Disjoint (RChart.toSet X) (RChart.toSet Y)) := by
  rw [List.pairwise_append] at h ⊢
  obtain ⟨hD, hCE, hDCE⟩ := h
  rw [List.pairwise_cons] at hCE
  obtain ⟨hCE1, hE⟩ := hCE
  refine ⟨hD, ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, fun Y hY => (hCE1 Y hY).mono_left hR, hE⟩
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY
    · exact hLR
    · exact (hCE1 Y hY).mono_left hL
  · intro X hX Y hY
    rcases List.mem_cons.mp hY with rfl | hY
    · exact (hDCE X hX C List.mem_cons_self).mono_right hL
    rcases List.mem_cons.mp hY with rfl | hY
    · exact (hDCE X hX C List.mem_cons_self).mono_right hR
    · exact hDCE X hX Y (List.mem_cons_of_mem _ hY)

lemma grid_list_snoc (done : List (ℕ × RChart Buyer)) (b : ℕ) (X Y : RChart Buyer)
    (rest : List (RChart Buyer)) :
    (done ++ [(b, X)]).map Prod.snd ++ Y :: rest = done.map Prod.snd ++ X :: Y :: rest := by
  simp

lemma grid_cellVals_snoc (T : Buyer → ℝ) (done : List (ℕ × RChart Buyer)) (b : ℕ)
    (X : RChart Buyer) : cellVals T (done ++ [(b, X)]) = cellVals T done ++ [nv T X] := by
  simp [cellVals]

lemma grid_cellVals_nonneg {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {T : Buyer → ℝ}
    (hTpos : ∀ i, 0 < T i) {cells : List (ℕ × RChart Buyer)}
    (hok : ∀ c ∈ cells, RChart.OK V rd c.2) : ∀ c ∈ cellVals T cells, ∀ i, 0 ≤ c i := by
  intro c hc i
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact div_nonneg ((hok d hd).rval_nonneg i) (hTpos i).le

lemma grid_cellVals_sum (T : Buyer → ℝ) (cells : List (ℕ × RChart Buyer)) (i : Buyer) :
    ((cellVals T cells).map (fun c => c i)).sum =
      (cells.map (fun c => RChart.rval c.2 i)).sum / T i := by
  induction cells with
  | nil => simp [cellVals]
  | cons c cells ih =>
      simp only [cellVals, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_div]
      rfl

lemma grid_filter_snoc_ne (done : List (ℕ × RChart Buyer)) (c : ℕ × RChart Buyer) {b' : ℕ}
    (h : c.1 ≠ b') :
    (done ++ [c]).filter (fun d => d.1 = b') = done.filter (fun d => d.1 = b') := by
  simp [List.filter_append, h]

lemma grid_filter_snoc_eq (done : List (ℕ × RChart Buyer)) (c : ℕ × RChart Buyer) {b' : ℕ}
    (h : c.1 = b') :
    (done ++ [c]).filter (fun d => d.1 = b') = done.filter (fun d => d.1 = b') ++ [c] := by
  simp [List.filter_append, h]

lemma grid_biUnion_snoc (l : List (ℕ × RChart Buyer)) (c : ℕ × RChart Buyer) :
    ⋃ d ∈ l ++ [c], RChart.toSet d.2 = (⋃ d ∈ l, RChart.toSet d.2) ∪ RChart.toSet c.2 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, List.mem_append, List.mem_singleton, exists_prop,
    or_and_right, exists_or, exists_eq_left]

lemma grid_cost_snoc [Fintype Buyer] [DecidableEq Buyer] {P δ : ℝ} {T : Buyer → ℝ}
    {done : List (ℕ × RChart Buyer)} (c : ℕ × RChart Buyer)
    (hcost : ∀ (j : ℕ) (hj : j < done.length) (i : Buyer),
      nv T done[j].2 i ≤ P / 2 * eqU (cellVals T (done.take j)) δ i)
    (hc : ∀ i, nv T c.2 i ≤ P / 2 * eqU (cellVals T done) δ i) :
    ∀ (j : ℕ) (hj : j < (done ++ [c]).length) (i : Buyer),
      nv T (done ++ [c])[j].2 i ≤ P / 2 * eqU (cellVals T ((done ++ [c]).take j)) δ i := by
  intro j hj i
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hcost j hlt i
  · rw [List.getElem_concat_length rfl, List.take_left]
    exact hc i

lemma grid_sum_log_le [Fintype Buyer] [DecidableEq Buyer] (cs : List (Buyer → ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hsum : ∀ i, (cs.map (fun c => c i)).sum ≤ 1) :
    ∑ i, Real.log (eqU cs δ i) ≤ Fintype.card Buyer * Real.log (1 + δ) := by
  have h : ∀ i, Real.log (eqU cs δ i) ≤ Real.log (1 + δ) := fun i =>
    Real.log_le_log (eqU_pos cs δ hcs hδ i)
      ((eqU_le_sum cs δ hcs hδ i).trans (by linarith [hsum i]))
  calc ∑ i, Real.log (eqU cs δ i) ≤ ∑ _i : Buyer, Real.log (1 + δ) :=
        Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma grid_m_le [Fintype Buyer] [DecidableEq Buyer] (cs : List (Buyer → ℝ)) {P δ : ℝ}
    (hP : 0 < P) (hδ : 0 < δ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i)
    (hsum : ∀ i, (cs.map (fun c => c i)).sum ≤ 1) {m : ℕ}
    (hpot : (Fintype.card Buyer : ℝ) * Real.log δ + m * Real.log (1 + P / 2) ≤
      ∑ i, Real.log (eqU cs δ i)) :
    m ≤ gridNm (Fintype.card Buyer) P δ := by
  have hup := grid_sum_log_le cs hδ hcs hsum
  have hlogP : 0 < Real.log (1 + P / 2) := Real.log_pos (by linarith)
  have hdiv : Real.log ((1 + δ) / δ) = Real.log (1 + δ) - Real.log δ :=
    Real.log_div (by linarith) hδ.ne'
  unfold gridNm
  apply Nat.le_floor
  rw [le_div_iff₀ hlogP, hdiv]
  nlinarith

lemma grid_pot_snoc [Fintype Buyer] [DecidableEq Buyer] (cs : List (Buyer → ℝ)) (c : Buyer → ℝ)
    {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hc : ∀ i, 0 ≤ c i)
    (i₀ : Buyer) (hi₀ : P / 2 * eqU cs δ i₀ ≤ c i₀) {m : ℕ}
    (hpot : (Fintype.card Buyer : ℝ) * Real.log δ + m * Real.log (1 + P / 2) ≤
      ∑ i, Real.log (eqU cs δ i)) :
    (Fintype.card Buyer : ℝ) * Real.log δ + ((m + 1 : ℕ) : ℝ) * Real.log (1 + P / 2) ≤
      ∑ i, Real.log (eqU (cs ++ [c]) δ i) := by
  have h := sum_log_eqU_snoc cs c δ hcs hc hδ i₀
  have hu := eqU_pos cs δ hcs hδ i₀
  have hle : Real.log (1 + P / 2) ≤ Real.log (1 + c i₀ / eqU cs δ i₀) := by
    apply Real.log_le_log (by linarith)
    have : P / 2 ≤ c i₀ / eqU cs δ i₀ := by rw [le_div_iff₀ hu]; linarith
    linarith
  push_cast
  linarith

/-- Loop invariant of `gridLoop`. -/
structure grid_Inv [Fintype Buyer] [DecidableEq Buyer] (V : Fin n → CakeValuation)
    (rd : Buyer → Fin n) (P δ : ℝ) (T : Buyer → ℝ) (blocks : List (RChart Buyer))
    (done : List (ℕ × RChart Buyer)) (b : ℕ) (cur : RChart Buyer) (rest : List (RChart Buyer))
    (m : ℕ) : Prop where
  ok : ∀ C ∈ done.map Prod.snd ++ cur :: rest, RChart.OK V rd C
  disj : (done.map Prod.snd ++ cur :: rest).Pairwise
    (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D))
  sum : ∀ i, ((done.map Prod.snd ++ cur :: rest).map (fun C => RChart.rval C i)).sum = T i
  blk : b < blocks.length
  rest_eq : rest = blocks.drop (b + 1)
  idx : ∀ c ∈ done, c.1 ≤ b
  cover_lt : ∀ (b' : ℕ) (hb' : b' < blocks.length), b' < b →
    RChart.toSet blocks[b'] = ⋃ c ∈ done.filter (fun c => c.1 = b'), RChart.toSet c.2
  cover_cur : ∀ (hb : b < blocks.length), RChart.toSet blocks[b] =
    (⋃ c ∈ done.filter (fun c => c.1 = b), RChart.toSet c.2) ∪ RChart.toSet cur
  cost : ∀ (j : ℕ) (hj : j < done.length) (i : Buyer),
    nv T done[j].2 i ≤ P / 2 * eqU (cellVals T (done.take j)) δ i
  pot : (Fintype.card Buyer : ℝ) * Real.log δ + m * Real.log (1 + P / 2) ≤
    ∑ i, Real.log (eqU (cellVals T done) δ i)

section GridInv

variable [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
  {P δ : ℝ} {T : Buyer → ℝ} {blocks : List (RChart Buyer)} {done : List (ℕ × RChart Buyer)}
  {b : ℕ} {cur : RChart Buyer} {rest : List (RChart Buyer)} {m : ℕ}

lemma grid_Inv.ok_done (h : grid_Inv V rd P δ T blocks done b cur rest m) :
    ∀ c ∈ done, RChart.OK V rd c.2 :=
  fun c hc => h.ok c.2 (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

lemma grid_Inv.ok_cur (h : grid_Inv V rd P δ T blocks done b cur rest m) : RChart.OK V rd cur :=
  h.ok cur (List.mem_append_right _ List.mem_cons_self)

lemma grid_Inv.sum_le (h : grid_Inv V rd P δ T blocks done b cur rest m) (i : Buyer) :
    (done.map (fun c => RChart.rval c.2 i)).sum + RChart.rval cur i ≤ T i := by
  have hs := h.sum i
  have hr : 0 ≤ (rest.map (fun C => RChart.rval C i)).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
    exact (h.ok C (List.mem_append_right _ (List.mem_cons_of_mem _ hC))).rval_nonneg i)
  have he : ((done.map Prod.snd).map (fun C => RChart.rval C i)) =
      done.map (fun c => RChart.rval c.2 i) := by rw [List.map_map]; rfl
  rw [List.map_append, List.sum_append, he, List.map_cons, List.sum_cons] at hs
  linarith

lemma grid_Inv.cv_le (hTpos : ∀ i, 0 < T i) (h : grid_Inv V rd P δ T blocks done b cur rest m)
    (i : Buyer) : ((cellVals T done).map (fun c => c i)).sum + RChart.rval cur i / T i ≤ 1 := by
  rw [grid_cellVals_sum, ← add_div, div_le_one (hTpos i)]
  exact h.sum_le i

lemma grid_inv_mark (hP : 0 < P) (hδ : 0 < δ) (hTpos : ∀ i, 0 < T i)
    (hinv : grid_Inv V rd P δ T blocks done b cur rest m)
    {L R : RChart Buyer} (hL : RChart.OK V rd L) (hR : RChart.OK V rd R)
    (hLR : Disjoint (RChart.toSet L) (RChart.toSet R))
    (hU : RChart.toSet L ∪ RChart.toSet R = RChart.toSet cur)
    (hcost : ∀ i, nv T L i ≤ P / 2 * eqU (cellVals T done) δ i)
    (i₀ : Buyer) (hi₀ : P / 2 * eqU (cellVals T done) δ i₀ ≤ nv T L i₀) :
    grid_Inv V rd P δ T blocks (done ++ [(b, L)]) b R rest (m + 1) where
  ok := by
    rw [grid_list_snoc]
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hinv.ok C (List.mem_append_left _ hC)
    rcases List.mem_cons.mp hC with rfl | hC
    · exact hL
    rcases List.mem_cons.mp hC with rfl | hC
    · exact hR
    · exact hinv.ok C (List.mem_append_right _ (List.mem_cons_of_mem _ hC))
  disj := by
    rw [grid_list_snoc]
    exact grid_pairwise_split hinv.disj (hU ▸ Set.subset_union_left)
      (hU ▸ Set.subset_union_right) hLR
  sum := by
    intro i
    rw [grid_list_snoc, ← hinv.sum i]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [← grid_rval_add hL hR hinv.ok_cur hLR hU i]
    ring
  blk := hinv.blk
  rest_eq := hinv.rest_eq
  idx := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hinv.idx c hc
    · rw [List.mem_singleton.mp hc]
  cover_lt := by
    intro b' hb' hlt
    rw [grid_filter_snoc_ne _ _ (by simp only; omega)]
    exact hinv.cover_lt b' hb' hlt
  cover_cur := by
    intro hb
    rw [grid_filter_snoc_eq _ _ (b' := b) rfl, grid_biUnion_snoc, hinv.cover_cur hb, ← hU,
      Set.union_assoc]
  cost := grid_cost_snoc (b, L) hinv.cost hcost
  pot := by
    have hcv := grid_cellVals_nonneg hTpos hinv.ok_done
    have hcL : ∀ i, 0 ≤ nv T L i := fun i => div_nonneg (hL.rval_nonneg i) (hTpos i).le
    rw [grid_cellVals_snoc]
    exact grid_pot_snoc (cellVals T done) (nv T L) hP hδ hcv hcL i₀ hi₀ hinv.pot

lemma grid_inv_next (hδ : 0 < δ) (hTpos : ∀ i, 0 < T i) {B : RChart Buyer}
    {rest' : List (RChart Buyer)} (hinv : grid_Inv V rd P δ T blocks done b cur (B :: rest') m)
    (hcost : ∀ i, nv T cur i ≤ P / 2 * eqU (cellVals T done) δ i) :
    grid_Inv V rd P δ T blocks (done ++ [(b, cur)]) (b + 1) B rest' m := by
  have hlen : b + 1 < blocks.length := by
    have := congrArg List.length hinv.rest_eq
    simp only [List.length_cons, List.length_drop] at this
    omega
  have hB : blocks[b + 1] = B := by
    have h := congrArg (fun l => l[0]?) hinv.rest_eq
    simp only [List.getElem?_cons_zero, List.getElem?_drop, add_zero,
      List.getElem?_eq_getElem hlen] at h
    exact (Option.some.inj h).symm
  refine ⟨?_, ?_, ?_, hlen, ?_, ?_, ?_, ?_, grid_cost_snoc (b, cur) hinv.cost hcost, ?_⟩
  · rw [grid_list_snoc]; exact hinv.ok
  · rw [grid_list_snoc]; exact hinv.disj
  · rw [grid_list_snoc]; exact hinv.sum
  · have := congrArg List.tail hinv.rest_eq
    rwa [List.tail_cons, List.tail_drop] at this
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (hinv.idx c hc).trans (Nat.le_succ b)
    · rw [List.mem_singleton.mp hc]; exact Nat.le_succ b
  · intro b' hb' hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
    · rw [grid_filter_snoc_ne _ _ (by simp only; omega)]
      exact hinv.cover_lt b' hb' hlt
    · rw [grid_filter_snoc_eq _ _ (b' := b') rfl, grid_biUnion_snoc]
      exact hinv.cover_cur hb'
  · intro _
    have hnil : (done ++ [(b, cur)]).filter (fun c => c.1 = b + 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      have : c.1 ≤ b := by
        rcases List.mem_append.mp hc with hc | hc
        · exact hinv.idx c hc
        · rw [List.mem_singleton.mp hc]
      simp only [decide_eq_true_eq]
      omega
    rw [hnil, hB]
    simp
  · have hcv := grid_cellVals_nonneg hTpos hinv.ok_done
    have hcur : ∀ i, 0 ≤ nv T cur i := fun i =>
      div_nonneg (hinv.ok_cur.rval_nonneg i) (hTpos i).le
    refine hinv.pot.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [grid_cellVals_snoc]
    exact Real.log_le_log (eqU_pos _ δ hcv hδ i)
      (eqU_mono_append _ [nv T cur] δ hcv (by simpa using hcur) hδ i)

lemma grid_final (hT : ∀ i, T i = (blocks.map (fun B => RChart.rval B i)).sum)
    (hinv : grid_Inv V rd P δ T blocks done b cur [] m)
    (hcost : ∀ i, nv T cur i ≤ P / 2 * eqU (cellVals T done) δ i) :
    GridOK V rd P δ T blocks (done ++ [(b, cur)]) := by
  have hlen : blocks.length = b + 1 := by
    have := congrArg List.length hinv.rest_eq
    simp only [List.length_nil, List.length_drop] at this
    have := hinv.blk
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, grid_cost_snoc (b, cur) hinv.cost hcost⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hinv.ok_done c hc
    · rw [List.mem_singleton.mp hc]; exact hinv.ok_cur
  · have h : ((done ++ [(b, cur)]).map Prod.snd).Pairwise
        (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) := by
      rw [List.map_append]
      exact hinv.disj
    exact (List.pairwise_map (f := Prod.snd)
      (R := fun C D => Disjoint (RChart.toSet C) (RChart.toSet D))).mp h
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have := hinv.idx c hc; omega
    · rw [List.mem_singleton.mp hc]; omega
  · intro b' hb'
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hlen ▸ hb') with hlt | rfl
    · rw [grid_filter_snoc_ne _ _ (by simp only; omega)]
      exact hinv.cover_lt b' hb' hlt
    · rw [grid_filter_snoc_eq _ _ (b' := b') rfl, grid_biUnion_snoc]
      exact hinv.cover_cur hb'
  · intro i
    rw [← hT, ← hinv.sum i]
    simp [Function.comp_def]

lemma grid_mark_step (rd : Buyer → Fin n) (hP : 0 < P) (hδ : 0 < δ) (hTpos : ∀ i, 0 < T i)
    {post : List (ℕ × RChart Buyer) → Prop} {fuel : ℕ}
    (hinv : grid_Inv V rd P δ T blocks done b cur rest m)
    (IH : ∀ (done' : List (ℕ × RChart Buyer)) (cur' : RChart Buyer),
      grid_Inv V rd P δ T blocks done' b cur' rest (m + 1) →
      m + 1 ≤ gridNm (Fintype.card Buyer) P δ →
      Spec V post (2 * Fintype.card Buyer * (gridNm (Fintype.card Buyer) P δ - (m + 1)))
        (gridLoop rd P δ T fuel done' b cur' rest))
    (tgt : Buyer → ℝ) (htgt : ∀ i, tgt i = P * eqU (cellVals T done) δ i / 2 * T i)
    (S : List Buyer) (hSmem : ∀ i, i ∈ S ↔ tgt i ≤ RChart.rval cur i)
    (hSlen : S.length ≤ Fintype.card Buyer) (hS : S ≠ []) :
    Spec V post (2 * Fintype.card Buyer * (gridNm (Fintype.card Buyer) P δ - m))
      ((markAll rd cur tgt S).bind fun ps =>
        (readLeft rd cur (posMin ps).1 (posMin ps).2).bind fun lv =>
          gridLoop rd P δ T fuel
            (done ++ [(b, RChart.splitL cur (posMin ps).1 (posMin ps).2 lv)]) b
            (RChart.splitR cur (posMin ps).1 (posMin ps).2 lv) rest) := by
  have hcv := grid_cellVals_nonneg hTpos hinv.ok_done
  have hupos : ∀ i, 0 < eqU (cellVals T done) δ i := eqU_pos _ δ hcv hδ
  have htpos : ∀ i, 0 < tgt i := fun i => by
    rw [htgt]
    have := hupos i
    have := hTpos i
    positivity
  obtain ⟨i₁, hi₁⟩ := List.exists_mem_of_ne_nil S hS
  have hcur := hinv.ok_cur
  have hne : cur ≠ [] := by
    rintro rfl
    have := (hSmem i₁).mp hi₁
    simp only [RChart.rval_nil] at this
    linarith [htpos i₁]
  -- the budget suffices: `m + 1 ≤ gridNm`, via a hypothetical cell worth `P u_{i₁} / 2` to `i₁`
  have hm : m + 1 ≤ gridNm (Fintype.card Buyer) P δ := by
    let c : Buyer → ℝ := fun i => if i = i₁ then P / 2 * eqU (cellVals T done) δ i₁ else 0
    have hc : ∀ i, 0 ≤ c i := fun i => by
      simp only [c]
      split_ifs
      · have := hupos i₁
        positivity
      · exact le_rfl
    have hpot := grid_pot_snoc _ c hP hδ hcv hc i₁ (by simp [c]) hinv.pot
    refine grid_m_le _ hP hδ ?_ ?_ hpot
    · intro d hd i
      rcases List.mem_append.mp hd with hd | hd
      · exact hcv d hd i
      · rw [List.mem_singleton.mp hd]
        exact hc i
    · intro i
      rw [List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := hinv.cv_le hTpos i
      have h2 : c i ≤ RChart.rval cur i / T i := by
        simp only [c]
        split_ifs with h
        · rw [le_div_iff₀ (hTpos i), h]
          have := (hSmem i₁).mp hi₁
          rw [htgt] at this
          linarith
        · exact div_nonneg (hcur.rval_nonneg i) (hTpos i).le
      linarith
  have hbud : S.length + (Fintype.card Buyer +
      2 * Fintype.card Buyer * (gridNm (Fintype.card Buyer) P δ - (m + 1))) ≤
      2 * Fintype.card Buyer * (gridNm (Fintype.card Buyer) P δ - m) := by
    obtain ⟨k, hk⟩ : ∃ k, gridNm (Fintype.card Buyer) P δ = m + 1 + k :=
      ⟨_, (Nat.add_sub_of_le hm).symm⟩
    rw [hk, show m + 1 + k - m = k + 1 by omega, show m + 1 + k - (m + 1) = k by omega]
    nlinarith
  refine spec_bind_le (grid_spec_markAll rd hcur hne tgt S
    (fun i hi => ⟨(htpos i).le, (hSmem i).mp hi⟩)) (fun ps hps => ?_) hbud
  obtain ⟨hps1, hps2⟩ := hps
  have hps_ne : ps ≠ [] := by
    obtain ⟨p, hp, -⟩ := hps2 i₁ hi₁
    exact List.ne_nil_of_mem hp
  obtain ⟨hmin_mem, hmin_le⟩ := grid_posMin hps_ne
  obtain ⟨i₀, -, hpos_ok, hpos_val⟩ := hps1 _ hmin_mem
  obtain ⟨hj, hax, hxb⟩ := hpos_ok
  refine spec_bind_le (spec_readLeft rd hcur hj hax hxb) (fun lv hlv => ?_) le_rfl
  obtain ⟨hLok, hRok, hLR⟩ := RChart.ok_split cur hcur hj hax hxb hlv
  have hU := RChart.toSet_split cur hj hax hxb lv
  have hLval : ∀ h, RChart.rval (RChart.splitL cur (posMin ps).1 (posMin ps).2 lv) h =
      posVal V rd cur h (posMin ps) := by
    intro h
    rw [← hLok.val_eq h]
    unfold posVal
    rw [grid_toSet_splitL cur _ _ lv (fun _ => 0)]
  refine IH _ _ (grid_inv_mark hP hδ hTpos hinv hLok hRok hLR hU ?_ i₀ ?_) hm
  · intro h
    unfold nv
    rw [div_le_iff₀ (hTpos h)]
    by_cases hh : h ∈ S
    · obtain ⟨p, hp, hpok, hpval⟩ := hps2 h hh
      have hsub := RChart.splitL_mono cur ⟨hj, hax, hxb⟩ hpok (hmin_le p hp) lv (fun _ => 0)
      have h1 := (V (rd h)).val_mono hsub
      rw [hLok.val_eq h] at h1
      unfold posVal at hpval
      rw [hpval, htgt] at h1
      linarith
    · have h1 := (hSmem h).not.mp hh
      push Not at h1
      rw [htgt] at h1
      have h2 := grid_rval_add hLok hRok hcur hLR hU h
      have h3 := hRok.rval_nonneg h
      linarith
  · unfold nv
    rw [le_div_iff₀ (hTpos i₀), hLval i₀, hpos_val, htgt]
    linarith

end GridInv

theorem grid_spec_loop [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation}
    (rd : Buyer → Fin n) {P δ : ℝ} {T : Buyer → ℝ} {blocks : List (RChart Buyer)}
    (hP : 0 < P) (hδ : 0 < δ) (hTpos : ∀ i, 0 < T i)
    (hT : ∀ i, T i = (blocks.map (fun B => RChart.rval B i)).sum) :
    ∀ (fuel : ℕ) (done : List (ℕ × RChart Buyer)) (b : ℕ) (cur : RChart Buyer)
      (rest : List (RChart Buyer)) (m : ℕ), grid_Inv V rd P δ T blocks done b cur rest m →
      rest.length + 1 + (gridNm (Fintype.card Buyer) P δ - m) ≤ fuel →
      Spec V (GridOK V rd P δ T blocks)
        (2 * Fintype.card Buyer * (gridNm (Fintype.card Buyer) P δ - m))
        (gridLoop rd P δ T fuel done b cur rest)
  | 0, _, _, _, _, _, _, hf => absurd hf (by omega)
  | fuel + 1, done, b, cur, rest, m, hinv, hf => by
      simp only [gridLoop]
      split_ifs with hS
      · have hcost : ∀ i, nv T cur i ≤ P / 2 * eqU (cellVals T done) δ i := by
          intro i
          have hi : ¬ (P * eqU (cellVals T done) δ i / 2 * T i ≤ RChart.rval cur i) := by
            intro h
            have hmem : i ∈ List.filter (fun i => decide (P * eqU (cellVals T done) δ i / 2 * T i ≤
                RChart.rval cur i)) allRows :=
              List.mem_filter.mpr ⟨mem_allRows i, decide_eq_true h⟩
            rw [hS] at hmem
            exact List.not_mem_nil hmem
          push Not at hi
          unfold nv
          rw [div_le_iff₀ (hTpos i)]
          linarith
        cases rest with
        | nil => exact .pure (grid_final hT hinv hcost)
        | cons B rest' =>
            exact grid_spec_loop rd hP hδ hTpos hT fuel _ _ _ _ m (grid_inv_next hδ hTpos hinv hcost)
              (by simp only [List.length_cons] at hf; omega)
      · exact grid_mark_step rd hP hδ hTpos hinv
          (fun done' cur' hinv' hm => grid_spec_loop rd hP hδ hTpos hT fuel done' b cur' rest
            (m + 1) hinv' (by omega))
          _ (fun _ => rfl) _ (fun i => by simp [mem_allRows])
          ((List.length_filter_le _ _).trans allRows_length.le) hS

lemma grid_inv_init [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation}
    {rd : Buyer → Fin n} {P δ : ℝ} {T : Buyer → ℝ} (hδ : 0 < δ) {B : RChart Buyer}
    {rest : List (RChart Buyer)} (hblk : ∀ C ∈ B :: rest, RChart.OK V rd C)
    (hdisj : (B :: rest).Pairwise (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)))
    (hT : ∀ i, T i = ((B :: rest).map (fun C => RChart.rval C i)).sum) :
    grid_Inv V rd P δ T (B :: rest) [] 0 B rest 0 where
  ok := by simpa using hblk
  disj := by simpa using hdisj
  sum := fun i => by simpa using (hT i).symm
  blk := by simp
  rest_eq := by simp
  idx := by simp
  cover_lt := fun _ _ h => absurd h (Nat.not_lt_zero _)
  cover_cur := fun _ => by simp
  cost := fun _ hj => absurd hj (Nat.not_lt_zero _)
  pot := by
    simp only [cellVals, List.map_nil, eqU_nil δ hδ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero, le_refl]

theorem spec_buildGrid [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation}
    (rd : Buyer → Fin n) {P δ : ℝ} {T : Buyer → ℝ} {blocks : List (RChart Buyer)}
    (hP : 0 < P) (hδ : 0 < δ) (hblk : ∀ B ∈ blocks, RChart.OK V rd B)
    (hdisj : blocks.Pairwise (fun B B' => Disjoint (RChart.toSet B) (RChart.toSet B')))
    (hT : ∀ i, T i = (blocks.map (fun B => RChart.rval B i)).sum) (hTpos : ∀ i, 0 < T i) :
    Spec V (GridOK V rd P δ T blocks)
      (2 * Fintype.card Buyer * gridNm (Fintype.card Buyer) P δ)
      (buildGrid rd P δ T blocks) := by
  cases blocks with
  | nil =>
      exact .pure ⟨by simp, List.Pairwise.nil, by simp, fun _ hb => absurd hb (Nat.not_lt_zero _),
        fun i => by simp, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons B rest =>
      have h := grid_spec_loop rd hP hδ hTpos hT
        ((B :: rest).length + gridNm (Fintype.card Buyer) P δ + 1) [] 0 B rest 0
        (grid_inv_init hδ hblk hdisj hT) (by simp only [List.length_cons]; omega)
      simpa only [buildGrid, Nat.sub_zero] using h

end Grid

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### I. Rounding a uniform fraction of a stack (moment-preserving rounding) -/

section Rounding

variable {n : ℕ} {Buyer : Type}

/-- Active mass of a cell: `∑_h v_h(c) / nrm_h`. -/
noncomputable def cellMass [Fintype Buyer] (nrm : Buyer → ℝ) (c : RChart Buyer) : ℝ :=
  ∑ h, RChart.rval c h / nrm h

open Classical in
/-- Total weight of the marks lying (lexicographically) at or before position `m`. -/
noncomputable def wBelow (ms : List (Buyer × (ℕ × ℝ))) (wt : Buyer → ℝ) (m : ℕ × ℝ) : ℝ :=
  ((ms.filter (fun x => decide (RChart.PosLE x.2 m))).map (fun x => wt x.1)).sum

open Classical in
/-- Total weight of the marks lying (lexicographically) at or after position `m`. -/
noncomputable def wAbove (ms : List (Buyer × (ℕ × ℝ))) (wt : Buyer → ℝ) (m : ℕ × ℝ) : ℝ :=
  ((ms.filter (fun x => decide (RChart.PosLE m x.2))).map (fun x => wt x.1)).sum

open Classical in
/-- A weighted median of the marks: a mark with at least half the weight at or before it and at
least half the weight at or after it. -/
noncomputable def wMedian (ms : List (Buyer × (ℕ × ℝ))) (wt : Buyer → ℝ) : ℕ × ℝ :=
  if h : ∃ x ∈ ms, (ms.map (fun y => wt y.1)).sum / 2 ≤ wBelow ms wt x.2 ∧
      (ms.map (fun y => wt y.1)).sum / 2 ≤ wAbove ms wt x.2 then h.choose.2 else (0, 0)

/-- Every listed row marks its own target on the chart `C`; the marks are returned with the rows. -/
noncomputable def markPairs (rd : Buyer → Fin n) (C : RChart Buyer) (tgt : Buyer → ℝ) :
    List Buyer → RWTree n (List (Buyer × (ℕ × ℝ)))
  | [] => .pure []
  | i :: l => (markPos rd i (tgt i) C 0 0).bind fun p =>
      (markPairs rd C tgt l).bind fun ps => .pure ((i, p) :: ps)

open Classical in
/-- Bisect a cell: every active reader marks half her value of the cell, and the cell is cut at a
median of the marks weighted by the readers' normalized values of the cell. A cell without
active readers is kept whole. -/
noncomputable def bisectCell [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    (nrm : Buyer → ℝ) (c : RChart Buyer) : RWTree n (List (RChart Buyer)) :=
  if (allRows.filter (fun h => decide (0 < RChart.rval c h))) = [] then .pure [c] else
  (markPairs rd c (fun h => RChart.rval c h / 2)
      (allRows.filter (fun h => decide (0 < RChart.rval c h)))).bind fun ms =>
    (readLeft rd c (wMedian ms (fun h => RChart.rval c h / nrm h)).1
        (wMedian ms (fun h => RChart.rval c h / nrm h)).2).bind fun lv =>
      .pure [RChart.splitL c (wMedian ms (fun h => RChart.rval c h / nrm h)).1
          (wMedian ms (fun h => RChart.rval c h / nrm h)).2 lv,
        RChart.splitR c (wMedian ms (fun h => RChart.rval c h / nrm h)).1
          (wMedian ms (fun h => RChart.rval c h / nrm h)).2 lv]

open Classical in
/-- One level: bisect every cell with a fractional weight; children inherit the weight. -/
noncomputable def roundLevel [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    (nrm : Buyer → ℝ) : List (RChart Buyer × ℝ) → RWTree n (List (RChart Buyer × ℝ))
  | [] => .pure []
  | (c, w) :: rest =>
      (if 0 < w ∧ w < 1 then (bisectCell rd nrm c).bind (fun ch => .pure (ch.map (fun d => (d, w))))
       else .pure [(c, w)]).bind fun l₁ =>
        (roundLevel rd nrm rest).bind fun l₂ => .pure (l₁ ++ l₂)

open Classical in
/-- Move to a vertex of the moment polytope: same moments `∑ w_c v_h(c)` in every row, integral
weights kept, at most `card Buyer` fractional weights (`exists_vertex_weights`). -/
noncomputable def vertexStep [Fintype Buyer] (ps : List (RChart Buyer × ℝ)) :
    List (RChart Buyer × ℝ) :=
  if h : ∃ w' : Fin ps.length → ℝ, (∀ c, 0 ≤ w' c ∧ w' c ≤ 1) ∧
      (∀ i : Buyer, ∑ c : Fin ps.length, w' c * RChart.rval ps[c].1 i =
        ∑ c : Fin ps.length, ps[c].2 * RChart.rval ps[c].1 i) ∧
      (∀ c : Fin ps.length, (ps[c].2 = 0 ∨ ps[c].2 = 1) → w' c = ps[c].2) ∧
      (Finset.univ.filter (fun c => 0 < w' c ∧ w' c < 1)).card ≤ Fintype.card Buyer
  then List.ofFn (fun c : Fin ps.length => (ps[c].1, h.choose c)) else ps

/-- `L` levels of vertex steps and bisections, followed by a last vertex step. -/
noncomputable def roundLoop [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    (nrm : Buyer → ℝ) : ℕ → List (RChart Buyer × ℝ) → RWTree n (List (RChart Buyer × ℝ))
  | 0, ps => .pure (vertexStep ps)
  | L + 1, ps => (roundLevel rd nrm (vertexStep ps)).bind (roundLoop rd nrm L)

open Classical in
/-- Withdraw a uniform fraction `lam` of a stack of cells: returns the withdrawn part (cells of
final weight one) and the kept part. -/
noncomputable def roundStack [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    (nrm : Buyer → ℝ) (L : ℕ) (lam : ℝ) (cells : List (RChart Buyer)) :
    RWTree n (RChart Buyer × RChart Buyer) :=
  (roundLoop rd nrm L (cells.map (fun c => (c, lam)))).bind fun ps =>
    .pure (RChart.join ((ps.filter (fun p => decide (p.2 = 1))).map Prod.fst),
      RChart.join ((ps.filter (fun p => decide (p.2 ≠ 1))).map Prod.fst))


/-! ### Helpers -/

lemma rnd_sum_filter_add {α : Type} (l : List α) (P : α → Bool) (f : α → ℝ) :
    ((l.filter P).map f).sum + ((l.filter (fun x => !P x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hP : P a <;> simp [hP] <;> linarith

lemma rnd_sum_filter_mono {α : Type} (l : List α) (P Q : α → Bool) (f : α → ℝ)
    (hPQ : ∀ x ∈ l, P x = true → Q x = true) (hf : ∀ x ∈ l, 0 ≤ f x) :
    ((l.filter P).map f).sum ≤ ((l.filter Q).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun x hx => hPQ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      have ha := hf a List.mem_cons_self
      cases hP : P a <;> cases hQ : Q a <;> simp [hP, hQ] <;> try linarith
      exact absurd (hPQ a List.mem_cons_self hP) (by simp [hQ])

lemma rnd_sum_filter_of_zero {α : Type} (l : List α) (P : α → Bool) (f : α → ℝ)
    (hf : ∀ x ∈ l, P x = false → f x = 0) :
    ((l.filter P).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      cases hP : P a <;> simp [hP, ih', hf a List.mem_cons_self]

lemma rnd_sum_nonneg {α : Type} (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg (by simpa using hf)

lemma rnd_sum_le_sub {α : Type} (l : List α) (P : α → Bool) (g f : α → ℝ)
    (hg : ∀ x ∈ l, g x ≤ f x - if P x = true then f x / 2 else 0) :
    (l.map g).sum ≤ (l.map f).sum - ((l.filter P).map f).sum / 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      have ha := hg a List.mem_cons_self
      cases hP : P a <;> simp [hP] at ha ⊢ <;> linarith

lemma rnd_posLE_iff (p q : ℕ × ℝ) : RChart.PosLE p q ↔ toLex p ≤ toLex q := by
  rw [Prod.Lex.toLex_le_toLex]; rfl

/-- A weighted median exists for a nonempty list of marks with nonnegative weights. -/
lemma rnd_wMedian_exists (ms : List (Buyer × (ℕ × ℝ))) (wt : Buyer → ℝ) (hne : ms ≠ [])
    (hw : ∀ x ∈ ms, 0 ≤ wt x.1) :
    ∃ x ∈ ms, (ms.map (fun y => wt y.1)).sum / 2 ≤ wBelow ms wt x.2 ∧
      (ms.map (fun y => wt y.1)).sum / 2 ≤ wAbove ms wt x.2 := by
  classical
  set W := (ms.map (fun y => wt y.1)).sum with hW
  have hW0 : 0 ≤ W := rnd_sum_nonneg _ _ hw
  have hmsne : ms.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ms hne
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨xM, hxM, hxMmax⟩ := Finset.exists_max_image ms.toFinset (fun x => toLex x.2) hmsne
  rw [List.mem_toFinset] at hxM
  have hbelowM : wBelow ms wt xM.2 = W := by
    unfold wBelow
    rw [List.filter_eq_self.mpr]
    intro a ha
    have := hxMmax a (List.mem_toFinset.mpr ha)
    simpa [rnd_posLE_iff] using this
  set S := ms.toFinset.filter (fun x => W / 2 ≤ wBelow ms wt x.2) with hS
  have hSne : S.Nonempty := ⟨xM, by simp [hS, hxM, hbelowM]; linarith⟩
  obtain ⟨xm, hxmS, hxmmin⟩ := Finset.exists_min_image S (fun x => toLex x.2) hSne
  simp only [hS, Finset.mem_filter, List.mem_toFinset] at hxmS
  refine ⟨xm, hxmS.1, hxmS.2, ?_⟩
  -- the marks strictly before `xm` weigh at most `W / 2`
  have hsplit := rnd_sum_filter_add ms (fun x => decide (RChart.PosLE xm.2 x.2))
    (fun y => wt y.1)
  have habove : wAbove ms wt xm.2 =
      ((ms.filter (fun x => decide (RChart.PosLE xm.2 x.2))).map (fun y => wt y.1)).sum := by
    unfold wAbove; congr
  rw [habove]
  by_contra hcon
  push Not at hcon
  set T := ms.filter (fun x => !decide (RChart.PosLE xm.2 x.2)) with hT
  have hTsum : W / 2 < (T.map (fun y => wt y.1)).sum := by
    rw [← hW] at hsplit; linarith
  have hTne : T.toFinset.Nonempty := by
    by_cases h : T = []
    · rw [h] at hTsum; simp at hTsum; linarith
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil T h
      exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨y0, hy0, hy0max⟩ := Finset.exists_max_image T.toFinset (fun x => toLex x.2) hTne
  rw [List.mem_toFinset, hT, List.mem_filter] at hy0
  have hy0lt : ¬ RChart.PosLE xm.2 y0.2 := by simpa using hy0.2
  have hle : (T.map (fun y => wt y.1)).sum ≤ wBelow ms wt y0.2 := by
    unfold wBelow
    rw [hT]
    refine rnd_sum_filter_mono ms _ _ _ (fun x hx hPx => ?_) hw
    have hxT : x ∈ T := by rw [hT, List.mem_filter]; exact ⟨hx, hPx⟩
    have := hy0max x (List.mem_toFinset.mpr hxT)
    simpa [rnd_posLE_iff] using this
  have hy0S : y0 ∈ S := by
    simp only [hS, Finset.mem_filter, List.mem_toFinset]
    exact ⟨hy0.1, by linarith⟩
  have := hxmmin y0 hy0S
  exact hy0lt ((rnd_posLE_iff _ _).mpr this)

lemma rnd_wMedian_spec (ms : List (Buyer × (ℕ × ℝ))) (wt : Buyer → ℝ) (hne : ms ≠ [])
    (hw : ∀ x ∈ ms, 0 ≤ wt x.1) :
    ∃ x ∈ ms, wMedian ms wt = x.2 ∧
      (ms.map (fun y => wt y.1)).sum / 2 ≤ wBelow ms wt x.2 ∧
      (ms.map (fun y => wt y.1)).sum / 2 ≤ wAbove ms wt x.2 := by
  have hex := rnd_wMedian_exists ms wt hne hw
  unfold wMedian
  rw [dite_eq_left hex]
  exact ⟨hex.choose, hex.choose_spec.1, rfl, hex.choose_spec.2⟩

section Bisect

variable {V : Fin n → CakeValuation}

lemma rnd_spec_markPairs (rd : Buyer → Fin n) {C : RChart Buyer} (hC : RChart.OK V rd C)
    (hne : C ≠ []) (tgt : Buyer → ℝ) :
    ∀ l : List Buyer, (∀ i ∈ l, 0 ≤ tgt i ∧ tgt i ≤ RChart.rval C i) →
      Spec V (fun ms : List (Buyer × (ℕ × ℝ)) => ms.map Prod.fst = l ∧
          ∀ x ∈ ms, RChart.PosOK C x.2 ∧ posVal V rd C x.1 x.2 = tgt x.1)
        l.length (markPairs rd C tgt l)
  | [], _ => .pure ⟨rfl, by simp⟩
  | i :: l, hl => by
      have hi := hl i List.mem_cons_self
      have ih := rnd_spec_markPairs rd hC hne tgt l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      refine spec_bind_le (q₂ := l.length) (spec_markPos rd i hC hne hi.1 hi.2)
        (fun p hp => spec_bind_le (q₂ := 0) ih (fun ms hms => .pure ?_) (by simp))
        (by simp [add_comm])
      refine ⟨by simp [hms.1], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact hms.2 x hx

lemma rnd_toSet_splitL (C : RChart Buyer) (j : ℕ) (x : ℝ) (lv lw : Buyer → ℝ) :
    RChart.toSet (RChart.splitL C j x lv) = RChart.toSet (RChart.splitL C j x lw) := by
  rcases h : C[j]? with _ | s <;> simp [RChart.splitL, h]

lemma rnd_posVal_mono (rd : Buyer → Fin n) {C : RChart Buyer} (i : Buyer) {p q : ℕ × ℝ}
    (hp : RChart.PosOK C p) (hq : RChart.PosOK C q) (hpq : RChart.PosLE p q) :
    posVal V rd C i p ≤ posVal V rd C i q :=
  (V (rd i)).val_mono (RChart.splitL_mono C hp hq hpq _ _)

lemma rnd_rval_splitL_eq {rd : Buyer → Fin n} {C : RChart Buyer} (hC : RChart.OK V rd C) {j : ℕ}
    (hj : j < C.length) {x : ℝ} (hax : C[j].seg.a ≤ x) (hxb : x ≤ C[j].seg.b)
    {lv : Buyer → ℝ} (hlv : ∀ i, lv i = (V (rd i)).val (Icc C[j].seg.a x)) (i : Buyer) :
    RChart.rval (RChart.splitL C j x lv) i = posVal V rd C i (j, x) := by
  have hok := (RChart.ok_split C hC hj hax hxb hlv).1
  rw [← hok.val_eq i]
  unfold posVal
  rw [rnd_toSet_splitL C j x lv (fun _ => 0)]

lemma rnd_cellMass_eq [Fintype Buyer] (nrm : Buyer → ℝ) (c e : RChart Buyer)
    (ms : List (Buyer × (ℕ × ℝ)))
    (hms : ms.map Prod.fst = allRows.filter (fun h => decide (0 < RChart.rval c h)))
    (he : ∀ h, ¬ 0 < RChart.rval c h → RChart.rval e h = 0) :
    cellMass nrm e = (ms.map (fun y => RChart.rval e y.1 / nrm y.1)).sum := by
  unfold cellMass
  rw [← Finset.sum_map_toList,
    ← rnd_sum_filter_of_zero _ (fun h => decide (0 < RChart.rval c h))]
  · change ((allRows.filter _).map _).sum = _
    rw [← hms, List.map_map]
    rfl
  · intro h _ hP
    have : ¬ 0 < RChart.rval c h := by simpa using hP
    simp [he h this]

lemma rnd_mass_child [Fintype Buyer] (nrm : Buyer → ℝ) (hnrm : ∀ h, 0 < nrm h)
    (c d : RChart Buyer)
    (ms : List (Buyer × (ℕ × ℝ)))
    (hms : ms.map Prod.fst = allRows.filter (fun h => decide (0 < RChart.rval c h)))
    (hc0 : ∀ h, 0 ≤ RChart.rval c h) (hd0 : ∀ h, 0 ≤ RChart.rval d h)
    (hdc : ∀ h, RChart.rval d h ≤ RChart.rval c h) (P : Buyer × (ℕ × ℝ) → Bool)
    (hP : ∀ x ∈ ms, P x = true → RChart.rval d x.1 ≤ RChart.rval c x.1 / 2)
    (hW : (ms.map (fun y => RChart.rval c y.1 / nrm y.1)).sum / 2 ≤
      ((ms.filter P).map (fun y => RChart.rval c y.1 / nrm y.1)).sum) :
    cellMass nrm d ≤ 3 / 4 * cellMass nrm c := by
  have hczero : ∀ h, ¬ 0 < RChart.rval c h → RChart.rval c h = 0 :=
    fun h hh => le_antisymm (not_lt.mp hh) (hc0 h)
  rw [rnd_cellMass_eq nrm c d ms hms (fun h hh => le_antisymm ((hdc h).trans (hczero h hh).le)
    (hd0 h)), rnd_cellMass_eq nrm c c ms hms hczero]
  have := rnd_sum_le_sub ms P (fun y => RChart.rval d y.1 / nrm y.1)
    (fun y => RChart.rval c y.1 / nrm y.1) (fun x hx => ?_)
  · linarith
  · have hn := hnrm x.1
    by_cases hPx : P x = true
    · simp only [hPx, ite_true]
      have := hP x hx hPx
      rw [div_le_iff₀ hn]
      have : RChart.rval c x.1 / nrm x.1 / 2 * nrm x.1 = RChart.rval c x.1 / 2 := by
        field_simp
      nlinarith
    · simp only [hPx, ite_false, Bool.false_eq_true, sub_zero]
      exact div_le_div_of_nonneg_right (hdc x.1) hn.le

end Bisect

section BisectSpec

variable {V : Fin n → CakeValuation}

/-- Specification of `bisectCell`. -/
lemma rnd_spec_bisectCell [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    {nrm : Buyer → ℝ} (hnrm : ∀ h, 0 < nrm h) {c : RChart Buyer} (hc : RChart.OK V rd c) :
    Spec V (fun out : List (RChart Buyer) => (∀ d ∈ out, RChart.OK V rd d) ∧
        out.Pairwise (fun d e => Disjoint (RChart.toSet d) (RChart.toSet e)) ∧
        (⋃ d ∈ out, RChart.toSet d) = RChart.toSet c ∧
        (∀ h, (out.map (fun d => RChart.rval d h)).sum = RChart.rval c h) ∧
        ∀ d ∈ out, cellMass nrm d ≤ 3 / 4 * cellMass nrm c)
      (2 * Fintype.card Buyer) (bisectCell rd nrm c) := by
  classical
  unfold bisectCell
  split_ifs with hA
  · have h0 : ∀ h, RChart.rval c h = 0 := by
      intro h
      have := List.filter_eq_nil_iff.mp hA h (mem_allRows h)
      exact le_antisymm (by simpa using this) (hc.rval_nonneg h)
    refine .pure ⟨by simp [hc], by simp, by simp, by simp, ?_⟩
    intro d hd
    rw [List.mem_singleton.mp hd]
    have : cellMass nrm c = 0 := by simp [cellMass, h0]
    rw [this]; norm_num
  · set A := allRows.filter (fun h => decide (0 < RChart.rval c h)) with hAdef
    have hcne : c ≠ [] := by
      obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil A hA
      have hpos : 0 < RChart.rval c h := by simpa [hAdef] using (List.mem_filter.mp hh).2
      rintro rfl
      simp at hpos
    have hAlen : A.length ≤ Fintype.card Buyer := by
      rw [← allRows_length (Buyer := Buyer)]; exact List.length_filter_le _ _
    refine spec_bind_le (q₂ := Fintype.card Buyer)
      (rnd_spec_markPairs rd hc hcne (fun h => RChart.rval c h / 2) A (fun i _ =>
        ⟨div_nonneg (hc.rval_nonneg i) (by norm_num), by linarith [hc.rval_nonneg i]⟩))
      (fun ms hms => ?_) (by omega)
    obtain ⟨hmsA, hmsP⟩ := hms
    have hmsne : ms ≠ [] := by
      rintro rfl; exact hA (by simpa using hmsA.symm)
    obtain ⟨x0, hx0, hmed, hbel, habo⟩ := rnd_wMedian_spec ms (fun h => RChart.rval c h / nrm h)
      hmsne (fun x _ => div_nonneg (hc.rval_nonneg x.1) (hnrm x.1).le)
    rw [hmed]
    obtain ⟨hj, hax, hxb⟩ := (hmsP x0 hx0).1
    refine spec_bind_le (q₂ := 0) (spec_readLeft rd hc hj hax hxb) (fun lv hlv => .pure ?_)
      (by omega)
    obtain ⟨hL, hR, hLR⟩ := RChart.ok_split c hc hj hax hxb hlv
    set Lc := RChart.splitL c x0.2.1 x0.2.2 lv with hLc
    set Rc := RChart.splitR c x0.2.1 x0.2.2 lv with hRc
    have hsum : ∀ h, RChart.rval Lc h + RChart.rval Rc h = RChart.rval c h := by
      intro h
      rw [hLc, hRc, RChart.rval_splitL c hj, RChart.rval_splitR c hj]
      conv_rhs => rw [RChart.decomp c hj]
      simp only [RChart.rval_append, RChart.rval_cons]
      ring
    have hLpos : ∀ h, RChart.rval Lc h = posVal V rd c h x0.2 :=
      fun h => rnd_rval_splitL_eq hc hj hax hxb hlv h
    have hc0 := hc.rval_nonneg
    have hL0 := hL.rval_nonneg
    have hR0 := hR.rval_nonneg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hL
      · exact hR
    · simpa using hLR
    · simpa using RChart.toSet_split c hj hax hxb lv
    · intro h; simpa using hsum h
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · refine rnd_mass_child nrm hnrm c Lc ms hmsA hc0 hL0
          (fun h => by linarith [hsum h, hR0 h]) (fun x => decide (RChart.PosLE x0.2 x.2))
          (fun x hx hPx => ?_) habo
        have hPx' : RChart.PosLE x0.2 x.2 := by simpa using hPx
        rw [hLpos, ← (hmsP x hx).2]
        exact rnd_posVal_mono rd x.1 (hmsP x0 hx0).1 (hmsP x hx).1 hPx'
      · refine rnd_mass_child nrm hnrm c Rc ms hmsA hc0 hR0
          (fun h => by linarith [hsum h, hL0 h]) (fun x => decide (RChart.PosLE x.2 x0.2))
          (fun x hx hPx => ?_) hbel
        have hPx' : RChart.PosLE x.2 x0.2 := by simpa using hPx
        have h1 := rnd_posVal_mono (V := V) rd x.1 (hmsP x hx).1 (hmsP x0 hx0).1 hPx'
        rw [(hmsP x hx).2, ← hLpos] at h1
        linarith [hsum x.1]

end BisectSpec

section Level

variable {V : Fin n → CakeValuation}

/-- Invariant of the rounding: correct, pairwise disjoint charts covering `U`, weights in
`[0, 1]`, moments `M`, and every fractional entry of active mass at most `B`. -/
structure rnd_Inv [Fintype Buyer] (V : Fin n → CakeValuation) (rd : Buyer → Fin n)
    (nrm : Buyer → ℝ) (U : Set ℝ) (M : Buyer → ℝ) (B : ℝ)
    (ps : List (RChart Buyer × ℝ)) : Prop where
  ok : ∀ C ∈ ps.map Prod.fst, RChart.OK V rd C
  disj : (ps.map Prod.fst).Pairwise (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D))
  union : (⋃ C ∈ ps.map Prod.fst, RChart.toSet C) = U
  wt : ∀ p ∈ ps, 0 ≤ p.2 ∧ p.2 ≤ 1
  mom : ∀ h, (ps.map (fun p => p.2 * RChart.rval p.1 h)).sum = M h
  mass : ∀ p ∈ ps, 0 < p.2 → p.2 < 1 → cellMass nrm p.1 ≤ B

lemma rnd_biUnion_append (A B : List (RChart Buyer)) :
    (⋃ C ∈ A ++ B, RChart.toSet C) =
      (⋃ C ∈ A, RChart.toSet C) ∪ ⋃ C ∈ B, RChart.toSet C := by
  simp [Set.iUnion_or, Set.iUnion_union_distrib]

lemma rnd_Inv.tail [Fintype Buyer] {rd : Buyer → Fin n} {nrm : Buyer → ℝ} {U : Set ℝ}
    {M : Buyer → ℝ} {B : ℝ} {c : RChart Buyer} {w : ℝ} {rest : List (RChart Buyer × ℝ)}
    (hI : rnd_Inv V rd nrm U M B ((c, w) :: rest)) :
    rnd_Inv V rd nrm (⋃ C ∈ rest.map Prod.fst, RChart.toSet C)
      (fun h => (rest.map (fun p => p.2 * RChart.rval p.1 h)).sum) B rest where
  ok C hC := hI.ok C (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hC)
  disj := (List.pairwise_cons.mp (by simpa using hI.disj)).2
  union := rfl
  wt p hp := hI.wt p (List.mem_cons_of_mem _ hp)
  mom _ := rfl
  mass p hp := hI.mass p (List.mem_cons_of_mem _ hp)

/-- Replacing the head cell by a list of children with the same weight keeps the invariant. -/
lemma rnd_Inv.combine [Fintype Buyer] {rd : Buyer → Fin n} {nrm : Buyer → ℝ} {U : Set ℝ}
    {M : Buyer → ℝ} {B B' : ℝ} {c : RChart Buyer} {w : ℝ}
    {rest : List (RChart Buyer × ℝ)}
    (hI : rnd_Inv V rd nrm U M B ((c, w) :: rest)) (ch : List (RChart Buyer))
    (hok : ∀ d ∈ ch, RChart.OK V rd d)
    (hdisj : ch.Pairwise (fun d e => Disjoint (RChart.toSet d) (RChart.toSet e)))
    (hunion : (⋃ d ∈ ch, RChart.toSet d) = RChart.toSet c)
    (hval : ∀ h, (ch.map (fun d => RChart.rval d h)).sum = RChart.rval c h)
    (hmass : 0 < w → w < 1 → ∀ d ∈ ch, cellMass nrm d ≤ B')
    {l₂ : List (RChart Buyer × ℝ)}
    (h₂ : rnd_Inv V rd nrm (⋃ C ∈ rest.map Prod.fst, RChart.toSet C)
      (fun h => (rest.map (fun p => p.2 * RChart.rval p.1 h)).sum) B' l₂) :
    rnd_Inv V rd nrm U M B' (ch.map (fun d => (d, w)) ++ l₂) := by
  have hfst : (ch.map (fun d => (d, w)) ++ l₂).map Prod.fst = ch ++ l₂.map Prod.fst := by
    simp [List.map_append, List.map_map, Function.comp_def]
  have hdc : (c :: rest.map Prod.fst).Pairwise
      (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) := by simpa using hI.disj
  have hcU : Disjoint (RChart.toSet c) (⋃ C ∈ rest.map Prod.fst, RChart.toSet C) := by
    rw [Set.disjoint_iUnion₂_right]
    exact (List.pairwise_cons.mp hdc).1
  have hw := hI.wt (c, w) List.mem_cons_self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfst]
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hok C hC
    · exact h₂.ok C hC
  · rw [hfst, List.pairwise_append]
    refine ⟨hdisj, h₂.disj, fun a ha b hb => ?_⟩
    have ha' : RChart.toSet a ⊆ RChart.toSet c := by
      rw [← hunion]; exact Set.subset_iUnion₂ (s := fun C (_ : C ∈ ch) => RChart.toSet C) a ha
    have hb' : RChart.toSet b ⊆ ⋃ C ∈ rest.map Prod.fst, RChart.toSet C := by
      rw [← h₂.union]
      exact Set.subset_iUnion₂ (s := fun C (_ : C ∈ l₂.map Prod.fst) => RChart.toSet C) b hb
    exact (hcU.mono ha' hb')
  · rw [hfst, rnd_biUnion_append, hunion, h₂.union, ← hI.union]
    simp
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
      exact hw
    · exact h₂.wt p hp
  · intro h
    rw [← hI.mom h, List.map_append, List.sum_append, h₂.mom h, List.map_map]
    have : ((fun p : RChart Buyer × ℝ => p.2 * RChart.rval p.1 h) ∘ fun d => (d, w)) =
        fun d => w * RChart.rval d h := rfl
    rw [this, List.sum_map_mul_left, hval h]
    simp
  · intro p hp hp0 hp1
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      exact hmass hp0 hp1 d hd
    · exact h₂.mass p hp hp0 hp1

/-- Specification of one level of bisections. -/
theorem rnd_spec_roundLevel [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    {nrm : Buyer → ℝ} (hnrm : ∀ h, 0 < nrm h) (B : ℝ) :
    ∀ (ps : List (RChart Buyer × ℝ)) (U : Set ℝ) (M : Buyer → ℝ),
      rnd_Inv V rd nrm U M B ps →
      Spec V (rnd_Inv V rd nrm U M (3 / 4 * B))
        (2 * Fintype.card Buyer * ps.countP (fun p => decide (0 < p.2 ∧ p.2 < 1)))
        (roundLevel rd nrm ps)
  | [], U, M, hI => .pure
      ⟨by simp, by simp, by simpa using hI.union, by simp, fun h => by simpa using hI.mom h,
        by simp⟩
  | (c, w) :: rest, U, M, hI => by
      have ih := rnd_spec_roundLevel rd hnrm B rest _ _ hI.tail
      have hc : RChart.OK V rd c := hI.ok c (by simp)
      simp only [roundLevel]
      by_cases hf : 0 < w ∧ w < 1
      · rw [ite_eq_left hf]
        refine spec_bind_le (q₂ := 2 * Fintype.card Buyer *
            rest.countP (fun p => decide (0 < p.2 ∧ p.2 < 1)))
          (spec_bind_le (q₂ := 0) (rnd_spec_bisectCell (V := V) rd hnrm hc)
            (postB := fun l₁ => ∃ ch : List (RChart Buyer), l₁ = ch.map (fun d => (d, w)) ∧
              ((∀ d ∈ ch, RChart.OK V rd d) ∧
                ch.Pairwise (fun d e => Disjoint (RChart.toSet d) (RChart.toSet e)) ∧
                (⋃ d ∈ ch, RChart.toSet d) = RChart.toSet c ∧
                (∀ h, (ch.map (fun d => RChart.rval d h)).sum = RChart.rval c h) ∧
                ∀ d ∈ ch, cellMass nrm d ≤ 3 / 4 * cellMass nrm c))
            (fun ch hch => .pure ⟨ch, rfl, hch⟩) le_rfl)
          (fun l₁ hl₁ => spec_bind_le (q₂ := 0) ih (fun l₂ hl₂ => .pure ?_) (by simp)) ?_
        · obtain ⟨ch, rfl, hok, hdisj, hunion, hval, hmass⟩ := hl₁
          exact hI.combine ch hok hdisj hunion hval
            (fun _ _ d hd => (hmass d hd).trans (by
              have := hI.mass (c, w) List.mem_cons_self hf.1 hf.2
              linarith)) hl₂
        · have hd : decide (0 < (c, w).2 ∧ (c, w).2 < 1) = true := by simp [hf.1, hf.2]
          rw [List.countP_cons, hd, ite_eq_left rfl]
          exact Nat.le_of_eq (by ring)
      · rw [ite_eq_right hf]
        refine spec_bind_le (q₂ := 2 * Fintype.card Buyer *
            rest.countP (fun p => decide (0 < p.2 ∧ p.2 < 1)))
          (.pure rfl : Spec V (fun l₁ => l₁ = [(c, w)]) 0 (.pure [(c, w)]))
          (fun l₁ hl₁ => spec_bind_le (q₂ := 0) ih (fun l₂ hl₂ => .pure ?_) (by simp)) ?_
        · subst hl₁
          exact hI.combine [c] (by simp [hc]) (by simp) (by simp) (by simp)
            (fun h0 h1 => absurd ⟨h0, h1⟩ hf) hl₂
        · simp [hf]

end Level

section Loop

variable {V : Fin n → CakeValuation}

/-- A vertex step keeps the invariant and leaves at most `card Buyer` fractional entries. -/
lemma rnd_vertexStep [Fintype Buyer] {rd : Buyer → Fin n} {nrm : Buyer → ℝ} {U : Set ℝ}
    {M : Buyer → ℝ} {B : ℝ} {ps : List (RChart Buyer × ℝ)}
    (hI : rnd_Inv V rd nrm U M B ps) :
    rnd_Inv V rd nrm U M B (vertexStep ps) ∧
      (vertexStep ps).countP (fun p => decide (0 < p.2 ∧ p.2 < 1)) ≤ Fintype.card Buyer := by
  classical
  have hex : ∃ w' : Fin ps.length → ℝ, (∀ c, 0 ≤ w' c ∧ w' c ≤ 1) ∧
      (∀ i : Buyer, ∑ c : Fin ps.length, w' c * RChart.rval ps[c].1 i =
        ∑ c : Fin ps.length, ps[c].2 * RChart.rval ps[c].1 i) ∧
      (∀ c : Fin ps.length, (ps[c].2 = 0 ∨ ps[c].2 = 1) → w' c = ps[c].2) ∧
      (Finset.univ.filter (fun c => 0 < w' c ∧ w' c < 1)).card ≤ Fintype.card Buyer := by
    obtain ⟨w', h1, h2, h3, h4⟩ := exists_vertex_weights
      (fun c : Fin ps.length => fun h => RChart.rval ps[c].1 h) (fun c => ps[c].2)
      (fun c => hI.wt _ (List.getElem_mem _))
    exact ⟨w', h1, h2, h3, by convert h4⟩
  unfold vertexStep
  rw [dite_eq_left hex]
  obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
  set w' := hex.choose
  have hfst : (List.ofFn fun c : Fin ps.length => (ps[c].1, w' c)).map Prod.fst =
      ps.map Prod.fst := by
    rw [List.map_ofFn]
    exact List.ofFn_getElem_eq_map ps Prod.fst
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hfst]; exact hI.ok
  · rw [hfst]; exact hI.disj
  · rw [hfst]; exact hI.union
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact h1 i
  · intro h
    rw [← hI.mom h, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_fun_getElem]
    exact h2 h
  · intro p hp hp0 hp1
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hw := hI.wt _ (List.getElem_mem i.2)
    have hfr : 0 < ps[i].2 ∧ ps[i].2 < 1 := by
      by_contra hcon
      have h01 : ps[i].2 = 0 ∨ ps[i].2 = 1 := by
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (le_antisymm (not_lt.mp h) hw.1)
        · exact Or.inr (le_antisymm hw.2 (not_lt.mp h))
      have := h3 i h01
      simp only at hp0 hp1
      rcases h01 with h | h <;> linarith
    exact hI.mass ps[i] (List.getElem_mem i.2) hfr.1 hfr.2
  · rw [List.countP_ofFn]
    convert h4 using 2
    ext i
    simp

/-- Specification of the rounding loop. -/
theorem rnd_spec_roundLoop [Fintype Buyer] [DecidableEq Buyer] (rd : Buyer → Fin n)
    {nrm : Buyer → ℝ} (hnrm : ∀ h, 0 < nrm h) :
    ∀ (L : ℕ) (ps : List (RChart Buyer × ℝ)) (U : Set ℝ) (M : Buyer → ℝ) (B : ℝ),
      rnd_Inv V rd nrm U M B ps →
      Spec V (fun out => rnd_Inv V rd nrm U M (B * (3 / 4) ^ L) out ∧
          out.countP (fun p => decide (0 < p.2 ∧ p.2 < 1)) ≤ Fintype.card Buyer)
        (2 * Fintype.card Buyer * Fintype.card Buyer * L) (roundLoop rd nrm L ps)
  | 0, ps, U, M, B, hI => .pure (by simpa using rnd_vertexStep hI)
  | L + 1, ps, U, M, B, hI => by
      obtain ⟨hV, hVc⟩ := rnd_vertexStep hI
      refine spec_bind_le (q₂ := 2 * Fintype.card Buyer * Fintype.card Buyer * L)
        ((rnd_spec_roundLevel rd hnrm B (vertexStep ps) U M hV).mono_budget
          (Nat.mul_le_mul_left _ hVc))
        (fun out hout => (rnd_spec_roundLoop rd hnrm L out U M (3 / 4 * B) hout).mono_post
          (fun x hx => ⟨?_, hx.2⟩)) (Nat.le_of_eq (by ring))
      have : B * (3 / 4) ^ (L + 1) = 3 / 4 * B * (3 / 4) ^ L := by ring
      rw [this]; exact hx.1

end Loop

section Final

lemma rnd_round_err (ps : List (RChart Buyer × ℝ)) (f : RChart Buyer → ℝ) (K : ℝ)
    (hw : ∀ p ∈ ps, 0 ≤ p.2 ∧ p.2 ≤ 1) (hf : ∀ p ∈ ps, 0 ≤ f p.1)
    (hK : ∀ p ∈ ps, 0 < p.2 → p.2 < 1 → f p.1 ≤ K) :
    0 ≤ (ps.map (fun p => p.2 * f p.1)).sum -
        ((ps.filter (fun p => decide (p.2 = 1))).map (fun p => f p.1)).sum ∧
      (ps.map (fun p => p.2 * f p.1)).sum -
        ((ps.filter (fun p => decide (p.2 = 1))).map (fun p => f p.1)).sum ≤
      (ps.countP (fun p => decide (0 < p.2 ∧ p.2 < 1)) : ℝ) * K := by
  induction ps with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun p hp => hf p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp))
      have hwa := hw a List.mem_cons_self
      have hfa := hf a List.mem_cons_self
      by_cases h1 : a.2 = 1
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, decide_true, ite_true,
          List.countP_cons, lt_irrefl, and_false, decide_false, Bool.false_eq_true, ite_false,
          add_zero, one_mul]
        constructor <;> linarith
      · by_cases h0 : a.2 = 0
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, h0, zero_ne_one,
            decide_false, Bool.false_eq_true, ite_false, List.countP_cons, lt_irrefl, false_and,
            add_zero, zero_mul, zero_add]
          exact ih'
        · have hfr : 0 < a.2 ∧ a.2 < 1 :=
            ⟨lt_of_le_of_ne hwa.1 (Ne.symm h0), lt_of_le_of_ne hwa.2 h1⟩
          have hKa := hK a List.mem_cons_self hfr.1 hfr.2
          have hd : decide (0 < a.2 ∧ a.2 < 1) = true := by simp [hfr.1, hfr.2]
          simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, decide_false,
            Bool.false_eq_true, ite_false, List.countP_cons, hd, ite_true]
          push_cast
          have : a.2 * f a.1 ≤ f a.1 := by nlinarith
          constructor <;> nlinarith

lemma rnd_rval_le_mass [Fintype Buyer] {nrm : Buyer → ℝ} (hnrm : ∀ h, 0 < nrm h)
    (C : RChart Buyer) (hC0 : ∀ h, 0 ≤ RChart.rval C h) (h : Buyer) :
    RChart.rval C h ≤ nrm h * cellMass nrm C := by
  have hle : RChart.rval C h / nrm h ≤ cellMass nrm C :=
    Finset.single_le_sum (f := fun h => RChart.rval C h / nrm h)
      (fun i _ => div_nonneg (hC0 i) (hnrm i).le) (Finset.mem_univ h)
  rw [div_le_iff₀ (hnrm h)] at hle
  linarith

end Final

/-- Self-contained uniform-fraction stack rounding (Section B.2 via Lemma A.5): after `L` levels
the withdrawn part is within `nrm_h · card · m₀ · (3/4)^L` of the fraction `lam` of the stack in
every row `h`, using at most `2 · card² · L` queries. -/
theorem spec_roundStack [Fintype Buyer] [DecidableEq Buyer] {V : Fin n → CakeValuation}
    (rd : Buyer → Fin n) {nrm : Buyer → ℝ} (L : ℕ) {lam m₀ : ℝ} {cells : List (RChart Buyer)}
    (hok : ∀ c ∈ cells, RChart.OK V rd c)
    (hdisj : cells.Pairwise (fun c d => Disjoint (RChart.toSet c) (RChart.toSet d)))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hnrm : ∀ h, 0 < nrm h)
    (hm₀ : 0 ≤ m₀) (hmass : ∀ c ∈ cells, cellMass nrm c ≤ m₀) :
    Spec V (fun out : RChart Buyer × RChart Buyer =>
        RChart.OK V rd out.1 ∧ RChart.OK V rd out.2 ∧
        Disjoint (RChart.toSet out.1) (RChart.toSet out.2) ∧
        RChart.toSet out.1 ∪ RChart.toSet out.2 = ⋃ c ∈ cells, RChart.toSet c ∧
        ∀ h, |RChart.rval out.1 h - lam * (cells.map (fun c => RChart.rval c h)).sum| ≤
          nrm h * Fintype.card Buyer * m₀ * (3 / 4) ^ L)
      (2 * Fintype.card Buyer * Fintype.card Buyer * L) (roundStack rd nrm L lam cells) := by
  unfold roundStack
  set ps0 := cells.map (fun c => (c, lam)) with hps0
  have hfst0 : ps0.map Prod.fst = cells := by simp [hps0, Function.comp_def]
  have hI0 : rnd_Inv V rd nrm (⋃ c ∈ cells, RChart.toSet c)
      (fun h => lam * (cells.map (fun c => RChart.rval c h)).sum) m₀ ps0 := by
    refine ⟨by rw [hfst0]; exact hok, by rw [hfst0]; exact hdisj, by rw [hfst0], ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨hlam0, hlam1⟩
    · intro h
      simp only [hps0, List.map_map]
      exact List.sum_map_mul_left _ _ _
    · intro p hp _ _
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact hmass c hc
  refine spec_bind_le (q₂ := 0) (rnd_spec_roundLoop rd hnrm L ps0 _ _ m₀ hI0)
    (fun ps hps => .pure ?_) (by simp)
  obtain ⟨hI, hcnt⟩ := hps
  set P : RChart Buyer × ℝ → Bool := fun p => decide (p.2 = 1) with hP
  have hfilt2 : ps.filter (fun p => decide (p.2 ≠ 1)) = ps.filter (fun p => !P p) :=
    List.filter_congr (fun x _ => by simp [hP])
  have hperm : ((ps.filter P).map Prod.fst ++ (ps.filter (fun p => !P p)).map Prod.fst).Perm
      (ps.map Prod.fst) := by
    rw [← List.map_append]; exact (List.filter_append_perm P ps).map _
  have hpw := (hperm.pairwise_iff (fun h => Disjoint.symm h)).mpr hI.disj
  rw [List.pairwise_append] at hpw
  obtain ⟨hpw1, hpw2, hpw12⟩ := hpw
  have hok1 : ∀ C ∈ (ps.filter P).map Prod.fst, RChart.OK V rd C :=
    fun C hC => hI.ok C (hperm.subset (List.mem_append_left _ hC))
  have hok2 : ∀ C ∈ (ps.filter (fun p => !P p)).map Prod.fst, RChart.OK V rd C :=
    fun C hC => hI.ok C (hperm.subset (List.mem_append_right _ hC))
  simp only
  rw [hfilt2]
  refine ⟨RChart.ok_join hok1 hpw1, RChart.ok_join hok2 hpw2, ?_, ?_, fun h => ?_⟩
  · rw [RChart.toSet_join, RChart.toSet_join, Set.disjoint_iUnion₂_left]
    intro C hC
    rw [Set.disjoint_iUnion₂_right]
    intro D hD
    exact hpw12 C hC D hD
  · rw [RChart.toSet_join, RChart.toSet_join, ← rnd_biUnion_append, ← hI.union]
    ext x
    simp only [Set.mem_iUnion, exists_prop, hperm.mem_iff]
  · rw [RChart.rval_join, List.map_map]
    have hM := hI.mom h
    have hK0 : 0 ≤ nrm h * (m₀ * (3 / 4) ^ L) :=
      mul_nonneg (hnrm h).le (mul_nonneg hm₀ (by positivity))
    have herr := rnd_round_err ps (fun C => RChart.rval C h) (nrm h * (m₀ * (3 / 4) ^ L))
      hI.wt (fun p hp => (hI.ok p.1 (List.mem_map_of_mem hp)).rval_nonneg h)
      (fun p hp h0 h1 => (rnd_rval_le_mass hnrm p.1
        (hI.ok p.1 (List.mem_map_of_mem hp)).rval_nonneg h).trans
        (mul_le_mul_of_nonneg_left (hI.mass p hp h0 h1) (hnrm h).le))
    rw [hM] at herr
    have hc : (ps.countP (fun p => decide (0 < p.2 ∧ p.2 < 1)) : ℝ) ≤ Fintype.card Buyer := by
      exact_mod_cast hcnt
    have h3 := mul_le_mul_of_nonneg_right hc hK0
    rw [abs_le]
    change -_ ≤ ((ps.filter P).map (fun p => RChart.rval p.1 h)).sum - _ ∧
      ((ps.filter P).map (fun p => RChart.rval p.1 h)).sum - _ ≤ _
    constructor <;> nlinarith [herr.1, herr.2]

end Rounding

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### J. One round, the rounds, and the final allocation (definitions) -/

section ProtocolDefs

variable {n : ℕ} {Buyer Title : Type}

/-! #### Windows on lists of priced cells -/

/-- Prices of a list of priced cells, as a function on positions. -/
def lPr (l : List (RChart Buyer × ℝ)) : Fin l.length → ℝ := fun c => l[c].2

/-- Total price of a list of priced cells. -/
def lTot (l : List (RChart Buyer × ℝ)) : ℝ := (l.map Prod.snd).sum

open Classical in
/-- The whole cells of a stack inside the circular window of length `lam · (total price)` at
offset `x`. -/
noncomputable def winSel (l : List (RChart Buyer × ℝ)) (lam x : ℝ) : List (RChart Buyer × ℝ) :=
  ((List.finRange l.length).filter
    (fun c => decide (c ∈ circWindow (lPr l) (lam * lTot l) x))).map (fun c => l[c])

open Classical in
/-- The cells of a stack outside that window. -/
noncomputable def winRest (l : List (RChart Buyer × ℝ)) (lam x : ℝ) : List (RChart Buyer × ℝ) :=
  ((List.finRange l.length).filter
    (fun c => decide (c ∉ circWindow (lPr l) (lam * lTot l) x))).map (fun c => l[c])

/-- Charts of a list of priced cells, joined. -/
def lChart (l : List (RChart Buyer × ℝ)) : RChart Buyer := RChart.join (l.map Prod.fst)

/-- Offsets are good: price window bounds and the row-value bound `12 z log(2k)` (normalized). -/
def CircOK {ι Row : Type} [Fintype ι] [Fintype Row] (L : ι → List (RChart Buyer × ℝ))
    (val : Row → RChart Buyer → ℝ) (lam : ι → ℝ) (P z : ℝ) (k : ℕ) (x : ι → ℝ) : Prop :=
  (∀ i, lam i * lTot (L i) - 2 * P ≤ lTot (winSel (L i) (lam i) (x i)) ∧
        lTot (winSel (L i) (lam i) (x i)) ≤ lam i * lTot (L i)) ∧
  (∀ h, ∑ i, ((winSel (L i) (lam i) (x i)).map (fun c => val h c.1)).sum ≤
        12 * z * Real.log (2 * k))

open Classical in
/-- A choice of good offsets (exists by `exists_circular_withdrawal`). -/
noncomputable def circPick {ι Row : Type} [Fintype ι] [Fintype Row]
    (L : ι → List (RChart Buyer × ℝ)) (val : Row → RChart Buyer → ℝ) (lam : ι → ℝ) (P z : ℝ)
    (k : ℕ) : ι → ℝ :=
  if h : ∃ x, CircOK L val lam P z k x then h.choose else fun _ => 0

/-! #### Protocol state and derived quantities -/

/-- State between rounds: accumulated grants, the grid on the current bank `B_t` (cells with
block indices), the normalizers `T_h = v_h(B_t)`, the reserve `L_{t-1}`, and the matching. -/
structure PState (Buyer Title : Type) where
  grants : Title → RChart Buyer
  cells : List (ℕ × RChart Buyer)
  T : Buyer → ℝ
  Lprev : RChart Buyer
  M : Buyer ≃ Title

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]

/-- Normalized cell values of the current grid. -/
noncomputable def stCs (st : PState Buyer Title) : List (Buyer → ℝ) := cellVals st.T st.cells

/-- Grid utilities in original units: `u_h = (normalized utility) · v_h(B_t)`. -/
noncomputable def stU (k : ℕ) (st : PState Buyer Title) : Buyer → ℝ :=
  fun h => eqU (stCs st) (prmDelta k) h * st.T h

/-- Current score table in grid-utility units. -/
noncomputable def stTable (A : Buyer → Title → ℝ) (k : ℕ) (st : PState Buyer Title) :
    Buyer → Title → ℝ :=
  fun h l => (A h l + RChart.rval (st.grants l) h) / stU k st h

/-- Supporting subsidies used by the protocol (minimal ones for the current matching). -/
noncomputable def stQ (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) : Title → ℝ :=
  G.minSubsidy (stTable A k st) st.M

/-- Price of grid cell number `j` (zero beyond the end). -/
noncomputable def priceAt (k : ℕ) (st : PState Buyer Title) (j : ℕ) : ℝ :=
  if h : j < (stCs st).length then eqPrice (stCs st) (prmDelta k) ⟨j, h⟩ else 0

/-- Owner of grid cell number `j` (Lemma I.3 at `Δ = P/2`). -/
noncomputable def ownerAt (k : ℕ) (st : PState Buyer Title) (d : Buyer) (j : ℕ) : Buyer :=
  if h : j < (stCs st).length then gridOwner (stCs st) (prmDelta k) (prmP k / 2) d ⟨j, h⟩ else d

/-- The real stack `Z_i` of buyer `i`: her cells in grid order, with their prices. -/
noncomputable def stack (k : ℕ) (st : PState Buyer Title) (d : Buyer) (i : Buyer) :
    List (RChart Buyer × ℝ) :=
  ((List.range st.cells.length).filter (fun j => decide (ownerAt k st d j = i))).map
    (fun j => ((st.cells.getD j (0, [])).2, priceAt k st j))

open Classical in
/-- An optimal perfect matching of `G` for table `S` (or `M₀` if there is none). -/
noncomputable def optMatch (G : BipOpenGraph Buyer Title) (S : Buyer → Title → ℝ)
    (M₀ : Buyer ≃ Title) : Buyer ≃ Title :=
  if h : G.perfectMatchings.Nonempty then (G.exists_max_matching h S).choose else M₀

/-- Number of bisection levels in the uniform-fraction rounding: `k² (3/4)^L ≤ γ`. -/
noncomputable def roundLevels (k : ℕ) : ℕ :=
  ⌈Real.log ((k : ℝ) ^ 2 / prmGamma k) / Real.log (4 / 3)⌉₊

/-- Round the uniform fractions of the flagged stacks, one stack after another. -/
noncomputable def roundAll (rd : Buyer → Fin n) (nrm : Buyer → ℝ) (Lr : ℕ) (flag : Buyer → Prop)
    [DecidablePred flag] (lam : Buyer → ℝ) (cl : Buyer → List (RChart Buyer)) :
    List Buyer → RWTree n (Buyer → RChart Buyer × RChart Buyer)
  | [] => .pure (fun _ => ([], []))
  | i :: l =>
      (if flag i then roundStack rd nrm Lr (lam i) (cl i) else .pure ([], [])).bind fun o =>
        (roundAll rd nrm Lr flag lam cl l).bind fun g => .pure (Function.update g i o)

/-- Grid utilities of a new grid in original units. -/
noncomputable def gridU (k : ℕ) (T : Buyer → ℝ) (cells : List (ℕ × RChart Buyer)) : Buyer → ℝ :=
  fun h => eqU (cellVals T cells) (prmDelta k) h * T h

/-- The data of one round that depends only on the state (no queries). -/
structure RoundPre (Buyer : Type) where
  /-- stacks -/
  Z : Buyer → List (RChart Buyer × ℝ)
  /-- entitlements `R ∩ Z_i` -/
  R : Buyer → List (RChart Buyer × ℝ)
  /-- remaining stacks -/
  Zr : Buyer → List (RChart Buyer × ℝ)
  /-- blocks of the next grid -/
  blocks : List (RChart Buyer)
  /-- normalizers of the next grid -/
  T' : Buyer → ℝ

/-- First part of a round: stacks, the withdrawal `R` of fraction `a`, the next blocks. -/
noncomputable def roundPre (k : ℕ) (st : PState Buyer Title) (d : Buyer) : RoundPre Buyer :=
  let Z := stack k st d
  let xR := circPick Z (fun h c => nv st.T c h) (fun _ => prmA k) (prmP k) (prmA k) k
  let R := fun i => winSel (Z i) (prmA k) (xR i)
  let blocks := (allRows.map (fun i => lChart (R i))) ++ [st.Lprev]
  { Z := Z, R := R, Zr := fun i => winRest (Z i) (prmA k) (xR i), blocks := blocks,
    T' := fun h => (blocks.map (fun B => RChart.rval B h)).sum }

/-- `b_i = s r_i` if `r_i ≤ J`, else `sJ + 3π`. -/
noncomputable def bShift (k : ℕ) (r : ℝ) : ℝ :=
  if r ≤ prmJ k then prmS k * r else prmS k * prmJ k + 3 * prmPi k

/-- The withdrawal fraction leaving the desired price `1 - 4a + q + b` on a remaining stack. -/
noncomputable def lamOf (k : ℕ) (ρ q bb : ℝ) : ℝ := (ρ - (1 - 4 * prmA k + q + bb)) / ρ

/-- `r_i = u_i / u_i^*`, old over new grid utilities. -/
noncomputable def rR (k : ℕ) (st : PState Buyer Title) (d : Buyer)
    (newCells : List (ℕ × RChart Buyer)) (i : Buyer) : ℝ :=
  stU k st i / gridU k (roundPre k st d).T' newCells i

/-- The withdrawal fraction for the remaining stack of `i`. -/
noncomputable def rLam (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer)) (i : Buyer) : ℝ :=
  lamOf k (lTot ((roundPre k st d).Zr i)) (stQ G A k st (st.M i)) (bShift k (rR k st d newCells i))

/-- Whole-cell withdrawal fractions (zero for the stacks rounded uniformly). -/
noncomputable def rLamW (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer)) (i : Buyer) : ℝ :=
  if rR k st d newCells i ≤ prmJ k then rLam G A k st d newCells i else 0

/-- Offsets of the whole-cell withdrawal from the remaining stacks. -/
noncomputable def rXL (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer)) : Buyer → ℝ :=
  circPick (roundPre k st d).Zr (fun h c => nv st.T c h) (rLamW G A k st d newCells) (prmP k)
    (7 * prmA k) k

/-- The uniform-fraction roundings of the stacks with `r_i > J`. -/
noncomputable def rRound (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (st : PState Buyer Title) (d : Buyer)
    (newCells : List (ℕ × RChart Buyer)) : RWTree n (Buyer → RChart Buyer × RChart Buyer) :=
  roundAll rd (stU k st) (roundLevels k) (fun i => prmJ k < rR k st d newCells i)
    (rLam G A k st d newCells) (fun i => ((roundPre k st d).Zr i).map Prod.fst) allRows

/-- The part of the remaining stack of `i` withdrawn into `L_t`. -/
noncomputable def rWd (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer))
    (rnd : Buyer → RChart Buyer × RChart Buyer) (i : Buyer) : RChart Buyer :=
  if prmJ k < rR k st d newCells i then (rnd i).1
  else lChart (winSel ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
    (rXL G A k st d newCells i))

/-- The grant of this round to the title `M(i)`. -/
noncomputable def rGr (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer))
    (rnd : Buyer → RChart Buyer × RChart Buyer) (i : Buyer) : RChart Buyer :=
  if prmJ k < rR k st d newCells i then (rnd i).2
  else lChart (winRest ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
    (rXL G A k st d newCells i))

/-- The state after the round, before re-matching. -/
noncomputable def rMid (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer))
    (rnd : Buyer → RChart Buyer × RChart Buyer) : PState Buyer Title :=
  { grants := fun l => st.grants l ++ rGr G A k st d newCells rnd (st.M.symm l),
    cells := newCells, T := (roundPre k st d).T',
    Lprev := RChart.join (allRows.map (rWd G A k st d newCells rnd)), M := st.M }

/-- The state after the round: an optimal matching for the new table. -/
noncomputable def rNext (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer))
    (rnd : Buyer → RChart Buyer × RChart Buyer) : PState Buyer Title :=
  { rMid G A k st d newCells rnd with
    M := optMatch G (stTable A k (rMid G A k st d newCells rnd)) st.M }

/-- One round (Section B.2, "One round"). -/
noncomputable def roundStep (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (d : Buyer) (st : PState Buyer Title) :
    RWTree n (PState Buyer Title) :=
  (buildGrid rd (prmP k) (prmDelta k) (roundPre k st d).T' (roundPre k st d).blocks).bind
    fun newCells => (rRound rd G A k st d newCells).bind fun rnd =>
      .pure (rNext G A k st d newCells rnd)

/-- Iterate rounds. -/
noncomputable def runRounds (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (d : Buyer) :
    ℕ → PState Buyer Title → RWTree n (PState Buyer Title)
  | 0, st => .pure st
  | t + 1, st => (roundStep rd G A k d st).bind (runRounds rd G A k d t)

/-- The state after the first grid: no grants, the first grid, the matching re-optimized in the
first grid-utility units. -/
noncomputable def firstState (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (bank : RChart Buyer) (M : Buyer ≃ Title) (cells : List (ℕ × RChart Buyer)) :
    PState Buyer Title :=
  let st₀ : PState Buyer Title :=
    { grants := fun _ => [], cells := cells, T := fun h => RChart.rval bank h, Lprev := [], M := M }
  { st₀ with M := optMatch G (stTable A k st₀) M }

/-- Give the whole remaining bank to the title assigned to `d`, keeping the matching. -/
noncomputable def finalize (st : PState Buyer Title) (d : Buyer) :
    (Title → RChart Buyer) × (Buyer ≃ Title) :=
  (fun l => if l = st.M d then
      st.grants l ++ RChart.join (st.cells.map Prod.snd) ++ st.Lprev else st.grants l, st.M)

/-- Everything after the first grid. -/
noncomputable def afterFirstGrid (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ) (bank : RChart Buyer) (M : Buyer ≃ Title)
    (d : Buyer) (cells : List (ℕ × RChart Buyer)) :
    RWTree n ((Title → RChart Buyer) × (Buyer ≃ Title)) :=
  (runRounds rd G A k d (numRounds b) (firstState G A k bank M cells)).bind fun st =>
    .pure (finalize st d)

/-- The protocol of Lemma B.1. -/
noncomputable def accurateAllocation (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ) (bank : RChart Buyer) (M : Buyer ≃ Title) :
    RWTree n ((Title → RChart Buyer) × (Buyer ≃ Title)) :=
  match (allRows : List Buyer) with
  | [] => .pure (fun _ => [], M)
  | [_] => .pure (fun _ => bank, M)
  | d :: _ :: _ =>
      (buildGrid rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank]).bind
        (afterFirstGrid rd G A k b bank M d)

end ProtocolDefs

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### J. Invariants, budgets and postconditions -/

section Inv

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

/-- All pieces of the state: the grants of all titles, the grid cells, and the reserve. -/
noncomputable def stPieces (st : PState Buyer Title) : List (RChart Buyer) :=
  (allRows : List Title).map st.grants ++ st.cells.map Prod.snd ++ [st.Lprev]

/-- Invariant at the start of round `t` (Section B.2, "One round" and "Why the next round starts
supported"): the pieces partition the bank, the cells form a price grid on `B_t` with
normalizers `T_h = v_h(B_t)`, the matching is optimal in grid units with minimal supporting
subsidies at most `a/20`, and `v_h(B_t) ≤ (2√ξ)^t v_h(V)`, `2√ξ · v_h(L_{t-1}) ≤ ξ (2√ξ)^t v_h(V)`. -/
structure RoundInv (V : Fin n → CakeValuation) (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (t : ℕ) (st : PState Buyer Title) : Prop where
  ok : ∀ C ∈ stPieces st, RChart.OK V rd C
  disj : (stPieces st).Pairwise (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D))
  cover : (⋃ C ∈ stPieces st, RChart.toSet C) = RChart.toSet bank
  T_eq : ∀ h, st.T h = (st.cells.map (fun c => RChart.rval c.2 h)).sum
  T_pos : ∀ h, 0 < st.T h
  cost : ∀ (j : ℕ) (hj : j < st.cells.length) (i : Buyer),
    nv st.T st.cells[j].2 i ≤ prmP k / 2 * eqU (cellVals st.T (st.cells.take j)) (prmDelta k) i
  pm : G.IsPerfectMatching st.M
  opt : ∀ M' : Buyer ≃ Title, G.IsPerfectMatching M' →
    BipOpenGraph.matchingScore (stTable A k st) M' ≤
      BipOpenGraph.matchingScore (stTable A k st) st.M
  subsidy : ∀ l, stQ G A k st l ≤ prmA k / 20
  decayT : ∀ h, st.T h ≤ (2 * Real.sqrt (prmXi k)) ^ t * (V (rd h)).val (RChart.toSet bank)
  decayL : ∀ h, 2 * Real.sqrt (prmXi k) * RChart.rval st.Lprev h ≤
    prmXi k * (2 * Real.sqrt (prmXi k)) ^ t * (V (rd h)).val (RChart.toSet bank)

/-- Query budget of one round: the next grid plus at most `2k/(aJ)` uniform-fraction roundings. -/
noncomputable def roundBudget (k : ℕ) : ℕ :=
  2 * k * gridNm k (prmP k) (prmDelta k) +
    ⌊2 * (k : ℝ) / (prmA k * prmJ k)⌋₊ * (2 * k * k * roundLevels k)

/-- Query budget of Lemma B.1: the first grid and `⌈50(b+1)⌉` rounds. -/
noncomputable def b1Budget (k : ℕ) (b : ℝ) : ℕ :=
  2 * k * gridNm k (prmP k) (prmDelta k) + numRounds b * roundBudget k

/-- The score table in the first grid-utility units (no grants yet). -/
noncomputable def firstTable (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (M : Buyer ≃ Title) (cells : List (ℕ × RChart Buyer)) : Buyer → Title → ℝ :=
  stTable A k (PState.mk (fun _ => []) cells (fun h => RChart.rval bank h) [] M)

/-- Accuracy conclusion of Lemma B.1: the grants are bundles partitioning the bank (when there
is a buyer), the output matching is an open matching, and every open shortfall is at most
`k^{-b} v_i(V)`. -/
def AccPost (V : Fin n → CakeValuation) (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ) (bank : RChart Buyer)
    (out : (Title → RChart Buyer) × (Buyer ≃ Title)) : Prop :=
  (∀ l, RChart.OK V rd (out.1 l) ∧ IsCakeBundle (RChart.toSet (out.1 l))) ∧
  (Pairwise fun l l' => Disjoint (RChart.toSet (out.1 l)) (RChart.toSet (out.1 l'))) ∧
  (Nonempty Buyer → (⋃ l, RChart.toSet (out.1 l)) = RChart.toSet bank) ∧
  G.IsPerfectMatching out.2 ∧
  (∀ i l, (i, l) ∈ G.edges →
    A i l + (V (rd i)).val (RChart.toSet (out.1 l)) ≤
      A i (out.2 i) + (V (rd i)).val (RChart.toSet (out.1 (out.2 i))) +
        (k : ℝ) ^ (-b) * (V (rd i)).val (RChart.toSet bank))

/-- Full conclusion of Lemma B.1: accuracy, and every final holder gains at least
`v_i(V)/(2k) − k^{-b} v_i(V)` over her initially assigned value. -/
def B1Post (V : Fin n → CakeValuation) (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ) (bank : RChart Buyer) (M : Buyer ≃ Title)
    (out : (Title → RChart Buyer) × (Buyer ≃ Title)) : Prop :=
  AccPost V rd G A k b bank out ∧
  ∀ i, A i (M i) + (V (rd i)).val (RChart.toSet bank) / (2 * k) -
      (k : ℝ) ^ (-b) * (V (rd i)).val (RChart.toSet bank) ≤
    A i (out.2 i) + (V (rd i)).val (RChart.toSet (out.1 (out.2 i)))

end Inv

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### J. Why the next round starts supported (with the round's grant bounds) -/

/-- One open edge `(i, M j)` of the new table: the advantage of `M j` over `M i` for row `i` is
at most `r_i (dd_j − dd_i) + 2γ r_i`, with `r_i = u_i / u'_i`. -/
theorem sprop_edge_adv {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (base : Buyer → Title → ℝ) (u u' : Buyer → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, 0 < u' i)
    (q : Title → ℝ) (hq : G.IsSupportingSubsidy (fun h l => base h l / u h) M q)
    (gv : Buyer → Buyer → ℝ) (dd : Buyer → ℝ) (a γ : ℝ)
    (hown : ∀ i, (1 - 4 * a + q (M i) + dd i - γ) * u i ≤ gv i i)
    (hrd : ∀ h i, gv h i ≤ (1 - 4 * a + q (M i) + dd i + γ) * u h)
    (i j : Buyer) (hij : (i, M j) ∈ G.edges) :
    (fun h l => (base h l + gv h (M.symm l)) / u' h) i (M j) -
        (fun h l => (base h l + gv h (M.symm l)) / u' h) i (M i) ≤
      u i / u' i * (dd j - dd i) + 2 * γ * (u i / u' i) := by
  have h1 := hq.2 i (M j) hij
  dsimp only at h1 ⊢
  simp only [Equiv.symm_apply_apply]
  have h2 := hrd i j
  have h3 := hown i
  have hui := hu i
  have key : base i (M j) - base i (M i) ≤ u i * (q (M i) - q (M j)) := by
    have hm := mul_le_mul_of_nonneg_left h1 hui.le
    have e1 : u i * (base i (M j) / u i) = base i (M j) := by field_simp
    have e2 : u i * (base i (M i) / u i) = base i (M i) := by field_simp
    rw [mul_add, mul_add, e1, e2] at hm
    linarith
  have eL : (base i (M j) + gv i j) / u' i - (base i (M i) + gv i i) / u' i =
      (base i (M j) + gv i j - (base i (M i) + gv i i)) / u' i := by ring
  have eR : u i / u' i * (dd j - dd i) + 2 * γ * (u i / u' i) =
      (u i * (dd j - dd i) + 2 * γ * u i) / u' i := by ring
  rw [eL, eR]
  apply div_le_div_of_nonneg_right _ (hu' i).le
  nlinarith

/-- `base h l` is the old table in original units (`A` plus earlier grants), `u` the old and `u'`
the new grid utilities, `q` supports `M` on the old table `base/u` with `q ≤ a/20`, and
`gv h i` is row `h`'s value of this round's grant to `M i`, with nominal price
`1 − 4a + q_{M(i)} + dd_i` up to `γ` (from below for the holder, from above for every reader).
Then the minimal supporting subsidies of any optimal matching of the new table `(base + gv)/u'`
are at most `a/20`. -/
theorem support_propagates {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (k : ℕ) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k)
    (M : Buyer ≃ Title) (hM : G.IsPerfectMatching M)
    (base : Buyer → Title → ℝ) (u u' : Buyer → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, 0 < u' i)
    (q : Title → ℝ) (hq : G.IsSupportingSubsidy (fun h l => base h l / u h) M q)
    (_hq20 : ∀ l, q l ≤ prmA k / 20)
    (gv : Buyer → Buyer → ℝ) (dd : Buyer → ℝ)
    (hown : ∀ i, (1 - 4 * prmA k + q (M i) + dd i - prmGamma k) * u i ≤ gv i i)
    (hrd : ∀ h i, gv h i ≤ (1 - 4 * prmA k + q (M i) + dd i + prmGamma k) * u h)
    (hd : ∀ i, (u i / u' i ≤ prmJ k ∧ prmS k * (u i / u' i) ≤ dd i ∧
                  dd i ≤ prmS k * (u i / u' i) + prmPi k) ∨
               (prmJ k < u i / u' i ∧ dd i = prmS k * prmJ k + 3 * prmPi k))
    (hrsum : ∑ i, u i / u' i ≤ 2 * k / prmA k)
    (M' : Buyer ≃ Title) (hM' : G.IsPerfectMatching M')
    (hopt' : ∀ M'' : Buyer ≃ Title, G.IsPerfectMatching M'' →
      BipOpenGraph.matchingScore (fun h l => (base h l + gv h (M.symm l)) / u' h) M'' ≤
      BipOpenGraph.matchingScore (fun h l => (base h l + gv h (M.symm l)) / u' h) M')
    (l : Title) :
    G.minSubsidy (fun h l => (base h l + gv h (M.symm l)) / u' h) M' l ≤ prmA k / 20 := by
  obtain ⟨hA, -, -, -, -, hS, hP, -, hγ, -⟩ := prm_basic k (by omega)
  have hJ : 0 ≤ prmJ k := by unfold prmJ; positivity
  have hπ : 0 ≤ prmPi k := by unfold prmPi; positivity
  have hM_mem : M ∈ G.perfectMatchings := G.mem_perfectMatchings.mpr hM
  have hne : G.perfectMatchings.Nonempty := ⟨M, hM_mem⟩
  have hM'_mem : M' ∈ G.perfectMatchings := G.mem_perfectMatchings.mpr hM'
  set T : Buyer → Title → ℝ := fun h l => (base h l + gv h (M.symm l)) / u' h with hT
  have hopt : BipOpenGraph.matchingScore T M' = G.maxMatchingScore hne T :=
    le_antisymm (G.matchingScore_le_maxMatchingScore hne T hM'_mem)
      (Finset.sup'_le hne _ fun N hN => hopt' N (G.mem_perfectMatchings.mp hN))
  have hmain := next_round_support hne M hM T dd (fun i => u i / u' i) (prmS k) (prmJ k)
    (prmPi k) (2 * prmGamma k) hS hπ hJ (by positivity) (fun i => div_pos (hu i) (hu' i))
    (fun i j hij => sprop_edge_adv G M base u u' hu hu' q hq gv dd (prmA k) (prmGamma k)
      hown hrd i j hij) hd hM'_mem hopt l
  have hfin := prm_support k hk
  have hc : (Fintype.card Buyer : ℝ) ≤ k := by exact_mod_cast hcard
  have h9 : 0 ≤ 9 * prmPi k ^ 2 / (2 * prmS k) := by positivity
  have hcd : (Fintype.card Buyer : ℝ) * (9 * prmPi k ^ 2 / (2 * prmS k)) ≤
      (k : ℝ) * (9 * prmPi k ^ 2 / (2 * prmS k)) := mul_le_mul_of_nonneg_right hc h9
  have hgs : 2 * prmGamma k * ∑ i, u i / u' i ≤ 2 * prmGamma k * (2 * k / prmA k) :=
    mul_le_mul_of_nonneg_left hrsum (by positivity)
  linarith

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### J. Facts available at the start of a round (stacks, withdrawal `R`, next blocks) -/

section PreHelpers

variable {Buyer : Type}

/-- Filtering a list by the value of a function, over all rows, permutes the list. -/
lemma pre_filter_flatten_perm [Fintype Buyer] [DecidableEq Buyer] {α : Type} [DecidableEq α] (l : List α) (own : α → Buyer) :
    ((allRows : List Buyer).map (fun i => l.filter (fun j => decide (own j = i)))).flatten.Perm
      l := by
  rw [List.perm_iff_count]
  intro a
  rw [List.count_flatten, List.map_map]
  have hc : ∀ i, (List.count a ∘ fun i => l.filter (fun j => decide (own j = i))) i =
      if own a = i then List.count a l else 0 := by
    intro i
    simp only [Function.comp_apply]
    split_ifs with h
    · exact List.count_filter (by simpa using h)
    · exact List.count_eq_zero.mpr fun hm => h (by simpa using (List.mem_filter.mp hm).2)
  rw [List.map_congr_left (fun i _ => hc i), allRows, Finset.sum_map_toList,
    Finset.sum_ite_eq]
  simp

/-- Two flattened families, appended, permute to the flattened family of the appends. -/
lemma pre_flatten_append_perm {α β : Type} (rs : List α) (f g : α → List β) :
    ((rs.map f).flatten ++ (rs.map g).flatten).Perm (rs.map (fun i => f i ++ g i)).flatten := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      refine List.Perm.append_left (f a) ?_
      exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left (g a) ih)

/-- Pointwise permutations flatten to a permutation. -/
lemma pre_flatten_perm_congr {α β : Type} (rs : List α) (f g : α → List β)
    (h : ∀ i, (f i).Perm (g i)) : (rs.map f).flatten.Perm (rs.map g).flatten := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact (h a).append ih

/-- The window and the rest of a stack permute to the stack. -/
lemma pre_win_perm (l : List (RChart Buyer × ℝ)) (lam x : ℝ) :
    (winSel l lam x ++ winRest l lam x).Perm l := by
  unfold winSel winRest
  rw [← List.map_append]
  conv_rhs => rw [← List.map_getElem_finRange l]
  refine List.Perm.map _ ?_
  have := List.filter_append_perm
    (fun c => decide (c ∈ circWindow (lPr l) (lam * lTot l) x)) (List.finRange l.length)
  simpa using this

lemma pre_mem_winSel {l : List (RChart Buyer × ℝ)} {lam x : ℝ} {c : RChart Buyer × ℝ}
    (hc : c ∈ winSel l lam x) : c ∈ l :=
  (pre_win_perm l lam x).subset (List.mem_append_left _ hc)

lemma pre_mem_winRest {l : List (RChart Buyer × ℝ)} {lam x : ℝ} {c : RChart Buyer × ℝ}
    (hc : c ∈ winRest l lam x) : c ∈ l :=
  (pre_win_perm l lam x).subset (List.mem_append_right _ hc)

lemma pre_sum_filter_map {α : Type} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map (fun a => if p a then g a else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.filter_cons]
      split_ifs with h <;> simp [h, ih]

/-- A list sum over the window is the `Finset` sum over `circWindow`. -/
lemma pre_winSel_sum (l : List (RChart Buyer × ℝ)) (lam x : ℝ) (f : RChart Buyer × ℝ → ℝ) :
    ((winSel l lam x).map f).sum =
      ∑ c ∈ circWindow (lPr l) (lam * lTot l) x, f l[c] := by
  unfold winSel
  rw [List.map_map, pre_sum_filter_map, ← Fin.sum_univ_def]
  simp only [decide_eq_true_eq, Function.comp_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma pre_lTot_eq (l : List (RChart Buyer × ℝ)) : lTot l = ∑ c, lPr l c := by
  unfold lTot lPr
  exact (Fin.sum_univ_fun_getElem l Prod.snd).symm

lemma pre_map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp

lemma pre_sum_range (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ j : Fin m, f j := by
  rw [Fin.sum_univ_def, ← pre_map_val_finRange, List.map_map]
  rfl

end PreHelpers

section PreStacks

variable {n : ℕ} {Buyer Title : Type}

lemma pre_stCs_length (st : PState Buyer Title) : (stCs st).length = st.cells.length := by
  simp [stCs, cellVals]

lemma pre_stCs_getElem (st : PState Buyer Title) (j : ℕ) (hj : j < (stCs st).length) :
    (stCs st)[j] = nv st.T (st.cells[j]'(by rwa [pre_stCs_length] at hj)).2 := by
  simp [stCs, cellVals]

lemma pre_cells_ok [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (hinv : RoundInv V rd G A k bank t st) : ∀ C ∈ st.cells.map Prod.snd, RChart.OK V rd C :=
  fun C hC => hinv.ok C (List.mem_append_left _ (List.mem_append_right _ hC))

lemma pre_cells_disj [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (hinv : RoundInv V rd G A k bank t st) :
    (st.cells.map Prod.snd).Pairwise (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) :=
  hinv.disj.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))

lemma pre_cells_Lprev [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (hinv : RoundInv V rd G A k bank t st) :
    ∀ C ∈ st.cells.map Prod.snd, Disjoint (RChart.toSet C) (RChart.toSet st.Lprev) :=
  fun C hC => (List.pairwise_append.mp hinv.disj).2.2 C (List.mem_append_right _ hC) st.Lprev
    (List.mem_singleton_self _)

/-- The grid facts (`grid_market_facts`) for the cells of the state. -/
lemma pre_grid_facts [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) :
    (∀ i, 1 / (k : ℝ) ≤ eqU (stCs st) (prmDelta k) i ∧
      eqU (stCs st) (prmDelta k) i ≤ 1 + prmDelta k) ∧
    (∀ j, 0 ≤ eqPrice (stCs st) (prmDelta k) j ∧ eqPrice (stCs st) (prmDelta k) j ≤ prmP k / 2) ∧
    (∀ (j : Fin (stCs st).length) i,
      (stCs st)[j] i ≤ eqU (stCs st) (prmDelta k) i * eqPrice (stCs st) (prmDelta k) j) ∧
    (∀ j : Fin (stCs st).length, (stCs st)[j] (gridOwner (stCs st) (prmDelta k) (prmP k / 2) d j) =
        eqU (stCs st) (prmDelta k) (gridOwner (stCs st) (prmDelta k) (prmP k / 2) d j) *
          eqPrice (stCs st) (prmDelta k) j) ∧
    (∀ i, 1 - 3 * prmP k / 4 ≤ ∑ j with gridOwner (stCs st) (prmDelta k) (prmP k / 2) d j = i,
          eqPrice (stCs st) (prmDelta k) j ∧
        ∑ j with gridOwner (stCs st) (prmDelta k) (prmP k / 2) d j = i,
          eqPrice (stCs st) (prmDelta k) j ≤ 1 + prmP k / 2) := by
  obtain ⟨hA, hA1, -, -, -, -, hP, hPA, -⟩ := prm_basic k (by omega)
  have hP1 : prmP k ≤ 1 := by
    have : (1 : ℝ) / 10 ^ 5 ≤ 1 := by norm_num
    have : prmA k / 10 ^ 6 ≤ prmA k := div_le_self hA.le (by norm_num)
    linarith
  have hcs : ∀ c ∈ stCs st, ∀ i, 0 ≤ c i :=
    grid_cellVals_nonneg hinv.T_pos (fun c hc => pre_cells_ok hinv c.2 (List.mem_map_of_mem hc))
  have hsum : ∀ i, ((stCs st).map (fun c => c i)).sum = 1 := by
    intro i
    rw [stCs, grid_cellVals_sum, ← hinv.T_eq i, div_self (hinv.T_pos i).ne']
  have hcost : ∀ j : Fin (stCs st).length, ∀ i,
      (stCs st)[j] i ≤ prmP k / 2 * eqU ((stCs st).take j) (prmDelta k) i := by
    intro j i
    have hj : (j : ℕ) < st.cells.length := by rw [← pre_stCs_length]; exact j.2
    have := hinv.cost j hj i
    have htake : (stCs st).take j = cellVals st.T (st.cells.take j) := by
      simp [stCs, cellVals, List.map_take]
    rw [Fin.getElem_fin, pre_stCs_getElem, htake]
    exact this
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := grid_market_facts (stCs st) (prmP k) (prmDelta k) k d hcs
    hsum hP hP1 hcard rfl hcost
  exact ⟨h1, h2, h3, h5, h6⟩

/-- Membership in a stack: a grid cell owned by the buyer, with its price. -/
lemma pre_mem_stack [Fintype Buyer] [DecidableEq Buyer] {k : ℕ} {st : PState Buyer Title}
    {d i : Buyer} {c : RChart Buyer × ℝ} (hc : c ∈ stack k st d i) :
    ∃ (j : ℕ) (hj : j < (stCs st).length),
      c = ((st.cells[j]'(by rwa [pre_stCs_length] at hj)).2,
        eqPrice (stCs st) (prmDelta k) ⟨j, hj⟩) ∧
      gridOwner (stCs st) (prmDelta k) (prmP k / 2) d ⟨j, hj⟩ = i := by
  unfold stack at hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have hj' : j < (stCs st).length := by rw [pre_stCs_length]; exact hj.1
  refine ⟨j, hj', ?_, ?_⟩
  · simp [priceAt, hj', List.getElem?_eq_getElem hj.1]
  · have := hj.2
    simpa [ownerAt, hj'] using this

/-- The facts about one cell of a stack. -/
lemma pre_stack_cell [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) {i : Buyer} {c : RChart Buyer × ℝ}
    (hc : c ∈ stack k st d i) :
    c.1 ∈ st.cells.map Prod.snd ∧ RChart.OK V rd c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ prmP k / 2 ∧
      (∀ h, RChart.rval c.1 h ≤ stU k st h * c.2) ∧ RChart.rval c.1 i = stU k st i * c.2 := by
  obtain ⟨-, h2, h3, h5, -⟩ := pre_grid_facts d hk hcard hinv
  obtain ⟨j, hj, rfl, hown⟩ := pre_mem_stack hc
  have hjc : j < st.cells.length := by rwa [pre_stCs_length] at hj
  have hmem : st.cells[j].2 ∈ st.cells.map Prod.snd :=
    List.mem_map_of_mem (List.getElem_mem hjc)
  have hnv : ∀ h, RChart.rval st.cells[j].2 h = (stCs st)[j] h * st.T h := by
    intro h
    rw [pre_stCs_getElem]
    unfold nv
    field_simp [(hinv.T_pos h).ne']
  refine ⟨hmem, pre_cells_ok hinv _ hmem, (h2 ⟨j, hj⟩).1, (h2 ⟨j, hj⟩).2, fun h => ?_, ?_⟩
  · rw [hnv h]
    have e := h3 ⟨j, hj⟩ h
    have hT := hinv.T_pos h
    simp only [Fin.getElem_fin] at e
    unfold stU
    calc (stCs st)[j] h * st.T h
        ≤ eqU (stCs st) (prmDelta k) h * eqPrice (stCs st) (prmDelta k) ⟨j, hj⟩ * st.T h :=
          mul_le_mul_of_nonneg_right e hT.le
      _ = _ := by ring
  · rw [hnv i]
    have e := h5 ⟨j, hj⟩
    simp only [Fin.getElem_fin, hown] at e
    dsimp only
    rw [e]
    unfold stU
    ring

/-- The stacks, flattened, permute the priced cells. -/
lemma pre_stack_perm [Fintype Buyer] [DecidableEq Buyer] (k : ℕ) (st : PState Buyer Title)
    (d : Buyer) :
    ((allRows : List Buyer).map (stack k st d)).flatten.Perm
      ((List.range st.cells.length).map
        (fun j => ((st.cells.getD j (0, [])).2, priceAt k st j))) := by
  have h := (pre_filter_flatten_perm (List.range st.cells.length) (ownerAt k st d)).map
    (fun j => ((st.cells.getD j (0, [])).2, priceAt k st j))
  rw [List.map_flatten, List.map_map] at h
  exact h

lemma pre_range_getD (cells : List (ℕ × RChart Buyer)) :
    (List.range cells.length).map (fun j => (cells.getD j (0, [])).2) = cells.map Prod.snd := by
  apply List.ext_getElem
  · simp
  · intro m h1 _
    have hm : m < cells.length := by simpa using h1
    simp [List.getElem?_eq_getElem hm]

/-- The charts of the stacks, flattened, permute the grid cells. -/
lemma pre_stack_charts_perm [Fintype Buyer] [DecidableEq Buyer] (k : ℕ) (st : PState Buyer Title)
    (d : Buyer) :
    ((allRows : List Buyer).map (fun i => (stack k st d i).map Prod.fst)).flatten.Perm
      (st.cells.map Prod.snd) := by
  have h := (pre_stack_perm k st d).map Prod.fst
  rw [List.map_flatten, List.map_map, List.map_map] at h
  rw [← pre_range_getD]
  exact h

/-- A sum over all rows of list sums is the sum over the flattened list. -/
lemma pre_sum_flatten [Fintype Buyer] {β : Type} (F : Buyer → List β) (g : β → ℝ) :
    ∑ i, ((F i).map g).sum = ((((allRows : List Buyer).map F).flatten).map g).sum := by
  rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  unfold allRows
  rw [Finset.sum_map_toList]
  rfl

/-- The total price of a stack is the owner's total of real cell prices. -/
lemma pre_lTot_stack [Fintype Buyer] [DecidableEq Buyer] (k : ℕ) (st : PState Buyer Title)
    (d i : Buyer) :
    lTot (stack k st d i) = ∑ j with gridOwner (stCs st) (prmDelta k) (prmP k / 2) d j = i,
      eqPrice (stCs st) (prmDelta k) j := by
  let f : ℕ → ℝ := fun j => if ownerAt k st d j = i then priceAt k st j else 0
  have key : ∀ j : Fin (stCs st).length,
      (if gridOwner (stCs st) (prmDelta k) (prmP k / 2) d j = i then
        eqPrice (stCs st) (prmDelta k) j else 0) = f j := by
    intro j
    simp [f, ownerAt, priceAt, j.2]
  have hL : ((List.range st.cells.length).map f).sum = lTot (stack k st d i) := by
    unfold lTot stack
    rw [List.map_map, pre_sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [f]
  rw [← hL, Finset.sum_filter, Finset.sum_congr rfl (fun j _ => key j), pre_sum_range,
    Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f, pre_stCs_length]

/-- The normalized values of the cells sum to one. -/
lemma pre_cells_nv_sum [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (hinv : RoundInv V rd G A k bank t st) (h : Buyer) :
    ((st.cells.map Prod.snd).map (fun C => nv st.T C h)).sum = 1 := by
  have e : (st.cells.map Prod.snd).map (fun C => nv st.T C h) =
      (cellVals st.T st.cells).map (fun c => c h) := by
    simp [cellVals, List.map_map, Function.comp_def]
  rw [e, grid_cellVals_sum, ← hinv.T_eq h, div_self (hinv.T_pos h).ne']

lemma pre_rval_lChart (l : List (RChart Buyer × ℝ)) (h : Buyer) :
    RChart.rval (lChart l) h = (l.map (fun c => RChart.rval c.1 h)).sum := by
  unfold lChart
  rw [RChart.rval_join, List.map_map]
  rfl

lemma pre_nv_sum (T : Buyer → ℝ) (l : List (RChart Buyer × ℝ)) (h : Buyer) (hT : T h ≠ 0) :
    (l.map (fun c => RChart.rval c.1 h)).sum = (l.map (fun c => nv T c.1 h)).sum * T h := by
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro c _
  unfold nv
  field_simp

lemma pre_lTot_winSel (l : List (RChart Buyer × ℝ)) (lam x : ℝ) :
    lTot (winSel l lam x) = ∑ c ∈ circWindow (lPr l) (lam * lTot l) x, lPr l c :=
  pre_winSel_sum l lam x Prod.snd

lemma pre_lTot_winRest (l : List (RChart Buyer × ℝ)) (lam x : ℝ) :
    lTot (winRest l lam x) = lTot l - lTot (winSel l lam x) := by
  have := ((pre_win_perm l lam x).map Prod.snd).sum_eq
  rw [List.map_append, List.sum_append] at this
  unfold lTot
  linarith

/-- Good offsets of the first withdrawal exist (`exists_circular_withdrawal`). -/
lemma pre_circ_ok [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ} {st : PState Buyer Title}
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) :
    CircOK (stack k st d) (fun h c => nv st.T c h) (fun _ => prmA k) (prmP k) (prmA k) k
      (circPick (stack k st d) (fun h c => nv st.T c h) (fun _ => prmA k) (prmP k) (prmA k) k) := by
  obtain ⟨hA, hA1, -, -, -, -, hP, hPA, -, -, hδ, -, -⟩ := prm_basic k (by omega)
  obtain ⟨hU, -, -, -, hTot⟩ := pre_grid_facts d hk hcard hinv
  have hA1' : prmA k ≤ 1 := by
    have : (1 : ℝ) / 10 ^ 5 ≤ 1 := by norm_num
    linarith
  have hP1 : prmP k ≤ 1 := by
    have : prmA k / 10 ^ 6 ≤ prmA k := div_le_self hA.le (by norm_num)
    linarith
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ1 : prmDelta k ≤ 1 := by
    unfold prmDelta
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcell := fun i c (hc : c ∈ stack k st d i) => pre_stack_cell d hk hcard hinv hc
  have hex : ∃ x, CircOK (stack k st d) (fun h c => nv st.T c h) (fun _ => prmA k) (prmP k)
      (prmA k) k x := by
    obtain ⟨x, -, hpr, hval⟩ := exists_circular_withdrawal (ι := Buyer) (Row := Buyer)
      (fun i => (stack k st d i).length) (fun i => lPr (stack k st d i))
      (fun h i c => nv st.T (stack k st d i)[c].1 h)
      (prmP k) (prmA k) (fun _ => prmA k) (eqU (stCs st) (prmDelta k)) (fun _ => 1) k
      hP.le (fun i c => (hcell i _ (List.getElem_mem _)).2.2.1)
      (fun i c => ((hcell i _ (List.getElem_mem _)).2.2.2.1).trans (by linarith))
      (fun i => by
        rw [← pre_lTot_eq, pre_lTot_stack]
        linarith [(hTot i).2])
      (fun _ => hA.le) (fun _ => le_rfl) hA1' hA.le
      (fun h i c => div_nonneg ((hcell i _ (List.getElem_mem _)).2.1.rval_nonneg h)
        (hinv.T_pos h).le)
      (fun h i c => by
        have e := (hcell i _ (List.getElem_mem c.2)).2.2.2.2.1 h
        unfold stU at e
        unfold nv lPr
        rw [div_le_iff₀ (hinv.T_pos h)]
        simp only [Fin.getElem_fin]
        linarith)
      (fun h => by linarith [(hU h).2])
      (fun h => by
        have e : ∀ i, ∑ c : Fin (stack k st d i).length, nv st.T (stack k st d i)[c].1 h =
            (((stack k st d i).map Prod.fst).map (fun C => nv st.T C h)).sum := by
          intro i
          rw [List.map_map, ← Fin.sum_univ_fun_getElem (stack k st d i)]
          rfl
        rw [Finset.sum_congr rfl (fun i _ => e i), pre_sum_flatten,
          ((pre_stack_charts_perm k st d).map _).sum_eq, pre_cells_nv_sum hinv h])
      hcard
    refine ⟨x, fun i => ?_, fun h => ?_⟩
    · have hi := hpr i
      rw [← pre_lTot_eq] at hi
      rw [pre_lTot_winSel]
      exact hi
    · have hh := hval h
      simp only [← pre_lTot_eq, mul_one] at hh
      simp only [pre_winSel_sum]
      exact hh
  unfold circPick
  rw [dite_eq_left hex]
  exact hex.choose_spec

end PreStacks

section PreFacts

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

/-- All charts of the entitlements `R ∩ Z_i` followed by all charts of the remaining stacks. -/
noncomputable def preCharts (pre : RoundPre Buyer) : List (RChart Buyer) :=
  (allRows.map (fun i => (pre.R i).map Prod.fst)).flatten ++
    (allRows.map (fun i => (pre.Zr i).map Prod.fst)).flatten

/-- What one knows about a round before any query (Section B.2, "Constructing the grid" and the
first withdrawal of "One round"). -/
structure PreFacts (V : Fin n → CakeValuation) (rd : Buyer → Fin n) (k : ℕ)
    (st : PState Buyer Title) (pre : RoundPre Buyer) : Prop where
  /-- grid utilities in original units -/
  u_pos : ∀ h, 0 < stU k st h
  u_le : ∀ h, stU k st h ≤ (1 + prmDelta k) * st.T h
  u_ge : ∀ h, st.T h / k ≤ stU k st h
  /-- cells of the stacks: correct charts with prices in `[0, P/2]`, `v_h(c) ≤ u_h p_c`, and the
  owner attains: `v_i(c) = u_i p_c` -/
  Z_cell : ∀ i, ∀ c ∈ pre.Z i, RChart.OK V rd c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ prmP k / 2 ∧
    (∀ h, RChart.rval c.1 h ≤ stU k st h * c.2) ∧ RChart.rval c.1 i = stU k st i * c.2
  /-- stack prices `g_i ∈ [1 − P, 1 + P]` -/
  Z_tot : ∀ i, 1 - prmP k ≤ lTot (pre.Z i) ∧ lTot (pre.Z i) ≤ 1 + prmP k
  /-- the entitlement and the remaining stack consist of cells of the stack -/
  R_sub : ∀ i, ∀ c ∈ pre.R i, c ∈ pre.Z i
  Zr_sub : ∀ i, ∀ c ∈ pre.Zr i, c ∈ pre.Z i
  /-- price of the entitlement is in `[a g_i − 2P, a g_i]`, and the rest of the stack remains -/
  R_tot : ∀ i, prmA k * lTot (pre.Z i) - 2 * prmP k ≤ lTot (pre.R i) ∧
    lTot (pre.R i) ≤ prmA k * lTot (pre.Z i)
  Zr_tot : ∀ i, lTot (pre.Zr i) = lTot (pre.Z i) - lTot (pre.R i)
  /-- the entitlements and remaining stacks partition the grid cells of `B_t` -/
  part_disj : (preCharts pre).Pairwise (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D))
  part_cover : (⋃ C ∈ preCharts pre, RChart.toSet C) = ⋃ c ∈ st.cells, RChart.toSet c.2
  part_sum : ∀ h, ((preCharts pre).map (fun C => RChart.rval C h)).sum = st.T h
  /-- the whole-cell withdrawal `R` of fraction `a` is worth at most `12 a log(2k) v_h(B_t)` -/
  R_val : ∀ h, ∑ i, RChart.rval (lChart (pre.R i)) h ≤
    12 * prmA k * Real.log (2 * k) * st.T h
  /-- each owner's entitlement is worth at least `a u_i / 2` to her -/
  entitle : ∀ i, prmA k / 2 * stU k st i ≤ RChart.rval (lChart (pre.R i)) i
  /-- the next grid's blocks -/
  blocks_eq : pre.blocks = (allRows.map (fun i => lChart (pre.R i))) ++ [st.Lprev]
  blocks_ok : ∀ B ∈ pre.blocks, RChart.OK V rd B
  blocks_disj : pre.blocks.Pairwise (fun B B' => Disjoint (RChart.toSet B) (RChart.toSet B'))
  T'_eq : ∀ h, pre.T' h = (pre.blocks.map (fun B => RChart.rval B h)).sum
  T'_pos : ∀ h, 0 < pre.T' h

/-- The pre-round facts for the explicit round data with good offsets `x`. -/
lemma pre_facts_core {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (x : Buyer → ℝ)
    (hx : CircOK (stack k st d) (fun h c => nv st.T c h) (fun _ => prmA k) (prmP k) (prmA k) k
      x) :
    PreFacts V rd k st
      { Z := stack k st d, R := fun i => winSel (stack k st d i) (prmA k) (x i),
        Zr := fun i => winRest (stack k st d i) (prmA k) (x i),
        blocks := (allRows.map (fun i => lChart (winSel (stack k st d i) (prmA k) (x i)))) ++
          [st.Lprev],
        T' := fun h => (((allRows.map (fun i => lChart (winSel (stack k st d i) (prmA k) (x i)))) ++
          [st.Lprev]).map (fun B => RChart.rval B h)).sum } := by
  obtain ⟨hA, -, hJ1, -, -, hS, hP, -, -, -, -, -, -⟩ := prm_basic k (by omega)
  obtain ⟨hU, -, -, -, hTot⟩ := pre_grid_facts d hk hcard hinv
  set Z := stack k st d with hZ
  set R : Buyer → List (RChart Buyer × ℝ) := fun i => winSel (Z i) (prmA k) (x i) with hR
  set Zr : Buyer → List (RChart Buyer × ℝ) := fun i => winRest (Z i) (prmA k) (x i) with hZr
  have hcell := fun i c (hc : c ∈ Z i) => pre_stack_cell d hk hcard hinv hc
  have hRsub : ∀ i, ∀ c ∈ R i, c ∈ Z i := fun i c hc => pre_mem_winSel hc
  have hZrsub : ∀ i, ∀ c ∈ Zr i, c ∈ Z i := fun i c hc => pre_mem_winRest hc
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hUpos : ∀ h, 0 < stU k st h := fun h => by
    have h1 := (hU h).1
    have : 0 < 1 / (k : ℝ) := by positivity
    exact mul_pos (by linarith) (hinv.T_pos h)
  have hZtot : ∀ i, 1 - prmP k ≤ lTot (Z i) ∧ lTot (Z i) ≤ 1 + prmP k := fun i => by
    rw [hZ, pre_lTot_stack]
    constructor <;> linarith [(hTot i).1, (hTot i).2]
  have hRtot : ∀ i, prmA k * lTot (Z i) - 2 * prmP k ≤ lTot (R i) ∧
      lTot (R i) ≤ prmA k * lTot (Z i) := hx.1
  have hent : ∀ i, prmA k / 2 * stU k st i ≤ RChart.rval (lChart (R i)) i := by
    intro i
    have hp := (prm_round_prices k (by omega) (lTot (Z i)) (lTot (R i)) 0 0 (hZtot i) (hRtot i)
      ⟨le_rfl, by positivity⟩ ⟨le_rfl, by unfold prmPi; positivity⟩).1
    rw [pre_rval_lChart, List.map_congr_left (fun c hc => (hcell i c (hRsub i c hc)).2.2.2.2.2),
      List.sum_map_mul_left]
    have h2 : prmA k / 2 ≤ lTot (R i) := hp.trans (hRtot i).1
    unfold lTot at h2
    have := hUpos i
    nlinarith
  have hperm : ((allRows.map (fun i => (R i).map Prod.fst)).flatten ++
      (allRows.map (fun i => (Zr i).map Prod.fst)).flatten).Perm (st.cells.map Prod.snd) := by
    refine (pre_flatten_append_perm _ _ _).trans ((pre_flatten_perm_congr _ _
      (fun i => (Z i).map Prod.fst) (fun i => ?_)).trans (pre_stack_charts_perm k st d))
    rw [← List.map_append]
    exact (pre_win_perm (Z i) (prmA k) (x i)).map Prod.fst
  have hdisj : ((allRows.map (fun i => (R i).map Prod.fst)).flatten ++
      (allRows.map (fun i => (Zr i).map Prod.fst)).flatten).Pairwise
        (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) :=
    (hperm.pairwise_iff (fun h => h.symm)).mpr (pre_cells_disj hinv)
  have hRpair : ∀ i, ((R i).map Prod.fst).Pairwise
      (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) := fun i =>
    hdisj.sublist ((List.sublist_flatten_of_mem
      (List.mem_map_of_mem (f := fun i => (R i).map Prod.fst) (mem_allRows i))).trans
        (List.sublist_append_left _ _))
  have hbok : ∀ B ∈ (allRows.map (fun i => lChart (R i))) ++ [st.Lprev], RChart.OK V rd B := by
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hB
      refine RChart.ok_join (fun C hC => ?_) (hRpair i)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact (hcell i c (hRsub i c hc)).2.1
    · rw [List.mem_singleton.mp hB]
      exact hinv.ok _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine
    { u_pos := hUpos
      u_le := fun h => ?_
      u_ge := fun h => ?_
      Z_cell := fun i c hc => (hcell i c hc).2
      Z_tot := hZtot
      R_sub := hRsub
      Zr_sub := hZrsub
      R_tot := hRtot
      Zr_tot := fun i => pre_lTot_winRest (Z i) (prmA k) (x i)
      part_disj := hdisj
      part_cover := ?_
      part_sum := fun h => ?_
      R_val := fun h => ?_
      entitle := hent
      blocks_eq := rfl
      blocks_ok := hbok
      blocks_disj := ?_
      T'_eq := fun h => rfl
      T'_pos := fun h => ?_ }
  · unfold stU
    exact mul_le_mul_of_nonneg_right (hU h).2 (hinv.T_pos h).le
  · unfold stU
    have h1 := mul_le_mul_of_nonneg_right (hU h).1 (hinv.T_pos h).le
    rw [div_mul_eq_mul_div, one_mul] at h1
    exact h1
  · ext y
    simp only [preCharts, Set.mem_iUnion]
    constructor
    · rintro ⟨C, hC, hy⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hperm.subset hC)
      exact ⟨c, hc, hy⟩
    · rintro ⟨c, hc, hy⟩
      exact ⟨c.2, hperm.symm.subset (List.mem_map_of_mem hc), hy⟩
  · simp only [preCharts]
    rw [(hperm.map _).sum_eq, List.map_map, hinv.T_eq h]
    rfl
  · have hv := hx.2 h
    have e : ∀ i, RChart.rval (lChart (R i)) h =
        ((R i).map (fun c => nv st.T c.1 h)).sum * st.T h := fun i => by
      rw [pre_rval_lChart, pre_nv_sum st.T _ h (hinv.T_pos h).ne']
    simp only [e, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hv (hinv.T_pos h).le
  · rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      have h1 := (List.pairwise_append.mp hdisj).1
      rw [List.pairwise_flatten, List.pairwise_map] at h1
      refine h1.2.imp (fun hij => ?_)
      unfold lChart
      rw [RChart.toSet_join, RChart.toSet_join, Set.disjoint_iUnion₂_left]
      intro C hC
      rw [Set.disjoint_iUnion₂_right]
      intro D hD
      exact hij C hC D hD
    · intro B hB B' hB'
      rw [List.mem_singleton.mp hB']
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hB
      unfold lChart
      rw [RChart.toSet_join, Set.disjoint_iUnion₂_left]
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact pre_cells_Lprev hinv _ (hcell i c (hRsub i c hc)).1
  · have hmem : RChart.rval (lChart (R h)) h ∈ ((allRows.map (fun i => lChart (R i))) ++
        [st.Lprev]).map (fun B => RChart.rval B h) :=
      List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem (mem_allRows h)))
    have hnn : ∀ y ∈ ((allRows.map (fun i => lChart (R i))) ++ [st.Lprev]).map
        (fun B => RChart.rval B h), 0 ≤ y := by
      intro y hy
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hy
      exact (hbok B hB).rval_nonneg h
    have hpos : 0 < prmA k / 2 * stU k st h := by
      have := hUpos h
      positivity
    exact hpos.trans_le ((hent h).trans (List.single_le_sum hnn _ hmem))

/-- At the start of a round, the invariant gives all the pre-round facts. -/
theorem roundPre_facts {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k) {t : ℕ}
    {st : PState Buyer Title} (hinv : RoundInv V rd G A k bank t st) :
    PreFacts V rd k st (roundPre k st d) :=
  pre_facts_core d hk hcard hinv _ (pre_circ_ok d hk hcard hinv)

end PreFacts

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### Named consequences matching Section B.2 -/

section Extras

variable {Buyer : Type} [Fintype Buyer] [DecidableEq Buyer]

/-- Utilities in the grid market stay in `[δ₀, 1 + δ₀]` while the real cells are worth at most one
in every row (Section B.2: "Since δ₀ ≤ u_i ≤ 1 + δ₀"). -/
theorem eqU_between (cs : List (Buyer → ℝ)) (δ : ℝ) (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i)
    (hsum : ∀ i, (cs.map (fun c => c i)).sum ≤ 1) (hδ : 0 < δ) (i : Buyer) :
    δ ≤ eqU cs δ i ∧ eqU cs δ i ≤ 1 + δ := by
  refine ⟨?_, ?_⟩
  · have h := eqU_mono_append ([] : List (Buyer → ℝ)) cs δ (by simp) hcs hδ i
    rw [eqU_nil δ hδ] at h
    simpa using h
  · have h := eqU_le_sum cs δ hcs hδ i
    linarith [hsum i]

/-- A cell stopped by a mark raises `∑ log u_i` by at least `log(1 + P/2)`: its attainer values it
at exactly `P u_{i₀}/2` and can keep her bundle and take this cell. -/
theorem mark_stopped_potential (cs : List (Buyer → ℝ)) (c : Buyer → ℝ) (P δ : ℝ)
    (hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i) (hc : ∀ i, 0 ≤ c i) (hδ : 0 < δ) (i₀ : Buyer)
    (hmark : c i₀ = P / 2 * eqU cs δ i₀) :
    (∑ i, Real.log (eqU cs δ i)) + Real.log (1 + P / 2) ≤
      ∑ i, Real.log (eqU (cs ++ [c]) δ i) := by
  have h := sum_log_eqU_snoc cs c δ hcs hc hδ i₀
  have hu := eqU_pos cs δ hcs hδ i₀
  have hdiv : c i₀ / eqU cs δ i₀ = P / 2 := by
    rw [hmark]; field_simp
  rwa [hdiv] at h

/-- Counting mark-stopped cells: if `m` of them raised the potential from `p log δ₀` while it
stays at most `p log(1 + δ₀)`, then `m ≤ gridNm p P δ₀ = ⌊p log((1+δ₀)/δ₀) / log(1+P/2)⌋`,
i.e. `O(p log(2k/P)/P)` cells. -/
theorem mark_stopped_count (p : ℕ) (P δ : ℝ) (hP : 0 < P) (hδ : 0 < δ) (m : ℕ)
    (hm : (p : ℝ) * Real.log δ + m * Real.log (1 + P / 2) ≤ p * Real.log (1 + δ)) :
    m ≤ gridNm p P δ := by
  have hlog : 0 < Real.log (1 + P / 2) := Real.log_pos (by linarith)
  have hle : (m : ℝ) ≤ (p : ℝ) * Real.log ((1 + δ) / δ) / Real.log (1 + P / 2) := by
    rw [le_div_iff₀ hlog, Real.log_div (by positivity) hδ.ne']
    nlinarith
  exact Nat.le_floor hle

end Extras

section StackFacts

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

omit [Fintype Buyer] [DecidableEq Buyer] in
lemma rval_lChart (l : List (RChart Buyer × ℝ)) (h : Buyer) :
    RChart.rval (lChart l) h = (l.map (fun c => RChart.rval c.1 h)).sum := by
  simp [lChart, RChart.rval_join, Function.comp_def]

/-- The real stacks of the grid (Section B.2, end of "Constructing the grid"): the stack `Z_i` has
price `g_i ∈ [1 − P, 1 + P]`, `v_i(Z_i) = g_i u_i`, `v_h(Z_i) ≤ g_i u_h` for every row `h`, and in
original units `v_h(V_grid)/k ≤ u_h ≤ (1 + δ₀) v_h(V_grid)`. -/
theorem stack_facts {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k) {t : ℕ}
    {st : PState Buyer Title} (hinv : RoundInv V rd G A k bank t st) (i h : Buyer) :
    (1 - prmP k ≤ lTot (stack k st d i) ∧ lTot (stack k st d i) ≤ 1 + prmP k) ∧
    RChart.rval (lChart (stack k st d i)) i = lTot (stack k st d i) * stU k st i ∧
    RChart.rval (lChart (stack k st d i)) h ≤ lTot (stack k st d i) * stU k st h ∧
    st.T h / k ≤ stU k st h ∧ stU k st h ≤ (1 + prmDelta k) * st.T h := by
  have pf := roundPre_facts rd G A k bank d hk hcard hinv
  have hZ : (roundPre k st d).Z = stack k st d := rfl
  refine ⟨hZ ▸ pf.Z_tot i, ?_, ?_, pf.u_ge h, pf.u_le h⟩
  · rw [rval_lChart, lTot, mul_comm, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact ((pf.Z_cell i c (hZ ▸ hc)).2.2.2.2)
  · rw [rval_lChart, lTot, mul_comm, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun c hc => ?_
    exact (pf.Z_cell i c (hZ ▸ hc)).2.2.2.1 h

end StackFacts

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### J. The pieces after a round still partition the bank -/

section Partition

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

/-- Two distinct members of a pairwise-related list are related in one order or the other. -/
lemma part_pw_or {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => simp at ha
  | @cons x l hx _ ih =>
    rcases List.mem_cons.mp ha with ha1 | ha1 <;> rcases List.mem_cons.mp hb with hb1 | hb1
    · exact absurd (ha1.trans hb1.symm) hab
    · subst ha1; exact Or.inl (hx _ hb1)
    · subst hb1; exact Or.inr (hx _ ha1)
    · exact ih ha1 hb1

/-- Sets indexed by distinct members of a list mapped to a pairwise disjoint list are disjoint. -/
lemma part_disj_of_pw {α β : Type} {l : List α} {f : α → β} {S : β → Set ℝ}
    (h : (l.map f).Pairwise (fun C D => Disjoint (S C) (S D))) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) : Disjoint (S (f a)) (S (f b)) := by
  rw [List.pairwise_map] at h
  rcases part_pw_or h ha hb hab with h | h
  · exact h
  · exact h.symm

/-- A list mapped over a duplicate-free list is pairwise related if distinct indices are. -/
lemma part_pw_map {α β : Type} {l : List α} (hl : l.Nodup) {f : α → β} {R : β → β → Prop}
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R (f a) (f b)) : (l.map f).Pairwise R := by
  rw [List.pairwise_map]
  exact hl.pairwise_of_forall_ne h

omit [Fintype Buyer] [DecidableEq Buyer] in
/-- The set of a joined list of priced cells is the union of the cells. -/
lemma part_toSet_lChart (l : List (RChart Buyer × ℝ)) :
    RChart.toSet (lChart l) = ⋃ c ∈ l, RChart.toSet c.1 := by
  ext x; simp [lChart]

omit [Fintype Buyer] [DecidableEq Buyer] in
/-- A point lies in a joined list of charts iff it lies in one of them. -/
lemma part_mem_join_map {ι : Type} (l : List ι) (f : ι → RChart Buyer) (x : ℝ) :
    x ∈ RChart.toSet (RChart.join (l.map f)) ↔ ∃ i ∈ l, x ∈ RChart.toSet (f i) := by
  simp

/-- After a round, the grants (old grants plus the kept part `gr i` of each remaining stack, given
to `M(i)`), the cells of the next grid (which partition the blocks `R_i` and `L_{t-1}`) and the new
reserve (the withdrawn parts `wd i`) are correct charts that partition the bank. -/
theorem next_pieces {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} (hinv : RoundInv V rd G A k bank t st)
    {pre : RoundPre Buyer} (pf : PreFacts V rd k st pre)
    {newCells : List (ℕ × RChart Buyer)}
    (hgrid : GridOK V rd (prmP k) (prmDelta k) pre.T' pre.blocks newCells)
    (wd gr : Buyer → RChart Buyer)
    (hwd : ∀ i, RChart.OK V rd (wd i)) (hgr : ∀ i, RChart.OK V rd (gr i))
    (hdisj : ∀ i, Disjoint (RChart.toSet (wd i)) (RChart.toSet (gr i)))
    (hcov : ∀ i, RChart.toSet (wd i) ∪ RChart.toSet (gr i) = ⋃ c ∈ pre.Zr i, RChart.toSet c.1)
    (M' : Buyer ≃ Title) :
    (∀ C ∈ stPieces (PState.mk (fun l => st.grants l ++ gr (st.M.symm l)) newCells pre.T'
        (RChart.join (allRows.map wd)) M'), RChart.OK V rd C) ∧
    (stPieces (PState.mk (fun l => st.grants l ++ gr (st.M.symm l)) newCells pre.T'
        (RChart.join (allRows.map wd)) M')).Pairwise
      (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) ∧
    (⋃ C ∈ stPieces (PState.mk (fun l => st.grants l ++ gr (st.M.symm l)) newCells pre.T'
        (RChart.join (allRows.map wd)) M'), RChart.toSet C) = RChart.toSet bank := by
  classical
  -- old pieces: grants, the cells of `B_t`, and `L_{t-1}`
  set Bt : Set ℝ := ⋃ c ∈ st.cells, RChart.toSet c.2 with hBt
  set Rs : Buyer → Set ℝ := fun i => ⋃ c ∈ pre.R i, RChart.toSet c.1 with hRs
  set Zs : Buyer → Set ℝ := fun i => ⋃ c ∈ pre.Zr i, RChart.toSet c.1 with hZs
  have h0 := hinv.disj
  unfold stPieces at h0
  rw [List.pairwise_append, List.pairwise_append] at h0
  obtain ⟨⟨hGG, -, hGC⟩, -, hXL⟩ := h0
  have hGG' : ∀ l l', l ≠ l' →
      Disjoint (RChart.toSet (st.grants l)) (RChart.toSet (st.grants l')) := fun l l' hll' =>
    part_disj_of_pw (S := RChart.toSet) hGG (mem_allRows l) (mem_allRows l') hll'
  have hGB : ∀ l, Disjoint (RChart.toSet (st.grants l)) Bt := by
    intro l
    rw [hBt, Set.disjoint_iUnion₂_right]
    intro c hc
    exact hGC _ (List.mem_map_of_mem (mem_allRows l)) _ (List.mem_map_of_mem hc)
  have hGL : ∀ l, Disjoint (RChart.toSet (st.grants l)) (RChart.toSet st.Lprev) := fun l =>
    hXL _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allRows l))) _
      (List.mem_singleton_self _)
  have hBL : Disjoint Bt (RChart.toSet st.Lprev) := by
    rw [hBt, Set.disjoint_iUnion₂_left]
    intro c hc
    exact hXL _ (List.mem_append_right _ (List.mem_map_of_mem hc)) _ (List.mem_singleton_self _)
  have hbank : ∀ x, x ∈ RChart.toSet bank ↔
      (∃ l, x ∈ RChart.toSet (st.grants l)) ∨ x ∈ Bt ∨ x ∈ RChart.toSet st.Lprev := by
    intro x
    rw [← hinv.cover]
    simp only [stPieces, Set.mem_iUnion, List.mem_append, List.mem_map, List.mem_singleton,
      exists_prop, hBt]
    constructor
    · rintro ⟨C, ((⟨l, -, rfl⟩ | ⟨c, hc, rfl⟩) | rfl), hx⟩
      · exact Or.inl ⟨l, hx⟩
      · exact Or.inr (Or.inl ⟨c, hc, hx⟩)
      · exact Or.inr (Or.inr hx)
    · rintro (⟨l, hx⟩ | ⟨c, hc, hx⟩ | hx)
      · exact ⟨_, Or.inl (Or.inl ⟨l, mem_allRows l, rfl⟩), hx⟩
      · exact ⟨_, Or.inl (Or.inr ⟨c, hc, rfl⟩), hx⟩
      · exact ⟨_, Or.inr rfl, hx⟩
  -- the entitlements and remaining stacks partition `B_t`
  have hP := pf.part_disj
  unfold preCharts at hP
  rw [List.pairwise_append] at hP
  obtain ⟨-, hZZ, hRZ⟩ := hP
  have hmemR : ∀ i, ∀ c ∈ pre.R i,
      c.1 ∈ (allRows.map (fun i => (pre.R i).map Prod.fst)).flatten := fun i c hc =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (mem_allRows i), List.mem_map_of_mem hc⟩
  have hmemZ : ∀ i, ∀ c ∈ pre.Zr i,
      c.1 ∈ (allRows.map (fun i => (pre.Zr i).map Prod.fst)).flatten := fun i c hc =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (mem_allRows i), List.mem_map_of_mem hc⟩
  have hRZ' : ∀ i j, Disjoint (Rs i) (Zs j) := by
    intro i j
    simp only [hRs, hZs]
    rw [Set.disjoint_iUnion₂_left]
    intro c hc
    rw [Set.disjoint_iUnion₂_right]
    intro c' hc'
    exact hRZ _ (hmemR i c hc) _ (hmemZ j c' hc')
  have hZZ' : ∀ i j, i ≠ j → Disjoint (Zs i) (Zs j) := by
    intro i j hij
    rw [List.pairwise_flatten] at hZZ
    have h2 := hZZ.2
    rw [List.pairwise_map] at h2
    have key : ∀ c ∈ pre.Zr i, ∀ c' ∈ pre.Zr j,
        Disjoint (RChart.toSet c.1) (RChart.toSet c'.1) := by
      intro c hc c' hc'
      rcases part_pw_or h2 (mem_allRows i) (mem_allRows j) hij with h | h
      · exact h _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem hc')
      · exact (h _ (List.mem_map_of_mem hc') _ (List.mem_map_of_mem hc)).symm
    simp only [hZs]
    rw [Set.disjoint_iUnion₂_left]
    intro c hc
    rw [Set.disjoint_iUnion₂_right]
    exact key c hc
  have hBt_iff : ∀ x, x ∈ Bt ↔ (∃ i, x ∈ Rs i) ∨ (∃ i, x ∈ Zs i) := by
    intro x
    rw [hBt, ← pf.part_cover]
    simp only [preCharts, Set.mem_iUnion, List.mem_append, exists_prop, hRs, hZs]
    constructor
    · rintro ⟨C, hC | hC, hx⟩
      · obtain ⟨_, hL, hCL⟩ := List.mem_flatten.mp hC
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hL
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hCL
        exact Or.inl ⟨i, c, hc, hx⟩
      · obtain ⟨_, hL, hCL⟩ := List.mem_flatten.mp hC
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hL
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hCL
        exact Or.inr ⟨i, c, hc, hx⟩
    · rintro (⟨i, c, hc, hx⟩ | ⟨i, c, hc, hx⟩)
      · exact ⟨_, Or.inl (hmemR i c hc), hx⟩
      · exact ⟨_, Or.inr (hmemZ i c hc), hx⟩
  have hRB : ∀ i, Rs i ⊆ Bt := fun i x hx => (hBt_iff x).mpr (Or.inl ⟨i, hx⟩)
  have hZB : ∀ i, Zs i ⊆ Bt := fun i x hx => (hBt_iff x).mpr (Or.inr ⟨i, hx⟩)
  have hwdZ : ∀ i, RChart.toSet (wd i) ⊆ Zs i := fun i =>
    Set.subset_union_left.trans (hcov i).le
  have hgrZ : ∀ i, RChart.toSet (gr i) ⊆ Zs i := fun i =>
    Set.subset_union_right.trans (hcov i).le
  -- the new cells partition the blocks `R_i` and `L_{t-1}`
  have hblk_sub : ∀ B ∈ pre.blocks, ∀ x ∈ RChart.toSet B,
      (∃ i, x ∈ Rs i) ∨ x ∈ RChart.toSet st.Lprev := by
    rw [pf.blocks_eq]
    intro B hB x hx
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hB
      rw [part_toSet_lChart] at hx
      exact Or.inl ⟨i, hx⟩
    · rw [List.mem_singleton.mp hB] at hx
      exact Or.inr hx
  have hcell_sub : ∀ c ∈ newCells, ∀ x ∈ RChart.toSet c.2,
      (∃ i, x ∈ Rs i) ∨ x ∈ RChart.toSet st.Lprev := by
    intro c hc x hx
    have hlt := hgrid.blk_lt c hc
    refine hblk_sub _ (List.getElem_mem hlt) x ?_
    rw [hgrid.cover c.1 hlt]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨c, List.mem_filter.mpr ⟨hc, by simp⟩, hx⟩
  have hblk_cov : ∀ B ∈ pre.blocks, ∀ x ∈ RChart.toSet B, ∃ c ∈ newCells, x ∈ RChart.toSet c.2 := by
    intro B hB x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hB
    rw [hgrid.cover b hb] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨c, hc, hx⟩ := hx
    exact ⟨c, (List.mem_filter.mp hc).1, hx⟩
  have hcell_cov : ∀ x, ((∃ i, x ∈ Rs i) ∨ x ∈ RChart.toSet st.Lprev) →
      ∃ c ∈ newCells, x ∈ RChart.toSet c.2 := by
    rintro x (⟨i, hx⟩ | hx)
    · refine hblk_cov (lChart (pre.R i)) ?_ x ?_
      · rw [pf.blocks_eq]
        exact List.mem_append_left _ (List.mem_map_of_mem (mem_allRows i))
      · rw [part_toSet_lChart]; exact hx
    · refine hblk_cov st.Lprev ?_ x hx
      rw [pf.blocks_eq]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  -- a new cell is disjoint from every remaining stack
  have hcellZ : ∀ c ∈ newCells, ∀ i, Disjoint (RChart.toSet c.2) (Zs i) := by
    intro c hc i
    rw [Set.disjoint_left]
    intro x hx hxZ
    rcases hcell_sub c hc x hx with ⟨j, hxR⟩ | hxL
    · exact Set.disjoint_left.mp (hRZ' j i) hxR hxZ
    · exact Set.disjoint_left.mp hBL (hZB i hxZ) hxL
  have hcellG : ∀ c ∈ newCells, ∀ l, Disjoint (RChart.toSet (st.grants l)) (RChart.toSet c.2) := by
    intro c hc l
    rw [Set.disjoint_left]
    intro x hxG hx
    rcases hcell_sub c hc x hx with ⟨j, hxR⟩ | hxL
    · exact Set.disjoint_left.mp (hGB l) hxG (hRB j hxR)
    · exact Set.disjoint_left.mp (hGL l) hxG hxL
  refine ⟨?_, ?_, ?_⟩
  · -- correct charts
    intro C hC
    simp only [stPieces, List.mem_append, List.mem_map, List.mem_singleton] at hC
    rcases hC with ((⟨l, -, rfl⟩ | ⟨c, hc, rfl⟩) | rfl)
    · refine (hinv.ok _ ?_).append (hgr _) ((hGB l).mono_right ((hgrZ _).trans (hZB _)))
      unfold stPieces
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allRows l)))
    · exact hgrid.ok c hc
    · refine RChart.ok_join (fun C hC => ?_) (part_pw_map allRows_nodup fun i _ j _ hij =>
        (hZZ' i j hij).mono (hwdZ i) (hwdZ j))
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hC
      exact hwd i
  · -- pairwise disjoint
    unfold stPieces
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨?_, List.pairwise_map.mpr hgrid.disj, ?_⟩, List.pairwise_singleton _ _, ?_⟩
    · refine part_pw_map allRows_nodup fun l _ l' _ hll' => ?_
      have hne : st.M.symm l ≠ st.M.symm l' := fun h => hll' (st.M.symm.injective h)
      simp only [RChart.toSet_append, Set.disjoint_union_left, Set.disjoint_union_right]
      exact ⟨⟨hGG' l l' hll', ((hGB l').mono_right ((hgrZ _).trans (hZB _))).symm⟩,
        ⟨(hGB l).mono_right ((hgrZ _).trans (hZB _)),
          (hZZ' _ _ hne).mono (hgrZ _) (hgrZ _)⟩⟩
    · intro a ha b hb
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [RChart.toSet_append, Set.disjoint_union_left]
      exact ⟨hcellG c hc l, ((hcellZ c hc _).mono_right (hgrZ _)).symm⟩
    · intro a ha b hb
      rw [List.mem_singleton.mp hb, Set.disjoint_right]
      intro x hxW hxa
      obtain ⟨i, -, hxi⟩ := (part_mem_join_map _ _ x).mp hxW
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha
        simp only [RChart.toSet_append, Set.mem_union] at hxa
        rcases hxa with hxa | hxa
        · exact Set.disjoint_left.mp (hGB l) hxa (hZB i (hwdZ i hxi))
        · by_cases hi : st.M.symm l = i
          · rw [hi] at hxa
            exact Set.disjoint_left.mp (hdisj i) hxi hxa
          · exact Set.disjoint_left.mp (hZZ' _ _ hi) (hgrZ _ hxa) (hwdZ i hxi)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        exact Set.disjoint_left.mp (hcellZ c hc i) hxa (hwdZ i hxi)
  · -- the union is the bank
    ext x
    rw [hbank x]
    simp only [stPieces, Set.mem_iUnion, List.mem_append, List.mem_map, List.mem_singleton,
      exists_prop]
    constructor
    · rintro ⟨C, ((⟨l, -, rfl⟩ | ⟨c, hc, rfl⟩) | rfl), hx⟩
      · rw [RChart.toSet_append, Set.mem_union] at hx
        rcases hx with hx | hx
        · exact Or.inl ⟨l, hx⟩
        · exact Or.inr (Or.inl (hZB _ (hgrZ _ hx)))
      · rcases hcell_sub c hc x hx with ⟨j, hxR⟩ | hxL
        · exact Or.inr (Or.inl (hRB j hxR))
        · exact Or.inr (Or.inr hxL)
      · obtain ⟨i, -, hxi⟩ := (part_mem_join_map _ _ x).mp hx
        exact Or.inr (Or.inl (hZB i (hwdZ i hxi)))
    · rintro (⟨l, hx⟩ | hx | hx)
      · refine ⟨_, Or.inl (Or.inl ⟨l, mem_allRows l, rfl⟩), ?_⟩
        rw [RChart.toSet_append]; exact Or.inl hx
      · rcases (hBt_iff x).mp hx with ⟨i, hxR⟩ | ⟨i, hxZ⟩
        · obtain ⟨c, hc, hxc⟩ := hcell_cov x (Or.inl ⟨i, hxR⟩)
          exact ⟨_, Or.inl (Or.inr ⟨c, hc, rfl⟩), hxc⟩
        · have hxZ' : x ∈ RChart.toSet (wd i) ∪ RChart.toSet (gr i) := by
            rw [hcov i]; exact hxZ
          rcases hxZ' with hxw | hxg
          · exact ⟨_, Or.inr rfl, (part_mem_join_map _ _ x).mpr ⟨i, mem_allRows i, hxw⟩⟩
          · refine ⟨_, Or.inl (Or.inl ⟨st.M i, mem_allRows _, rfl⟩), ?_⟩
            rw [RChart.toSet_append, Equiv.symm_apply_apply]
            exact Or.inr hxg
      · obtain ⟨c, hc, hxc⟩ := hcell_cov x (Or.inr hx)
        exact ⟨_, Or.inl (Or.inr ⟨c, hc, rfl⟩), hxc⟩

end Partition

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

section RS0

variable {n : ℕ} {Buyer : Type}

theorem rs_win_perm (l : List (RChart Buyer × ℝ)) (lam x : ℝ) :
    (winSel l lam x ++ winRest l lam x).Perm l := by
  unfold winSel winRest
  rw [← List.map_append]
  conv_rhs => rw [← List.map_getElem_finRange l]
  apply List.Perm.map
  have := List.filter_append_perm
    (fun c : Fin l.length => decide (c ∈ circWindow (lPr l) (lam * lTot l) x))
    (List.finRange l.length)
  convert this using 2

theorem rs_mem_winSel {l : List (RChart Buyer × ℝ)} {lam x : ℝ} {c : RChart Buyer × ℝ}
    (hc : c ∈ winSel l lam x) : c ∈ l :=
  (rs_win_perm l lam x).subset (List.mem_append_left _ hc)

theorem rs_mem_winRest {l : List (RChart Buyer × ℝ)} {lam x : ℝ} {c : RChart Buyer × ℝ}
    (hc : c ∈ winRest l lam x) : c ∈ l :=
  (rs_win_perm l lam x).subset (List.mem_append_right _ hc)

theorem rs_win_sum (l : List (RChart Buyer × ℝ)) (lam x : ℝ) (f : RChart Buyer × ℝ → ℝ) :
    ((winSel l lam x).map f).sum + ((winRest l lam x).map f).sum = (l.map f).sum := by
  rw [← List.sum_append, ← List.map_append]
  exact ((rs_win_perm l lam x).map f).sum_eq

theorem rs_winSel_sum (l : List (RChart Buyer × ℝ)) (lam x : ℝ) (f : RChart Buyer × ℝ → ℝ) :
    ((winSel l lam x).map f).sum = ∑ c ∈ circWindow (lPr l) (lam * lTot l) x, f l[c] := by
  classical
  unfold winSel
  rw [List.map_map]
  have hnd : ((List.finRange l.length).filter
      (fun c => decide (c ∈ circWindow (lPr l) (lam * lTot l) x))).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.sum_toFinset _ hnd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  simp

theorem rs_sum_fin (l : List (RChart Buyer × ℝ)) (f : RChart Buyer × ℝ → ℝ) :
    ∑ c : Fin l.length, f l[c] = (l.map f).sum := Fin.sum_univ_fun_getElem l f

theorem rs_rval_lChart (l : List (RChart Buyer × ℝ)) (h : Buyer) :
    RChart.rval (lChart l) h = (l.map (fun c => RChart.rval c.1 h)).sum := by
  unfold lChart
  rw [RChart.rval_join, List.map_map]
  rfl

theorem rs_toSet_lChart (l : List (RChart Buyer × ℝ)) :
    RChart.toSet (lChart l) = ⋃ c ∈ l, RChart.toSet c.1 := by
  unfold lChart
  rw [RChart.toSet_join]
  ext y
  simp

theorem rs_rval_eq_of_toSet_eq {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {C D : RChart Buyer} (hC : RChart.OK V rd C) (hD : RChart.OK V rd D)
    (h : RChart.toSet C = RChart.toSet D) (i : Buyer) : RChart.rval C i = RChart.rval D i := by
  rw [← hC.val_eq i, ← hD.val_eq i, h]

theorem rs_ok_lChart {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {l : List (RChart Buyer × ℝ)} (hok : ∀ c ∈ l, RChart.OK V rd c.1)
    (hd : (l.map Prod.fst).Pairwise (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D))) :
    RChart.OK V rd (lChart l) := by
  unfold lChart
  refine RChart.ok_join ?_ hd
  intro C hC
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
  exact hok c hc

theorem rs_sum_filter_le {α ι : Type} [Fintype ι] (l : List α) (p : ι → α → Bool)
    (f : α → ℝ) (hf : ∀ x ∈ l, 0 ≤ f x) (hp : ∀ x ∈ l, ∀ i j, p i x → p j x → i = j) :
    ∑ i, ((l.filter (p i)).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hrest := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      have hx : ∀ i, ((List.filter (p i) (x :: l)).map f).sum =
          (if p i x then f x else 0) + ((l.filter (p i)).map f).sum := by
        intro i
        rw [List.filter_cons]
        split_ifs <;> simp
      simp only [hx, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
      have hfx := hf x List.mem_cons_self
      have hone : ∑ i, (if p i x then f x else 0) ≤ f x := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter (fun i => p i x = true)).card ≤ 1 :=
          Finset.card_le_one.mpr (fun a ha b hb => hp x List.mem_cons_self a b
            (by simpa using ha) (by simpa using hb))
        have hc' : ((Finset.univ.filter (fun i => p i x = true)).card : ℝ) ≤ 1 := by
          exact_mod_cast hc
        nlinarith
      linarith

theorem rs_sum_allRows [Fintype Buyer] (f : Buyer → ℝ) :
    ((allRows : List Buyer).map f).sum = ∑ i, f i :=
  Finset.sum_map_toList Finset.univ f

theorem rs_sum_flatten {α : Type} (L : List (List α)) (f : α → ℝ) :
    ((L.flatten).map f).sum = (L.map (fun l => (l.map f).sum)).sum := by
  rw [List.map_flatten, List.sum_flatten, List.map_map]
  rfl

theorem rs_sum_le_mul (l : List (RChart Buyer × ℝ)) (f : RChart Buyer × ℝ → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, f x ≤ c * x.2) : (l.map f).sum ≤ c * lTot l := by
  rw [lTot, ← List.sum_map_mul_left]
  exact List.sum_le_sum h

theorem rs_sum_eq_mul (l : List (RChart Buyer × ℝ)) (f : RChart Buyer × ℝ → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, f x = c * x.2) : (l.map f).sum = c * lTot l := by
  rw [lTot, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left h)

theorem rs_sum_div (l : List (RChart Buyer × ℝ)) (f : RChart Buyer × ℝ → ℝ) (T : ℝ) :
    (l.map (fun c => f c / T)).sum = (l.map f).sum / T := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

end RS0

section RS1

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

omit [Fintype Title] [DecidableEq Title] in
theorem rs_Zr_pairwise {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {k : ℕ}
    {st : PState Buyer Title} {pre : RoundPre Buyer} (pf : PreFacts V rd k st pre) (i : Buyer) :
    ((pre.Zr i).map Prod.fst).Pairwise
      (fun C D => Disjoint (RChart.toSet C) (RChart.toSet D)) := by
  have h := pf.part_disj
  unfold preCharts at h
  rw [List.pairwise_append] at h
  exact h.2.1.sublist (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨i, mem_allRows i, rfl⟩))

omit [Fintype Title] [DecidableEq Title] in
theorem rs_Zr_cell {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {k : ℕ}
    {st : PState Buyer Title} {pre : RoundPre Buyer} (pf : PreFacts V rd k st pre) {i : Buyer}
    {c : RChart Buyer × ℝ} (hc : c ∈ pre.Zr i) :
    RChart.OK V rd c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ prmP k / 2 ∧
      (∀ h, RChart.rval c.1 h ≤ stU k st h * c.2) ∧ RChart.rval c.1 i = stU k st i * c.2 :=
  pf.Z_cell i c (pf.Zr_sub i c hc)

omit [Fintype Title] [DecidableEq Title] in
theorem rs_Zr_sum_le {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {k : ℕ}
    {st : PState Buyer Title} {pre : RoundPre Buyer} (pf : PreFacts V rd k st pre) (h : Buyer) :
    ∑ i, ((pre.Zr i).map (fun c => RChart.rval c.1 h)).sum ≤ st.T h := by
  have h1 := pf.part_sum h
  unfold preCharts at h1
  rw [List.map_append, List.sum_append, rs_sum_flatten, rs_sum_flatten, List.map_map,
    List.map_map, rs_sum_allRows, rs_sum_allRows] at h1
  have h0 : 0 ≤ ∑ i, (((pre.R i).map Prod.fst).map (fun C => RChart.rval C h)).sum := by
    apply Finset.sum_nonneg
    intro i _
    rw [List.map_map]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (pf.Z_cell i c (pf.R_sub i c hc)).1.rval_nonneg h
  have e : ∀ i, (((pre.Zr i).map Prod.fst).map (fun C => RChart.rval C h)).sum =
      ((pre.Zr i).map (fun c => RChart.rval c.1 h)).sum := fun i => by rw [List.map_map]; rfl
  simp only [Function.comp_def, e] at h1 h0 ⊢
  linarith

theorem rs_prices {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {d : Buyer} (hk : 2 ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st (roundPre k st d))
    (newCells : List (ℕ × RChart Buyer)) (i : Buyer) (hr0 : 0 ≤ rR k st d newCells i) :
    0 < lTot ((roundPre k st d).Zr i) ∧ lTot ((roundPre k st d).Zr i) ≤ 2 ∧
    0 ≤ rLam G A k st d newCells i ∧ rLam G A k st d newCells i ≤ 7 * prmA k ∧
    7 * prmA k ≤ 1 ∧
    (1 - rLam G A k st d newCells i) * lTot ((roundPre k st d).Zr i) =
      1 - 4 * prmA k + stQ G A k st (st.M i) + bShift k (rR k st d newCells i) ∧
    0 ≤ stQ G A k st (st.M i) ∧ 0 ≤ bShift k (rR k st d newCells i) := by
  obtain ⟨hA, -, hJ1, -, -, hS, hP, -⟩ := prm_basic k (by omega)
  have hq0 : 0 ≤ stQ G A k st (st.M i) := minSubsidy_nonneg _ _ _ _
  have hq1 := hinv.subsidy (st.M i)
  have hb : 0 ≤ bShift k (rR k st d newCells i) ∧
      bShift k (rR k st d newCells i) ≤ prmS k * prmJ k + 3 * prmPi k := by
    have hπ : 0 ≤ prmPi k := by unfold prmPi; positivity
    unfold bShift
    split_ifs with hrJ
    · exact ⟨mul_nonneg hS.le hr0, by nlinarith⟩
    · exact ⟨by positivity, le_rfl⟩
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := prm_round_prices k (by omega) _ _ _ _ (pf.Z_tot i)
    (pf.R_tot i) ⟨hq0, hq1⟩ hb
  rw [← pf.Zr_tot i] at h2 h3 h4 h5
  refine ⟨h2, h3, h4, h5, h6, ?_, hq0, hb.1⟩
  unfold rLam lamOf
  field_simp
  ring

omit [Fintype Title] [DecidableEq Title] in
theorem rs_grid {V : Fin n → CakeValuation} {rd : Buyer → Fin n} {k : ℕ}
    {st : PState Buyer Title} (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k)
    {pre : RoundPre Buyer} (pf : PreFacts V rd k st pre) {newCells : List (ℕ × RChart Buyer)}
    (hgrid : GridOK V rd (prmP k) (prmDelta k) pre.T' pre.blocks newCells) :
    (∀ i, 0 < gridU k pre.T' newCells i) ∧
    ∑ i, stU k st i / gridU k pre.T' newCells i ≤ 2 * k / prmA k := by
  obtain ⟨hA, hA1, -, -, -, -, hP, hPA, -, -, hδ, -, -⟩ := prm_basic k (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hP1 : prmP k ≤ 1 := by
    have : prmA k / 10 ^ 6 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      linarith [show (1 : ℝ) / 10 ^ 5 ≤ 10 ^ 6 by norm_num]
    linarith
  set cs := cellVals pre.T' newCells with hcs_def
  have hcs : ∀ c ∈ cs, ∀ i, 0 ≤ c i := grid_cellVals_nonneg pf.T'_pos hgrid.ok
  have hsum : ∀ i, (cs.map (fun c => c i)).sum = 1 := by
    intro i
    rw [hcs_def, grid_cellVals_sum, hgrid.sum_rval, ← pf.T'_eq, div_self (pf.T'_pos i).ne']
  have hlen : cs.length = newCells.length := by simp [hcs_def, cellVals]
  have hcost : ∀ j : Fin cs.length, ∀ i,
      cs[j] i ≤ prmP k / 2 * eqU (cs.take j) (prmDelta k) i := by
    intro j i
    have hj : (j : ℕ) < newCells.length := hlen ▸ j.2
    have h := hgrid.cost j hj i
    have e1 : cs[j] = nv pre.T' newCells[(j : ℕ)].2 := by simp [hcs_def, cellVals]
    have e2 : cs.take j = cellVals pre.T' (newCells.take j) := by
      simp [hcs_def, cellVals, List.map_take]
    rw [e1, e2]
    exact h
  obtain ⟨hU, hp, hval, hpsum, -, -⟩ :=
    grid_market_facts cs (prmP k) (prmDelta k) k d hcs hsum hP hP1 hcard rfl hcost
  have hu' : ∀ i, gridU k pre.T' newCells i = eqU cs (prmDelta k) i * pre.T' i := fun i => rfl
  have hUpos : ∀ i, 0 < eqU cs (prmDelta k) i := fun i =>
    lt_of_lt_of_le (by positivity) (hU i).1
  have hupos : ∀ i, 0 < gridU k pre.T' newCells i := fun i => by
    rw [hu']; exact mul_pos (hUpos i) (pf.T'_pos i)
  refine ⟨hupos, ?_⟩
  set F : (Buyer → ℝ) → ℝ := fun v => ⨆ i, v i / eqU cs (prmDelta k) i with hF_def
  have hF : ∀ v ∈ cs, (∀ i, v i ≤ eqU cs (prmDelta k) i * F v) ∧ 0 ≤ F v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨fun i => hval ⟨j, hj⟩ i, (hp ⟨j, hj⟩).1⟩
  have hFsum : (cs.map F).sum ≤ k := by
    rw [← Fin.sum_univ_fun_getElem cs F]
    have hc : (Fintype.card Buyer : ℝ) ≤ k := by exact_mod_cast hcard
    exact hpsum.trans hc
  -- the block of buyer `i` is block number `idxOf i`
  have hidx : ∀ i, (allRows : List Buyer).idxOf i < (allRows : List Buyer).length :=
    fun i => List.idxOf_lt_length_of_mem (mem_allRows i)
  have hget : ∀ i, (allRows : List Buyer)[(allRows : List Buyer).idxOf i]'(hidx i) = i :=
    fun i => List.getElem_idxOf (hidx i)
  have hbl : ∀ i, (allRows : List Buyer).idxOf i < pre.blocks.length := by
    intro i
    rw [pf.blocks_eq]
    simp only [List.length_append, List.length_map, List.length_singleton]
    exact Nat.lt_succ_of_lt (hidx i)
  have hbi : ∀ i, pre.blocks[(allRows : List Buyer).idxOf i]'(hbl i) = lChart (pre.R i) := by
    intro i
    simp only [pf.blocks_eq]
    rw [List.getElem_append_left (by simpa using hidx i), List.getElem_map, hget]
  set Gc : ℕ × RChart Buyer → ℝ := fun c => F (nv pre.T' c.2) with hGc
  have hcell : ∀ c ∈ newCells, ∀ i, RChart.rval c.2 i ≤ gridU k pre.T' newCells i * Gc c := by
    intro c hc i
    have hv := (hF (nv pre.T' c.2) (List.mem_map_of_mem hc)).1 i
    have hT := pf.T'_pos i
    have e : RChart.rval c.2 i = pre.T' i * nv pre.T' c.2 i := by
      unfold nv; field_simp
    rw [e, hu']
    have := mul_le_mul_of_nonneg_left hv hT.le
    simp only [hGc]
    nlinarith
  have hGc0 : ∀ c ∈ newCells, 0 ≤ Gc c := fun c hc =>
    (hF (nv pre.T' c.2) (List.mem_map_of_mem hc)).2
  have hbound : ∀ i, stU k st i / gridU k pre.T' newCells i ≤
      2 / prmA k * ((newCells.filter (fun c => decide (c.1 = (allRows : List Buyer).idxOf i))).map
        Gc).sum := by
    intro i
    set Fl := newCells.filter (fun c => decide (c.1 = (allRows : List Buyer).idxOf i)) with hFl
    have hcov := hgrid.cover _ (hbl i)
    rw [hbi i] at hcov
    have hokB : RChart.OK V rd (lChart (pre.R i)) :=
      pf.blocks_ok _ (by rw [pf.blocks_eq]; simp [mem_allRows])
    have hokJ : RChart.OK V rd (RChart.join (Fl.map Prod.snd)) := by
      refine RChart.ok_join ?_ ?_
      · intro C hC
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
        exact hgrid.ok c (List.mem_of_mem_filter hc)
      · exact List.pairwise_map.mpr (hgrid.disj.filter _)
    have hset : RChart.toSet (lChart (pre.R i)) = RChart.toSet (RChart.join (Fl.map Prod.snd)) := by
      rw [hcov, RChart.toSet_join]
      ext y
      simp [hFl]
    have hval_eq := rs_rval_eq_of_toSet_eq hokB hokJ hset i
    rw [RChart.rval_join, List.map_map] at hval_eq
    have hle : ((Fl.map Prod.snd).map (fun C => RChart.rval C i)).sum ≤
        gridU k pre.T' newCells i * (Fl.map Gc).sum := by
      rw [List.map_map, ← List.sum_map_mul_left]
      apply List.sum_le_sum
      intro c hc
      exact hcell c (List.mem_of_mem_filter hc) i
    rw [List.map_map] at hle
    have hent := pf.entitle i
    have hup := hupos i
    rw [div_le_iff₀ hup]
    have : prmA k / 2 * stU k st i ≤ gridU k pre.T' newCells i * (Fl.map Gc).sum := by
      linarith
    have e : 2 / prmA k * (Fl.map Gc).sum * gridU k pre.T' newCells i =
        2 / prmA k * (gridU k pre.T' newCells i * (Fl.map Gc).sum) := by ring
    rw [e]
    have hA2 : 0 < 2 / prmA k := by positivity
    have := mul_le_mul_of_nonneg_left this hA2.le
    have e2 : 2 / prmA k * (prmA k / 2 * stU k st i) = stU k st i := by field_simp
    linarith
  have hsumF := rs_sum_filter_le newCells
    (fun i c => decide (c.1 = (allRows : List Buyer).idxOf i)) Gc hGc0
    (by
      intro c _ i j hi hj
      simp only [decide_eq_true_eq] at hi hj
      have := congrArg (fun m => (allRows : List Buyer)[m]?) (hi.symm.trans hj)
      rw [List.getElem?_eq_getElem (hidx i), List.getElem?_eq_getElem (hidx j), hget, hget] at this
      exact Option.some.inj this)
  have hcsF : (newCells.map Gc).sum = (cs.map F).sum := by
    rw [hcs_def, cellVals, List.map_map]
    rfl
  calc ∑ i, stU k st i / gridU k pre.T' newCells i
      ≤ ∑ i, 2 / prmA k * ((newCells.filter
          (fun c => decide (c.1 = (allRows : List Buyer).idxOf i))).map Gc).sum :=
        Finset.sum_le_sum (fun i _ => hbound i)
    _ = 2 / prmA k * ∑ i, ((newCells.filter
          (fun c => decide (c.1 = (allRows : List Buyer).idxOf i))).map Gc).sum := by
        rw [Finset.mul_sum]
    _ ≤ 2 / prmA k * k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 2 * k / prmA k := by ring

omit [DecidableEq Buyer] in
theorem rs_circ_exists {L : Buyer → List (RChart Buyer × ℝ)} (val : Buyer → RChart Buyer → ℝ)
    (lam w : Buyer → ℝ) {P z : ℝ} {k : ℕ}
    (hP : 0 ≤ P) (hc : ∀ i, ∀ c ∈ L i, 0 ≤ c.2 ∧ c.2 ≤ P) (hg : ∀ i, lTot (L i) ≤ 2)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlamz : ∀ i, lam i ≤ z) (hz1 : z ≤ 1) (hz0 : 0 ≤ z)
    (hval : ∀ h i, ∀ c ∈ L i, 0 ≤ val h c.1 ∧ val h c.1 ≤ w h * c.2) (hw : ∀ h, w h ≤ 2)
    (hsum : ∀ h, ∑ i, ((L i).map (fun c => val h c.1)).sum ≤ 1)
    (hk : Fintype.card Buyer ≤ k) :
    ∃ x, CircOK L val lam P z k x := by
  have hT : ∀ i, ∑ c : Fin (L i).length, (L i)[c].2 = lTot (L i) :=
    fun i => rs_sum_fin (L i) Prod.snd
  have hV : ∀ h i, ∑ c : Fin (L i).length, val h (L i)[c].1 =
      ((L i).map (fun c => val h c.1)).sum := fun h i => rs_sum_fin (L i) (fun c => val h c.1)
  obtain ⟨x, -, hwin, hv⟩ := exists_circular_withdrawal (fun i => (L i).length)
    (fun i c => (L i)[c].2) (fun h i c => val h (L i)[c].1) P z lam w (fun _ => 1) k hP
    (fun i c => (hc i _ (List.getElem_mem _)).1) (fun i c => (hc i _ (List.getElem_mem _)).2)
    (fun i => by rw [hT i]; exact hg i) hlam0 hlamz hz1 hz0
    (fun h i c => (hval h i _ (List.getElem_mem _)).1)
    (fun h i c => (hval h i _ (List.getElem_mem _)).2) (fun h => by simpa using hw h)
    (fun h => by simp only [hV]; exact hsum h) hk
  refine ⟨x, fun i => ?_, fun h => ?_⟩
  · have e : lTot (winSel (L i) (lam i) (x i)) =
        ∑ c ∈ circWindow (lPr (L i)) (lam i * lTot (L i)) (x i), (L i)[c].2 :=
      rs_winSel_sum (L i) _ _ Prod.snd
    have hw' := hwin i
    simp only [hT i] at hw'
    rw [e]
    exact hw'
  · have e : ∀ i, ((winSel (L i) (lam i) (x i)).map (fun c => val h c.1)).sum =
        ∑ c ∈ circWindow (lPr (L i)) (lam i * lTot (L i)) (x i), val h (L i)[c].1 :=
      fun i => rs_winSel_sum (L i) _ _ (fun c => val h c.1)
    have hv' := hv h
    simp only [hT, mul_one] at hv'
    calc _ = _ := Finset.sum_congr rfl (fun i _ => e i)
      _ ≤ _ := hv'

theorem rs_spec_roundAll {V : Fin n → CakeValuation} (rd : Buyer → Fin n) (nrm : Buyer → ℝ)
    (Lr : ℕ) (flag : Buyer → Prop) [DecidablePred flag] (lam : Buyer → ℝ)
    (cl : Buyer → List (RChart Buyer)) (post : Buyer → RChart Buyer × RChart Buyer → Prop)
    (Q : ℕ) (hspec : ∀ i, flag i → Spec V (post i) Q (roundStack rd nrm Lr (lam i) (cl i))) :
    ∀ l : List Buyer, l.Nodup →
      Spec V (fun g => ∀ i ∈ l, flag i → post i (g i))
        (l.countP (fun i => decide (flag i)) * Q) (roundAll rd nrm Lr flag lam cl l)
  | [], _ => .pure (by simp)
  | i :: l, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have hrest := rs_spec_roundAll rd nrm Lr flag lam cl post Q hspec l hnd'.2
      simp only [roundAll]
      have hupd : ∀ (g : Buyer → RChart Buyer × RChart Buyer) (o : RChart Buyer × RChart Buyer),
          (flag i → post i o) → (∀ j ∈ l, flag j → post j (g j)) →
          ∀ j ∈ i :: l, flag j → post j (Function.update g i o j) := by
        intro g o ho hg j hj hfj
        rcases List.mem_cons.mp hj with rfl | hj
        · simpa using ho hfj
        · have hne : j ≠ i := fun h => hnd'.1 (h ▸ hj)
          simpa [Function.update_of_ne hne] using hg j hj hfj
      by_cases hf : flag i
      · rw [ite_eq_left hf]
        refine spec_bind_le (q₂ := l.countP (fun i => decide (flag i)) * Q) (hspec i hf)
          (fun o ho => spec_bind_le (q₂ := 0) hrest
          (fun g hg => .pure (hupd g o (fun _ => ho) hg)) (by simp)) ?_
        simp [hf]
        ring_nf
        omega
      · rw [ite_eq_right hf]
        refine spec_bind_le (q₁ := 0) (q₂ := l.countP (fun i => decide (flag i)) * Q)
          (postA := fun _ => True) (.pure trivial)
          (fun o _ => spec_bind_le (q₂ := 0) hrest
            (fun g hg => .pure (hupd g o (fun h => absurd h hf) hg)) (by simp)) ?_
        simp [hf]

omit [DecidableEq Buyer] in
theorem rs_err (k : ℕ) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k) :
    (Fintype.card Buyer : ℝ) * k * (3 / 4) ^ roundLevels k ≤ prmGamma k := by
  obtain ⟨-, -, -, -, -, -, -, -, hγ, -⟩ := prm_basic k (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : (Fintype.card Buyer : ℝ) ≤ k := by exact_mod_cast hcard
  have hX : 0 < (k : ℝ) ^ 2 / prmGamma k := by positivity
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hL : Real.log ((k : ℝ) ^ 2 / prmGamma k) / Real.log (4 / 3) ≤ (roundLevels k : ℝ) :=
    Nat.le_ceil _
  have hL' : Real.log ((k : ℝ) ^ 2 / prmGamma k) ≤ Real.log ((4 / 3 : ℝ) ^ roundLevels k) := by
    rw [Real.log_pow]
    rw [div_le_iff₀ hl43] at hL
    linarith
  have hX' : (k : ℝ) ^ 2 / prmGamma k ≤ (4 / 3 : ℝ) ^ roundLevels k :=
    (Real.log_le_log_iff hX (by positivity)).mp hL'
  have h1 : (3 / 4 : ℝ) ^ roundLevels k * (4 / 3 : ℝ) ^ roundLevels k = 1 := by
    rw [← mul_pow]; norm_num
  have h34 : 0 ≤ (3 / 4 : ℝ) ^ roundLevels k := by positivity
  have hk2 : (k : ℝ) ^ 2 ≤ prmGamma k * (4 / 3 : ℝ) ^ roundLevels k := by
    rw [div_le_iff₀ hγ] at hX'
    linarith
  have hck : (Fintype.card Buyer : ℝ) * k ≤ (k : ℝ) ^ 2 := by nlinarith
  calc (Fintype.card Buyer : ℝ) * k * (3 / 4) ^ roundLevels k
      ≤ (k : ℝ) ^ 2 * (3 / 4) ^ roundLevels k := mul_le_mul_of_nonneg_right hck h34
    _ ≤ prmGamma k * (4 / 3 : ℝ) ^ roundLevels k * (3 / 4) ^ roundLevels k :=
        mul_le_mul_of_nonneg_right hk2 h34
    _ = prmGamma k := by rw [mul_assoc, mul_comm ((4 / 3 : ℝ) ^ _), h1, mul_one]

/-- The flag-dependent part of the nominal price of the grant of this round to `M(i)`. -/
noncomputable def rs_dd (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ)
    (st : PState Buyer Title) (d : Buyer) (newCells : List (ℕ × RChart Buyer)) (i : Buyer) : ℝ :=
  if prmJ k < rR k st d newCells i then bShift k (rR k st d newCells i)
  else lTot (winRest ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
      (rXL G A k st d newCells i)) - (1 - 4 * prmA k + stQ G A k st (st.M i))

/-- Postcondition of the rounding of the remaining stack of a flagged buyer. -/
def rs_RPost (V : Fin n → CakeValuation) (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (k : ℕ) (st : PState Buyer Title) (d : Buyer)
    (newCells : List (ℕ × RChart Buyer)) (i : Buyer) (out : RChart Buyer × RChart Buyer) :
    Prop :=
  RChart.OK V rd out.1 ∧ RChart.OK V rd out.2 ∧
    Disjoint (RChart.toSet out.1) (RChart.toSet out.2) ∧
    RChart.toSet out.1 ∪ RChart.toSet out.2 =
      ⋃ c ∈ ((roundPre k st d).Zr i).map Prod.fst, RChart.toSet c ∧
    ∀ h, |RChart.rval out.1 h - rLam G A k st d newCells i *
        ((((roundPre k st d).Zr i).map Prod.fst).map (fun c => RChart.rval c h)).sum| ≤
      stU k st h * Fintype.card Buyer * k * (3 / 4) ^ roundLevels k

theorem rs_grant {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {d : Buyer} (hk : 2 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st (roundPre k st d))
    {newCells : List (ℕ × RChart Buyer)} (hu' : ∀ i, 0 < gridU k (roundPre k st d).T' newCells i)
    (hcirc : CircOK (roundPre k st d).Zr (fun h c => nv st.T c h) (rLamW G A k st d newCells)
      (prmP k) (7 * prmA k) k (rXL G A k st d newCells))
    (rnd : Buyer → RChart Buyer × RChart Buyer)
    (hrnd : ∀ i, prmJ k < rR k st d newCells i → rs_RPost V rd G A k st d newCells i (rnd i))
    (i : Buyer) :
    RChart.OK V rd (rWd G A k st d newCells rnd i) ∧ RChart.OK V rd (rGr G A k st d newCells rnd i) ∧
    Disjoint (RChart.toSet (rWd G A k st d newCells rnd i))
      (RChart.toSet (rGr G A k st d newCells rnd i)) ∧
    RChart.toSet (rWd G A k st d newCells rnd i) ∪ RChart.toSet (rGr G A k st d newCells rnd i) =
      ⋃ c ∈ (roundPre k st d).Zr i, RChart.toSet c.1 ∧
    (1 - 4 * prmA k + stQ G A k st (st.M i) + rs_dd G A k st d newCells i - prmGamma k) *
      stU k st i ≤ RChart.rval (rGr G A k st d newCells rnd i) i ∧
    (∀ h, RChart.rval (rGr G A k st d newCells rnd i) h ≤
      (1 - 4 * prmA k + stQ G A k st (st.M i) + rs_dd G A k st d newCells i + prmGamma k) *
        stU k st h) ∧
    ((rR k st d newCells i ≤ prmJ k ∧ prmS k * rR k st d newCells i ≤ rs_dd G A k st d newCells i ∧
        rs_dd G A k st d newCells i ≤ prmS k * rR k st d newCells i + prmPi k) ∨
      (prmJ k < rR k st d newCells i ∧
        rs_dd G A k st d newCells i = prmS k * prmJ k + 3 * prmPi k)) ∧
    (∀ h, RChart.rval (rWd G A k st d newCells rnd i) h ≤
      7 * prmA k * (((roundPre k st d).Zr i).map (fun c => RChart.rval c.1 h)).sum +
        prmGamma k * stU k st h +
        st.T h * ((winSel ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
          (rXL G A k st d newCells i)).map (fun c => nv st.T c.1 h)).sum) := by
  obtain ⟨hA, -, hJ1, -, -, hS, hP, -, hγ, -⟩ := prm_basic k (by omega)
  have hr0 : 0 ≤ rR k st d newCells i := (div_pos (pf.u_pos i) (hu' i)).le
  obtain ⟨hρ0, hρ2, hl0, hl7, h71, hD, hq0, hb0⟩ := rs_prices hk hinv pf newCells i hr0
  set Zr := (roundPre k st d).Zr i with hZr
  set ρ := lTot Zr with hρ
  set lamv := rLam G A k st d newCells i with hlamv
  set q := stQ G A k st (st.M i) with hq
  set r := rR k st d newCells i with hr
  set u := stU k st with hu
  set S : Buyer → ℝ := fun h => (Zr.map (fun c => RChart.rval c.1 h)).sum with hS_def
  have hS0 : ∀ h, 0 ≤ S h := fun h => List.sum_nonneg (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (rs_Zr_cell pf hc).1.rval_nonneg h)
  have hSle : ∀ h, S h ≤ u h * ρ := fun h =>
    rs_sum_le_mul Zr _ _ (fun c hc => (rs_Zr_cell pf hc).2.2.2.1 h)
  have hSi : S i = u i * ρ := rs_sum_eq_mul Zr _ _ (fun c hc => (rs_Zr_cell pf hc).2.2.2.2)
  have hu0 : ∀ h, 0 < u h := pf.u_pos
  have hT0 : ∀ h, 0 < st.T h := hinv.T_pos
  have hZrpw := rs_Zr_pairwise pf i
  have hZrok : ∀ c ∈ Zr, RChart.OK V rd c.1 := fun c hc => (rs_Zr_cell pf hc).1
  have hokZ : RChart.OK V rd (lChart Zr) := rs_ok_lChart hZrok hZrpw
  set x := rXL G A k st d newCells i with hx
  have hnvW : ∀ (l : List (RChart Buyer × ℝ)), (∀ c ∈ l, c ∈ Zr) → ∀ h,
      (l.map (fun c => RChart.rval c.1 h)).sum = st.T h * (l.map (fun c => nv st.T c.1 h)).sum := by
    intro l _ h
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro c _
    unfold nv
    field_simp [(hT0 h).ne']
  have hW0 : ∀ (l : List (RChart Buyer × ℝ)), (∀ c ∈ l, c ∈ Zr) → ∀ h,
      0 ≤ (l.map (fun c => nv st.T c.1 h)).sum := by
    intro l hl h
    apply List.sum_nonneg
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    exact div_nonneg ((hZrok c (hl c hc)).rval_nonneg h) (hT0 h).le
  by_cases hflag : prmJ k < r
  · -- the remaining stack is rounded uniformly
    have hwd : rWd G A k st d newCells rnd i = (rnd i).1 := ite_eq_left hflag
    have hgr : rGr G A k st d newCells rnd i = (rnd i).2 := ite_eq_left hflag
    obtain ⟨ho1, ho2, hdisj, hunion, herr⟩ := hrnd i hflag
    have hcov : RChart.toSet (rnd i).1 ∪ RChart.toSet (rnd i).2 = ⋃ c ∈ Zr, RChart.toSet c.1 := by
      rw [hunion]
      ext y
      simp only [Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
        exact ⟨c, hc, hy⟩
      · rintro ⟨c, hc, hy⟩
        exact ⟨c.1, ⟨c, hc, rfl⟩, hy⟩
    have hsum2 : ∀ h, RChart.rval (rnd i).1 h + RChart.rval (rnd i).2 h = S h := by
      intro h
      have hok12 := ho1.append ho2 hdisj
      have := rs_rval_eq_of_toSet_eq hok12 hokZ
        (by rw [RChart.toSet_append, hcov, rs_toSet_lChart]) h
      rw [RChart.rval_append, rs_rval_lChart] at this
      exact this
    have hE := rs_err k hk hcard
    have herr' : ∀ h, |RChart.rval (rnd i).1 h - lamv * S h| ≤ prmGamma k * u h := by
      intro h
      have e1 := herr h
      have e2 : ((Zr.map Prod.fst).map (fun c => RChart.rval c h)).sum = S h := by
        rw [List.map_map]; rfl
      rw [e2] at e1
      have e3 : u h * Fintype.card Buyer * k * (3 / 4) ^ roundLevels k =
          u h * ((Fintype.card Buyer : ℝ) * k * (3 / 4) ^ roundLevels k) := by ring
      have := mul_le_mul_of_nonneg_left hE (hu0 h).le
      calc _ ≤ _ := e1
        _ ≤ prmGamma k * u h := by rw [e3]; linarith
    have hdd : rs_dd G A k st d newCells i = bShift k r := ite_eq_left hflag
    have hbs : bShift k r = prmS k * prmJ k + 3 * prmPi k := ite_eq_right (not_le.mpr hflag)
    rw [hwd, hgr, hdd]
    refine ⟨ho1, ho2, hdisj, hcov, ?_, fun h => ?_, Or.inr ⟨hflag, hbs⟩, fun h => ?_⟩
    · have h1 := hsum2 i
      have h2 := (abs_le.mp (herr' i)).2
      have hD' : (1 - lamv) * S i = u i * (1 - 4 * prmA k + q + bShift k r) := by
        rw [hSi, ← hD]; ring
      linarith
    · have h1 := hsum2 h
      have h2 := (abs_le.mp (herr' h)).1
      have h3 := mul_le_mul_of_nonneg_left (hSle h) (by linarith : (0 : ℝ) ≤ 1 - lamv)
      have hD' : (1 - lamv) * (u h * ρ) = u h * (1 - 4 * prmA k + q + bShift k r) := by
        rw [← hD]; ring
      linarith
    · have h1 := (abs_le.mp (herr' h)).2
      have h2 := mul_le_mul_of_nonneg_right hl7 (hS0 h)
      have h3 := mul_nonneg (hT0 h).le
        (hW0 (winSel Zr (rLamW G A k st d newCells i) x) (fun c hc => rs_mem_winSel hc) h)
      linarith
  · -- whole-cell withdrawal
    have hnf : r ≤ prmJ k := not_lt.mp hflag
    have hlw : rLamW G A k st d newCells i = lamv := ite_eq_left hnf
    have hwd : rWd G A k st d newCells rnd i = lChart (winSel Zr lamv x) := by
      rw [← hlw]; exact ite_eq_right hflag
    have hgr : rGr G A k st d newCells rnd i = lChart (winRest Zr lamv x) := by
      rw [← hlw]; exact ite_eq_right hflag
    have hdd : rs_dd G A k st d newCells i = lTot (winRest Zr lamv x) - (1 - 4 * prmA k + q) := by
      rw [← hlw]; exact ite_eq_right hflag
    have hbs : bShift k r = prmS k * r := ite_eq_left hnf
    have hlo : lamv * ρ - 2 * prmP k ≤ lTot (winSel Zr lamv x) := by
      have := (hcirc.1 i).1; rw [hlw] at this; exact this
    have hhi : lTot (winSel Zr lamv x) ≤ lamv * ρ := by
      have := (hcirc.1 i).2; rw [hlw] at this; exact this
    rw [hwd, hgr, hdd, hlw]
    set W := winSel Zr lamv x with hW
    set R' := winRest Zr lamv x with hR'
    have hperm : (W ++ R').Perm Zr := rs_win_perm Zr lamv x
    have hpw := ((hperm.map Prod.fst).pairwise_iff (fun h => Disjoint.symm h)).mpr hZrpw
    rw [List.map_append, List.pairwise_append] at hpw
    obtain ⟨hpwW, hpwR, hpwWR⟩ := hpw
    have hmW : ∀ c ∈ W, c ∈ Zr := fun c hc => rs_mem_winSel hc
    have hmR : ∀ c ∈ R', c ∈ Zr := fun c hc => rs_mem_winRest hc
    have hokW := rs_ok_lChart (fun c hc => hZrok c (hmW c hc)) hpwW
    have hokR := rs_ok_lChart (fun c hc => hZrok c (hmR c hc)) hpwR
    have htot : lTot W + lTot R' = ρ := rs_win_sum Zr lamv x Prod.snd
    have howner : RChart.rval (lChart R') i = u i * lTot R' := by
      rw [rs_rval_lChart]
      exact rs_sum_eq_mul R' _ _ (fun c hc => (rs_Zr_cell pf (hmR c hc)).2.2.2.2)
    have hreader : ∀ h, RChart.rval (lChart R') h ≤ u h * lTot R' := by
      intro h
      rw [rs_rval_lChart]
      exact rs_sum_le_mul R' _ _ (fun c hc => (rs_Zr_cell pf (hmR c hc)).2.2.2.1 h)
    have hπ : prmPi k = 2 * prmP k := rfl
    refine ⟨hokW, hokR, ?_, ?_, ?_, fun h => ?_, Or.inl ⟨hnf, ?_, ?_⟩, fun h => ?_⟩
    · rw [rs_toSet_lChart, rs_toSet_lChart, Set.disjoint_iUnion₂_left]
      intro c hc
      rw [Set.disjoint_iUnion₂_right]
      intro c' hc'
      exact hpwWR c.1 (List.mem_map_of_mem hc) c'.1 (List.mem_map_of_mem hc')
    · rw [rs_toSet_lChart, rs_toSet_lChart]
      ext y
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
      constructor
      · rintro (⟨c, hc, hy⟩ | ⟨c, hc, hy⟩)
        exacts [⟨c, hmW c hc, hy⟩, ⟨c, hmR c hc, hy⟩]
      · rintro ⟨c, hc, hy⟩
        rcases List.mem_append.mp (hperm.mem_iff.mpr hc) with h | h
        exacts [Or.inl ⟨c, h, hy⟩, Or.inr ⟨c, h, hy⟩]
    · rw [howner]
      linarith [mul_pos hγ (hu0 i)]
    · linarith [hreader h, mul_pos hγ (hu0 h)]
    · have hD' : (1 - lamv) * ρ = 1 - 4 * prmA k + q + prmS k * r := by rw [hD, hbs]
      linarith
    · have hD' : (1 - lamv) * ρ = 1 - 4 * prmA k + q + prmS k * r := by rw [hD, hbs]
      linarith
    · rw [rs_rval_lChart, hnvW W hmW h]
      have h1 : 0 ≤ (Zr.map (fun c => RChart.rval c.1 h)).sum := hS0 h
      have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hA.le) h1
      have h2 := mul_pos hγ (hu0 h)
      linarith

theorem rs_circOK {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {d : Buyer} (hk : 2 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st (roundPre k st d))
    {newCells : List (ℕ × RChart Buyer)}
    (hu' : ∀ i, 0 < gridU k (roundPre k st d).T' newCells i) :
    CircOK (roundPre k st d).Zr (fun h c => nv st.T c h) (rLamW G A k st d newCells)
      (prmP k) (7 * prmA k) k (rXL G A k st d newCells) := by
  obtain ⟨hA, -, -, -, -, -, hP, hPA, -, -, -, -, -⟩ := prm_basic k (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hδ1 : prmDelta k ≤ 1 := by
    unfold prmDelta
    rw [div_le_one (by positivity)]
    have : prmA k ≤ 1 / 10 ^ 5 := (prm_basic k (by omega)).2.1
    nlinarith
  have hr0 : ∀ i, 0 ≤ rR k st d newCells i := fun i => (div_pos (pf.u_pos i) (hu' i)).le
  have hpr := fun i => rs_prices hk hinv pf newCells i (hr0 i)
  have hex : ∃ x, CircOK (roundPre k st d).Zr (fun h c => nv st.T c h)
      (rLamW G A k st d newCells) (prmP k) (7 * prmA k) k x := by
    refine rs_circ_exists (fun h c => nv st.T c h) (rLamW G A k st d newCells)
      (fun h => stU k st h / st.T h) hP.le ?_ (fun i => (hpr i).2.1) ?_ ?_ (hpr d).2.2.2.2.1
      (by positivity) ?_ ?_ ?_ hcard
    · intro i c hc
      obtain ⟨-, h0, hP2, -⟩ := rs_Zr_cell pf hc
      exact ⟨h0, by linarith⟩
    · intro i
      unfold rLamW
      split_ifs
      · exact (hpr i).2.2.1
      · exact le_rfl
    · intro i
      unfold rLamW
      split_ifs
      · exact (hpr i).2.2.2.1
      · positivity
    · intro h i c hc
      obtain ⟨hok, -, -, hle, -⟩ := rs_Zr_cell pf hc
      have hT := hinv.T_pos h
      refine ⟨div_nonneg (hok.rval_nonneg h) hT.le, ?_⟩
      unfold nv
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT]
      linarith [hle h]
    · intro h
      have hT := hinv.T_pos h
      rw [div_le_iff₀ hT]
      have := pf.u_le h
      nlinarith
    · intro h
      have hT := hinv.T_pos h
      have e : ∀ i, (((roundPre k st d).Zr i).map (fun c => nv st.T c.1 h)).sum =
          (((roundPre k st d).Zr i).map (fun c => RChart.rval c.1 h)).sum / st.T h :=
        fun i => rs_sum_div _ (fun c => RChart.rval c.1 h) (st.T h)
      simp only [e]
      rw [← Finset.sum_div, div_le_one hT]
      exact rs_Zr_sum_le pf h
  unfold rXL circPick
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem rs_spec_rRound {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {d : Buyer} (hk : 2 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st (roundPre k st d))
    {newCells : List (ℕ × RChart Buyer)}
    (hu' : ∀ i, 0 < gridU k (roundPre k st d).T' newCells i) :
    Spec V (fun rnd => ∀ i, prmJ k < rR k st d newCells i →
        rs_RPost V rd G A k st d newCells i (rnd i))
      ((allRows : List Buyer).countP (fun i => decide (prmJ k < rR k st d newCells i)) *
        (2 * Fintype.card Buyer * Fintype.card Buyer * roundLevels k))
      (rRound rd G A k st d newCells) := by
  obtain ⟨hA, -, -, -, -, -, hP, hPA, -, -, -, -, -⟩ := prm_basic k (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hc : (Fintype.card Buyer : ℝ) ≤ k := by exact_mod_cast hcard
  have hP1 : prmP k / 2 ≤ 1 := by
    have : prmA k ≤ 1 / 10 ^ 5 := (prm_basic k (by omega)).2.1
    linarith
  have hr0 : ∀ i, 0 ≤ rR k st d newCells i := fun i => (div_pos (pf.u_pos i) (hu' i)).le
  have hpr := fun i => rs_prices hk hinv pf newCells i (hr0 i)
  have h := rs_spec_roundAll (V := V) rd (stU k st) (roundLevels k)
    (fun i => prmJ k < rR k st d newCells i) (rLam G A k st d newCells)
    (fun i => ((roundPre k st d).Zr i).map Prod.fst) (rs_RPost V rd G A k st d newCells)
    (2 * Fintype.card Buyer * Fintype.card Buyer * roundLevels k) (fun i _ => ?_)
    allRows allRows_nodup
  · exact h.mono_post (fun g hg i hi => hg i (mem_allRows i) hi)
  · refine spec_roundStack rd (roundLevels k) (m₀ := (k : ℝ)) ?_ (rs_Zr_pairwise pf i)
      (hpr i).2.2.1 (by linarith [(hpr i).2.2.2.1, (hpr i).2.2.2.2.1]) pf.u_pos (by positivity) ?_
    · intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact (rs_Zr_cell pf hc).1
    · intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      obtain ⟨-, h0, hP2, hle, -⟩ := rs_Zr_cell pf hc
      unfold cellMass
      calc ∑ h, RChart.rval c.1 h / stU k st h ≤ ∑ _h : Buyer, c.2 := by
            apply Finset.sum_le_sum
            intro h _
            rw [div_le_iff₀ (pf.u_pos h)]
            linarith [hle h]
        _ = Fintype.card Buyer * c.2 := by simp
        _ ≤ k := by nlinarith

omit [DecidableEq Buyer] in
theorem rs_countP_le (r : Buyer → ℝ) (J B : ℝ) (hJ : 0 < J) (hr : ∀ i, 0 ≤ r i)
    (hsum : ∑ i, r i ≤ B) :
    (allRows : List Buyer).countP (fun i => decide (J < r i)) ≤ ⌊B / J⌋₊ := by
  have key : ∀ l : List Buyer, ((l.countP (fun i => decide (J < r i)) : ℕ) : ℝ) * J ≤
      (l.map (fun i => if J < r i then r i else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
        rw [List.countP_cons, List.map_cons, List.sum_cons]
        by_cases hx : J < r x
        · simp only [hx, decide_true, ite_true]
          push_cast
          linarith
        · simp only [hx, decide_false]
          simpa using ih
  apply Nat.le_floor
  rw [le_div_iff₀ hJ]
  refine (key allRows).trans ?_
  rw [rs_sum_allRows]
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsum
  split_ifs
  · exact le_rfl
  · exact hr i

theorem rs_optMatch (G : BipOpenGraph Buyer Title) (S : Buyer → Title → ℝ) (M₀ : Buyer ≃ Title)
    (h0 : G.IsPerfectMatching M₀) :
    G.IsPerfectMatching (optMatch G S M₀) ∧ ∀ M', G.IsPerfectMatching M' →
      BipOpenGraph.matchingScore S M' ≤ BipOpenGraph.matchingScore S (optMatch G S M₀) := by
  have hne : G.perfectMatchings.Nonempty := ⟨M₀, G.mem_perfectMatchings.mpr h0⟩
  have hspec := (G.exists_max_matching hne S).choose_spec
  unfold optMatch
  rw [dite_eq_left hne]
  refine ⟨G.mem_perfectMatchings.mp hspec.1, fun M' hM' => ?_⟩
  rw [hspec.2]
  exact G.matchingScore_le_maxMatchingScore hne S (G.mem_perfectMatchings.mpr hM')

omit [DecidableEq Buyer] in
theorem rs_xi (k : ℕ) (hk : 2 ≤ k) :
    12 * prmA k * Real.log (2 * k) ≤ prmXi k ∧
    7 * prmA k + 2 * k * prmGamma k + 84 * prmA k * Real.log (2 * k) ≤ prmXi k := by
  obtain ⟨hA, -, -, -, -, -, -, -, hγ, -⟩ := prm_basic k (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ Real.log (2 * k) := by
    have h4 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hkγ : (k : ℝ) * prmGamma k ≤ prmA k / 10 ^ 6 := by
    unfold prmGamma
    have hk10 : (k : ℝ) ≤ (k : ℝ) ^ 10 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk1 (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk10 hA.le]
  have haL : prmA k ≤ prmA k * Real.log (2 * k) := by nlinarith
  unfold prmXi
  constructor
  · nlinarith
  · nlinarith

theorem rs_decayT {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {pre : RoundPre Buyer} (hk : 2 ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st pre) (h : Buyer) :
    pre.T' h ≤ (2 * Real.sqrt (prmXi k)) ^ (t + 1) * (V (rd h)).val (RChart.toSet bank) := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, hξ, hξ1⟩ := prm_basic k (by omega)
  set c := 2 * Real.sqrt (prmXi k) with hc_def
  set Vb := (V (rd h)).val (RChart.toSet bank) with hVb
  have hc : 0 < c := by rw [hc_def]; positivity
  have hc2 : c ^ 2 = 4 * prmXi k := by rw [hc_def, mul_pow, Real.sq_sqrt hξ.le]; ring
  have hc3 : c ≤ 2 := by
    have : Real.sqrt (prmXi k) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    rw [hc_def]; linarith
  have hV0 : 0 ≤ Vb := (V (rd h)).val_nonneg _
  set X := c ^ t * Vb with hX
  have hX0 : 0 ≤ X := by positivity
  have hT' : pre.T' h = ∑ i, RChart.rval (lChart (pre.R i)) h + RChart.rval st.Lprev h := by
    rw [pf.T'_eq, pf.blocks_eq, List.map_append, List.sum_append, List.map_map]
    rw [← rs_sum_allRows]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  have hR := pf.R_val h
  have hxi := (rs_xi k hk).1
  have hTh : st.T h ≤ X := hinv.decayT h
  have hLp : c * RChart.rval st.Lprev h ≤ prmXi k * X := by
    have := hinv.decayL h
    rw [hX, ← mul_assoc]
    exact this
  have hTpos := hinv.T_pos h
  have h1 : pre.T' h ≤ prmXi k * st.T h + RChart.rval st.Lprev h := by
    rw [hT']
    have := mul_le_mul_of_nonneg_right hxi hTpos.le
    linarith
  have h2 : c * pre.T' h ≤ c * (prmXi k * X) + prmXi k * X := by
    have e1 := mul_le_mul_of_nonneg_left h1 hc.le
    have e2 := mul_le_mul_of_nonneg_left hTh (mul_nonneg hc.le hξ.le)
    nlinarith
  have h3 : c * (prmXi k * X) + prmXi k * X ≤ c * (c * X) := by
    have : prmXi k * (c + 1) ≤ c ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hX0
    nlinarith
  have h4 : c ^ (t + 1) * Vb = c * X := by rw [hX, pow_succ]; ring
  rw [h4]
  have := h2.trans h3
  exact le_of_mul_le_mul_left this hc

theorem rs_decayL {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} (hk : 2 ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (wd : Buyer → RChart Buyer)
    (hsum : ∀ h, ∑ i, RChart.rval (wd i) h ≤ prmXi k * st.T h) (h : Buyer) :
    2 * Real.sqrt (prmXi k) * RChart.rval (RChart.join (allRows.map wd)) h ≤
      prmXi k * (2 * Real.sqrt (prmXi k)) ^ (t + 1) * (V (rd h)).val (RChart.toSet bank) := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, hξ, hξ1⟩ := prm_basic k (by omega)
  have hc : 0 ≤ 2 * Real.sqrt (prmXi k) := by positivity
  rw [RChart.rval_join, List.map_map]
  have e : (allRows.map ((fun C => RChart.rval C h) ∘ wd)).sum = ∑ i, RChart.rval (wd i) h :=
    rs_sum_allRows _
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hsum h) hc
  have h2 := mul_le_mul_of_nonneg_left (hinv.decayT h) (mul_nonneg hc hξ.le)
  calc 2 * Real.sqrt (prmXi k) * ∑ i, RChart.rval (wd i) h
      ≤ 2 * Real.sqrt (prmXi k) * (prmXi k * st.T h) := h1
    _ ≤ 2 * Real.sqrt (prmXi k) * prmXi k *
        ((2 * Real.sqrt (prmXi k)) ^ t * (V (rd h)).val (RChart.toSet bank)) := by
        nlinarith
    _ = _ := by rw [pow_succ]; ring

theorem rs_wd_sum {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {d : Buyer} (hk : 2 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st (roundPre k st d))
    {newCells : List (ℕ × RChart Buyer)} (hu' : ∀ i, 0 < gridU k (roundPre k st d).T' newCells i)
    (hcirc : CircOK (roundPre k st d).Zr (fun h c => nv st.T c h) (rLamW G A k st d newCells)
      (prmP k) (7 * prmA k) k (rXL G A k st d newCells))
    (rnd : Buyer → RChart Buyer × RChart Buyer)
    (hrnd : ∀ i, prmJ k < rR k st d newCells i → rs_RPost V rd G A k st d newCells i (rnd i))
    (h : Buyer) :
    ∑ i, RChart.rval (rWd G A k st d newCells rnd i) h ≤ prmXi k * st.T h := by
  obtain ⟨hA, -, -, -, -, -, -, -, hγ, -, hδ, -, -⟩ := prm_basic k (by omega)
  have hb := fun i => (rs_grant hk hcard hinv pf hu' hcirc rnd hrnd i).2.2.2.2.2.2.2 h
  have hS := rs_Zr_sum_le pf h
  have hW : ∑ i, ((winSel ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
      (rXL G A k st d newCells i)).map (fun c => nv st.T c.1 h)).sum ≤
      12 * (7 * prmA k) * Real.log (2 * k) := hcirc.2 h
  have hxi := (rs_xi k hk).2
  have hTpos := hinv.T_pos h
  have hu := pf.u_le h
  have hδ1 : prmDelta k ≤ 1 := by
    unfold prmDelta
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [div_le_one (by positivity)]
    have : prmA k ≤ 1 / 10 ^ 5 := (prm_basic k (by omega)).2.1
    have : prmP k ≤ prmA k / 10 ^ 6 := (prm_basic k (by omega)).2.2.2.2.2.2.2.1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  have hc : (Fintype.card Buyer : ℝ) ≤ k := by exact_mod_cast hcard
  calc ∑ i, RChart.rval (rWd G A k st d newCells rnd i) h
      ≤ ∑ i, (7 * prmA k * (((roundPre k st d).Zr i).map (fun c => RChart.rval c.1 h)).sum +
          prmGamma k * stU k st h +
          st.T h * ((winSel ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
            (rXL G A k st d newCells i)).map (fun c => nv st.T c.1 h)).sum) :=
        Finset.sum_le_sum (fun i _ => hb i)
    _ = 7 * prmA k * ∑ i, (((roundPre k st d).Zr i).map (fun c => RChart.rval c.1 h)).sum +
          Fintype.card Buyer * (prmGamma k * stU k st h) +
          st.T h * ∑ i, ((winSel ((roundPre k st d).Zr i) (rLamW G A k st d newCells i)
            (rXL G A k st d newCells i)).map (fun c => nv st.T c.1 h)).sum := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ 7 * prmA k * st.T h + k * (prmGamma k * (2 * st.T h)) +
          st.T h * (12 * (7 * prmA k) * Real.log (2 * k)) := by
        have hu0 := pf.u_pos h
        have e1 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 7 * prmA k)
        have e2 : stU k st h ≤ 2 * st.T h := by nlinarith
        have e3 : Fintype.card Buyer * (prmGamma k * stU k st h) ≤
            k * (prmGamma k * (2 * st.T h)) := by
          apply mul_le_mul hc (mul_le_mul_of_nonneg_left e2 hγ.le) (by positivity) (by positivity)
        have e4 := mul_le_mul_of_nonneg_left hW hTpos.le
        linarith
    _ = (7 * prmA k + 2 * k * prmGamma k + 84 * prmA k * Real.log (2 * k)) * st.T h := by ring
    _ ≤ prmXi k * st.T h := mul_le_mul_of_nonneg_right hxi hTpos.le

end RS1

section RS2

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

theorem rs_gridNm_mono {p q : ℕ} (hpq : p ≤ q) {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    gridNm p P δ ≤ gridNm q P δ := by
  unfold gridNm
  apply Nat.floor_mono
  have hl : 0 ≤ Real.log ((1 + δ) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl2 : 0 < Real.log (1 + P / 2) := Real.log_pos (by linarith)
  apply div_le_div_of_nonneg_right _ hl2.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) hl

omit [Fintype Title] [DecidableEq Title] in
theorem rs_opt_eq_max (G : BipOpenGraph Buyer Title) [Fintype Title] [DecidableEq Title]
    (S : Buyer → Title → ℝ) (M : Buyer ≃ Title) (hM : G.IsPerfectMatching M)
    (hopt : ∀ M' : Buyer ≃ Title, G.IsPerfectMatching M' →
      BipOpenGraph.matchingScore S M' ≤ BipOpenGraph.matchingScore S M) :
    BipOpenGraph.matchingScore S M =
      G.maxMatchingScore ⟨M, G.mem_perfectMatchings.mpr hM⟩ S :=
  le_antisymm (G.matchingScore_le_maxMatchingScore _ S (G.mem_perfectMatchings.mpr hM))
    (Finset.sup'_le _ _ (fun M' hM' => hopt M' (G.mem_perfectMatchings.mp hM')))

/-- The postcondition of one round, given the next grid and the roundings. -/
theorem rs_post {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer}
    {t : ℕ} {st : PState Buyer Title} {d : Buyer} (hk : 2 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank t st) (pf : PreFacts V rd k st (roundPre k st d))
    {newCells : List (ℕ × RChart Buyer)}
    (hgrid : GridOK V rd (prmP k) (prmDelta k) (roundPre k st d).T' (roundPre k st d).blocks
      newCells)
    (rnd : Buyer → RChart Buyer × RChart Buyer)
    (hrnd : ∀ i, prmJ k < rR k st d newCells i → rs_RPost V rd G A k st d newCells i (rnd i)) :
    RoundInv V rd G A k bank (t + 1) (rNext G A k st d newCells rnd) ∧
      (∀ l h, RChart.rval (st.grants l) h ≤
        RChart.rval ((rNext G A k st d newCells rnd).grants l) h) ∧
      (∀ i, (1 - 4 * prmA k - prmGamma k) * stU k st i ≤
        RChart.rval ((rNext G A k st d newCells rnd).grants (st.M i)) i -
          RChart.rval (st.grants (st.M i)) i) := by
  obtain ⟨hA, -, hJ1, -, -, hS, hP, -, hγ, -, hδ, -, -⟩ := prm_basic k (by omega)
  obtain ⟨hu', hrsum⟩ := rs_grid d hk hcard pf hgrid
  have hcirc := rs_circOK hk hcard hinv pf hu'
  have hgr := fun i => rs_grant hk hcard hinv pf hu' hcirc rnd hrnd i
  have hpm := rs_optMatch G (stTable A k (rMid G A k st d newCells rnd)) st.M hinv.pm
  obtain ⟨hok, hdisj, hcov⟩ := next_pieces hinv pf hgrid (rWd G A k st d newCells rnd)
    (rGr G A k st d newCells rnd) (fun i => (hgr i).1) (fun i => (hgr i).2.1)
    (fun i => (hgr i).2.2.1) (fun i => (hgr i).2.2.2.1)
    (optMatch G (stTable A k (rMid G A k st d newCells rnd)) st.M)
  have htab : stTable A k (rMid G A k st d newCells rnd) = fun h l =>
      ((A h l + RChart.rval (st.grants l) h) +
        RChart.rval (rGr G A k st d newCells rnd (st.M.symm l)) h) /
        gridU k (roundPre k st d).T' newCells h := by
    funext h l
    simp only [stTable, stU, stCs, gridU, rMid, RChart.rval_append, add_assoc]
  have hne : G.perfectMatchings.Nonempty := ⟨st.M, G.mem_perfectMatchings.mpr hinv.pm⟩
  have hq_supp : G.IsSupportingSubsidy (stTable A k st) st.M (stQ G A k st) :=
    BipOpenGraph.isSupportingSubsidy_minSubsidy hne _ (G.mem_perfectMatchings.mpr hinv.pm)
      (rs_opt_eq_max G _ st.M hinv.pm hinv.opt)
  have hπ : 0 < prmPi k := by unfold prmPi; positivity
  have hdd0 : ∀ i, 0 ≤ rs_dd G A k st d newCells i := by
    intro i
    have hr0 : 0 ≤ rR k st d newCells i := (div_pos (pf.u_pos i) (hu' i)).le
    rcases (hgr i).2.2.2.2.2.2.1 with ⟨-, h1, -⟩ | ⟨-, h2⟩
    · exact le_trans (mul_nonneg hS.le hr0) h1
    · rw [h2]; have := mul_nonneg hS.le (by linarith : (0 : ℝ) ≤ prmJ k); linarith
  refine ⟨⟨hok, hdisj, hcov, fun h => (pf.T'_eq h).trans (hgrid.sum_rval h).symm, pf.T'_pos,
    hgrid.cost, hpm.1, hpm.2, fun l => ?_, fun h => rs_decayT hk hinv pf h,
    fun h => rs_decayL hk hinv (rWd G A k st d newCells rnd)
      (fun h' => rs_wd_sum hk hcard hinv pf hu' hcirc rnd hrnd h') h⟩, fun l h => ?_, fun i => ?_⟩
  · have hsp := support_propagates G k hk hcard st.M hinv.pm
      (fun h l => A h l + RChart.rval (st.grants l) h) (stU k st)
      (gridU k (roundPre k st d).T' newCells) pf.u_pos hu' (stQ G A k st) hq_supp hinv.subsidy
      (fun h i => RChart.rval (rGr G A k st d newCells rnd i) h) (rs_dd G A k st d newCells)
      (fun i => (hgr i).2.2.2.2.1) (fun h i => (hgr i).2.2.2.2.2.1 h)
      (fun i => (hgr i).2.2.2.2.2.2.1) hrsum
      (optMatch G (stTable A k (rMid G A k st d newCells rnd)) st.M) hpm.1
      (by rw [← htab]; exact hpm.2) l
    show G.minSubsidy (stTable A k (rMid G A k st d newCells rnd))
      (optMatch G (stTable A k (rMid G A k st d newCells rnd)) st.M) l ≤ prmA k / 20
    generalize optMatch G (stTable A k (rMid G A k st d newCells rnd)) st.M = M' at hsp ⊢
    rw [htab]
    exact hsp
  · show RChart.rval (st.grants l) h ≤
      RChart.rval (st.grants l ++ rGr G A k st d newCells rnd (st.M.symm l)) h
    rw [RChart.rval_append]
    linarith [(hgr (st.M.symm l)).2.1.rval_nonneg h]
  · show (1 - 4 * prmA k - prmGamma k) * stU k st i ≤
      RChart.rval (st.grants (st.M i) ++ rGr G A k st d newCells rnd (st.M.symm (st.M i))) i -
        RChart.rval (st.grants (st.M i)) i
    rw [RChart.rval_append, Equiv.symm_apply_apply]
    have hown := (hgr i).2.2.2.2.1
    have hq0 : 0 ≤ stQ G A k st (st.M i) := BipOpenGraph.minSubsidy_nonneg _ _ _ _
    have hu0 := pf.u_pos i
    have := mul_le_mul_of_nonneg_right (by linarith [hdd0 i] :
      1 - 4 * prmA k - prmGamma k ≤
        1 - 4 * prmA k + stQ G A k st (st.M i) + rs_dd G A k st d newCells i - prmGamma k)
      hu0.le
    linarith

/-- One round keeps the invariant (with `t + 1`), only adds to the grants, and gives each title
`M(i)` a new grant worth at least `(1 − 4a − γ) u_i` to `i`, within the round budget. -/
theorem spec_roundStep {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k) {t : ℕ}
    {st : PState Buyer Title} (hinv : RoundInv V rd G A k bank t st) :
    Spec V (fun st' => RoundInv V rd G A k bank (t + 1) st' ∧
        (∀ l h, RChart.rval (st.grants l) h ≤ RChart.rval (st'.grants l) h) ∧
        (∀ i, (1 - 4 * prmA k - prmGamma k) * stU k st i ≤
          RChart.rval (st'.grants (st.M i)) i - RChart.rval (st.grants (st.M i)) i))
      (roundBudget k) (roundStep rd G A k d st) := by
  have pf := roundPre_facts rd G A k bank d hk hcard hinv
  obtain ⟨hA, -, hJ1, -, -, -, hP, -, -, -, hδ, -, -⟩ := prm_basic k (by omega)
  unfold roundStep
  refine spec_bind_le
    (q₂ := ⌊2 * (k : ℝ) / (prmA k * prmJ k)⌋₊ * (2 * k * k * roundLevels k))
    (spec_buildGrid rd hP hδ pf.blocks_ok pf.blocks_disj pf.T'_eq pf.T'_pos)
    (fun newCells hgrid => ?_) ?_
  · obtain ⟨hu', hrsum⟩ := rs_grid d hk hcard pf hgrid
    have hcnt : (allRows : List Buyer).countP
        (fun i => decide (prmJ k < rR k st d newCells i)) ≤ ⌊2 * (k : ℝ) / (prmA k * prmJ k)⌋₊ := by
      have := rs_countP_le (rR k st d newCells) (prmJ k) (2 * k / prmA k) (by linarith)
        (fun i => (div_pos (pf.u_pos i) (hu' i)).le) hrsum
      rwa [div_div] at this
    refine spec_bind_le (q₂ := 0) (rs_spec_rRound hk hcard hinv pf hu')
      (fun rnd hrnd => .pure (rs_post hk hcard hinv pf hgrid rnd hrnd)) ?_
    rw [add_zero]
    apply Nat.mul_le_mul hcnt
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard) hcard)
      (le_refl (roundLevels k))
    exact this
  · unfold roundBudget
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard) (rs_gridNm_mono hcard hP hδ)

end RS2

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-- Powers of `x = k^{1/16}` as real powers of `k`. -/
theorem bud_rpow (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ m = (k : ℝ) ^ ((m : ℝ) / 16) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
  congr 1; ring

/-- All powers of `k` that occur, written with `x = k^{1/16}`. -/
theorem bud_x (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ (k : ℝ) ^ ((1 : ℝ) / 16) ∧
    (k : ℝ) = ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 16 ∧
    (k : ℝ) ^ ((1 : ℝ) / 4) = ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 ∧
    Real.sqrt k = ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 8 ∧
    (k : ℝ) ^ (-(1 : ℝ) / 16) = ((k : ℝ) ^ ((1 : ℝ) / 16))⁻¹ ∧
    (k : ℝ) ^ ((45 : ℝ) / 16) = ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 45 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  refine ⟨Real.one_le_rpow hk1 (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · rw [bud_rpow k hk]; norm_num
  · rw [bud_rpow k hk]; norm_num
  · rw [bud_rpow k hk, Real.sqrt_eq_rpow]; norm_num
  · rw [← Real.rpow_neg hk0.le]; congr 1; ring
  · rw [bud_rpow k hk]; norm_num

/-- `y/(1+y) ≤ log(1+y)`. -/
theorem bud_log_one_add (y : ℝ) (hy : 0 ≤ y) : y / (1 + y) ≤ Real.log (1 + y) := by
  have h1 : 0 < 1 + y := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
  linarith

/-- `log 2 ≤ log(2k)` and `1 ≤ 2 log(2k)`. -/
theorem bud_log_ge (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ Real.log (2 * k) ∧ 1 ≤ 2 * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
  have := Real.log_two_gt_d9
  constructor <;> linarith

/-- `1/P ≤ 2·10¹¹ x^{13}`. -/
theorem bud_Pinv (k : ℕ) (hk : 1 ≤ k) :
    1 / prmP k ≤ 2 * 10 ^ 11 * ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 13 := by
  obtain ⟨hx1, -, e4, e8, em, -⟩ := bud_x k hk
  obtain ⟨-, -, hJ1, -, hJ3, -⟩ := prm_basic k hk
  set x := (k : ℝ) ^ ((1 : ℝ) / 16) with hx
  have hx0 : 0 < x := by linarith
  have e : 1 / prmP k = 10 ^ 11 * prmJ k * x ^ 9 := by
    unfold prmP prmA
    rw [em, e8]
    have : 0 < prmJ k := by linarith
    field_simp
  rw [e4] at hJ3
  rw [e]
  have : 0 < x ^ 9 := by positivity
  calc 10 ^ 11 * prmJ k * x ^ 9 ≤ 10 ^ 11 * (2 * x ^ 4) * x ^ 9 := by gcongr
    _ = 2 * 10 ^ 11 * x ^ 13 := by ring

/-- `log(2^a k^m) ≤ (a + m) log(2k)`. -/
theorem bud_log_pow_le (k : ℕ) (hk : 1 ≤ k) (a m : ℕ) :
    Real.log (2 ^ a * (k : ℝ) ^ m) ≤ (a + m) * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
  have hk2 : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left h2 ha
  have := mul_le_mul_of_nonneg_left hk2 hm
  linarith

/-- `2k · gridNm ≤ 6·10¹³ x^{45} log(2k)`. -/
theorem bud_first_le (k : ℕ) (hk : 1 ≤ k) :
    (2 * k * gridNm k (prmP k) (prmDelta k) : ℝ) ≤
      6 * 10 ^ 13 * ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 45 * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hPinv := bud_Pinv k hk
  obtain ⟨hL0, -⟩ := bud_log_ge k hk
  obtain ⟨hx1, ek, -, -, -, -⟩ := bud_x k hk
  obtain ⟨hA, hA1, -, -, -, -, hP, hPa, -, -, hδ, -, -⟩ := prm_basic k hk
  set x := (k : ℝ) ^ ((1 : ℝ) / 16) with hx
  have hx0 : 0 < x := by linarith
  have hP1 : prmP k ≤ 1 := by
    have : prmA k / 10 ^ 6 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    linarith
  -- `log(1 + P/2) ≥ P/3`
  have hlP : prmP k / 3 ≤ Real.log (1 + prmP k / 2) := by
    have h := bud_log_one_add (prmP k / 2) (by linarith)
    refine le_trans ?_ h
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hlP0 : 0 < Real.log (1 + prmP k / 2) := by linarith
  -- `log((1+δ)/δ) ≤ 42 log(2k)`
  have hd : (1 + prmDelta k) / prmDelta k ≤ 2 ^ 40 * (k : ℝ) ^ 2 := by
    have e : (1 + prmDelta k) / prmDelta k = 1 + 4 * k * (1 / prmP k) := by
      unfold prmDelta
      field_simp
      ring
    rw [e]
    have h29 : x ^ 29 ≤ x ^ 32 := pow_le_pow_right₀ hx1 (by norm_num)
    have h1 : 1 ≤ x ^ 32 := one_le_pow₀ hx1
    calc 1 + 4 * (k : ℝ) * (1 / prmP k) ≤ 1 + 4 * (k : ℝ) * (2 * 10 ^ 11 * x ^ 13) := by gcongr
      _ = 1 + 8 * 10 ^ 11 * x ^ 29 := by rw [ek]; ring
      _ ≤ 2 ^ 40 * x ^ 32 := by linarith
      _ = 2 ^ 40 * (k : ℝ) ^ 2 := by rw [ek]; ring
  have hd1 : 1 ≤ (1 + prmDelta k) / prmDelta k := by
    rw [le_div_iff₀ hδ]; linarith
  have hLd : Real.log ((1 + prmDelta k) / prmDelta k) ≤ 42 * Real.log (2 * k) := by
    have h1 := Real.log_le_log (by linarith) hd
    have h2 := bud_log_pow_le k hk 40 2
    norm_num at h2
    linarith
  have hLd0 : 0 ≤ Real.log ((1 + prmDelta k) / prmDelta k) := Real.log_nonneg hd1
  have hG : (gridNm k (prmP k) (prmDelta k) : ℝ) ≤
      126 * (k : ℝ) * Real.log (2 * k) * (1 / prmP k) := by
    unfold gridNm
    refine (Nat.floor_le (div_nonneg (mul_nonneg hk0.le hLd0) hlP0.le)).trans ?_
    calc (k : ℝ) * Real.log ((1 + prmDelta k) / prmDelta k) / Real.log (1 + prmP k / 2)
        ≤ (k : ℝ) * (42 * Real.log (2 * k)) / (prmP k / 3) := by gcongr
      _ = 126 * (k : ℝ) * Real.log (2 * k) * (1 / prmP k) := by field_simp; ring
  have hG' : (gridNm k (prmP k) (prmDelta k) : ℝ) ≤
      126 * (k : ℝ) * Real.log (2 * k) * (2 * 10 ^ 11 * x ^ 13) := hG.trans (by gcongr)
  have hQ : 0 ≤ x ^ 45 * Real.log (2 * k) := by positivity
  calc (2 * k * gridNm k (prmP k) (prmDelta k) : ℝ)
      = 2 * (k : ℝ) * (gridNm k (prmP k) (prmDelta k) : ℝ) := by ring
    _ ≤ 2 * (k : ℝ) * (126 * (k : ℝ) * Real.log (2 * k) * (2 * 10 ^ 11 * x ^ 13)) := by gcongr
    _ = 504 * 10 ^ 11 * (x ^ 45 * Real.log (2 * k)) := by rw [ek]; ring
    _ ≤ 6 * 10 ^ 13 * (x ^ 45 * Real.log (2 * k)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hQ
    _ = 6 * 10 ^ 13 * x ^ 45 * Real.log (2 * k) := by ring

/-- `⌊2k/(aJ)⌋₊ ≤ 2·10⁵ x^{13}`. -/
theorem bud_floor_le (k : ℕ) (hk : 1 ≤ k) :
    (⌊2 * (k : ℝ) / (prmA k * prmJ k)⌋₊ : ℝ) ≤ 2 * 10 ^ 5 * ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 13 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hx1, ek, e4, -, em, -⟩ := bud_x k hk
  obtain ⟨hA, -, hJ1, hJ2, -, -⟩ := prm_basic k hk
  set x := (k : ℝ) ^ ((1 : ℝ) / 16) with hx
  have hx0 : 0 < x := by linarith
  have hAJ : 0 < prmA k * prmJ k := mul_pos hA (by linarith)
  refine (Nat.floor_le (div_nonneg (by linarith) hAJ.le)).trans ?_
  rw [div_le_iff₀ hAJ]
  rw [e4] at hJ2
  have e : 2 * 10 ^ 5 * x ^ 13 * (prmA k * prmJ k) = 2 * x ^ 12 * prmJ k := by
    unfold prmA
    rw [em]
    field_simp
  rw [e, ek]
  have : 0 < x ^ 12 := by positivity
  calc 2 * x ^ 16 = 2 * x ^ 12 * x ^ 4 := by ring
    _ ≤ 2 * x ^ 12 * prmJ k := by gcongr

/-- `roundLevels k ≤ 202 log(2k)`. -/
theorem bud_roundLevels_le (k : ℕ) (hk : 1 ≤ k) :
    (roundLevels k : ℝ) ≤ 202 * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hL0, hL1⟩ := bud_log_ge k hk
  obtain ⟨hx1, ek, -, -, em, -⟩ := bud_x k hk
  set x := (k : ℝ) ^ ((1 : ℝ) / 16) with hx
  have hx0 : 0 < x := by linarith
  have hxk : x ≤ k := by
    rw [ek]
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 16 := pow_le_pow_right₀ hx1 (by norm_num)
  have e : (k : ℝ) ^ 2 / prmGamma k = 10 ^ 11 * (k : ℝ) ^ 12 * x := by
    unfold prmGamma prmA
    rw [em]
    field_simp
  have hk12 : 1 ≤ (k : ℝ) ^ 12 := one_le_pow₀ hk1
  have hg1 : 1 ≤ (k : ℝ) ^ 2 / prmGamma k := by
    rw [e]
    have : 1 ≤ (k : ℝ) ^ 12 * x := one_le_mul_of_one_le_of_one_le hk12 hx1
    linarith
  have hg2 : (k : ℝ) ^ 2 / prmGamma k ≤ 2 ^ 37 * (k : ℝ) ^ 13 := by
    rw [e]
    calc 10 ^ 11 * (k : ℝ) ^ 12 * x ≤ 10 ^ 11 * (k : ℝ) ^ 12 * k := by gcongr
      _ = 10 ^ 11 * (k : ℝ) ^ 13 := by ring
      _ ≤ 2 ^ 37 * (k : ℝ) ^ 13 := by gcongr; norm_num
  have hlg : Real.log ((k : ℝ) ^ 2 / prmGamma k) ≤ 50 * Real.log (2 * k) := by
    have h1 := Real.log_le_log (by linarith) hg2
    have h2 := bud_log_pow_le k hk 37 13
    norm_num at h2
    linarith
  have hlg0 : 0 ≤ Real.log ((k : ℝ) ^ 2 / prmGamma k) := Real.log_nonneg hg1
  have h43 : 1 / 4 ≤ Real.log (4 / 3) := by
    have h := bud_log_one_add (1 / 3) (by norm_num)
    norm_num at h ⊢
    linarith
  have h430 : 0 < Real.log (4 / 3) := by linarith
  unfold roundLevels
  have hc := Nat.ceil_lt_add_one (div_nonneg hlg0 h430.le)
  have hq : Real.log ((k : ℝ) ^ 2 / prmGamma k) / Real.log (4 / 3) ≤ 200 * Real.log (2 * k) := by
    rw [div_le_iff₀ h430]
    have := mul_le_mul_of_nonneg_left h43 (by linarith : 0 ≤ 200 * Real.log (2 * k))
    linarith
  linarith

/-- `roundBudget k ≤ 7·10¹³ x^{45} log(2k)`. -/
theorem bud_roundBudget_le (k : ℕ) (hk : 1 ≤ k) :
    (roundBudget k : ℝ) ≤ 7 * 10 ^ 13 * ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 45 * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := bud_first_le k hk
  have h2 := bud_floor_le k hk
  have h3 := bud_roundLevels_le k hk
  obtain ⟨hL0, -⟩ := bud_log_ge k hk
  obtain ⟨hx1, ek, -, -, -, -⟩ := bud_x k hk
  set x := (k : ℝ) ^ ((1 : ℝ) / 16) with hx
  have hx0 : 0 < x := by linarith
  have hk' : (k : ℝ) ≤ x ^ 16 := ek.le
  unfold roundBudget
  push_cast at h1 ⊢
  have hR : (⌊2 * (k : ℝ) / (prmA k * prmJ k)⌋₊ : ℝ) * (2 * k * k * roundLevels k) ≤
      (2 * 10 ^ 5 * x ^ 13) * (2 * x ^ 16 * x ^ 16 * (202 * Real.log (2 * k))) := by
    gcongr
  have e : (2 * 10 ^ 5 * x ^ 13) * (2 * x ^ 16 * x ^ 16 * (202 * Real.log (2 * k))) =
      808 * 10 ^ 5 * (x ^ 45 * Real.log (2 * k)) := by ring
  have hQ : 0 ≤ x ^ 45 * Real.log (2 * k) := by positivity
  have e2 : 6 * 10 ^ 13 * x ^ 45 * Real.log (2 * k) = 6 * 10 ^ 13 * (x ^ 45 * Real.log (2 * k)) := by
    ring
  have e3 : 7 * 10 ^ 13 * x ^ 45 * Real.log (2 * k) = 7 * 10 ^ 13 * (x ^ 45 * Real.log (2 * k)) := by
    ring
  rw [e3]
  rw [e2] at h1
  linarith

/-- Query bound: `O((b + 1) k^{45/16} log(2k))`. -/
theorem b1Budget_bound : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 < b →
    (b1Budget k b : ℝ) ≤ C * (b + 1) * (k : ℝ) ^ ((45 : ℝ) / 16) * Real.log (2 * k) := by
  refine ⟨4 * 10 ^ 15, by norm_num, fun k hk b hb => ?_⟩
  have h1 := bud_first_le k hk
  have h2 := bud_roundBudget_le k hk
  obtain ⟨-, hN⟩ := numRounds_pos b hb
  obtain ⟨hL0, -⟩ := bud_log_ge k hk
  obtain ⟨hx1, -, -, -, -, e45⟩ := bud_x k hk
  rw [e45]
  set x := (k : ℝ) ^ ((1 : ℝ) / 16) with hx
  have hx0 : 0 < x := by linarith
  set Q := x ^ 45 * Real.log (2 * k) with hQdef
  have hQ : 0 ≤ Q := by positivity
  have e1 : 6 * 10 ^ 13 * x ^ 45 * Real.log (2 * k) = 6 * 10 ^ 13 * Q := by rw [hQdef]; ring
  have e2 : 7 * 10 ^ 13 * x ^ 45 * Real.log (2 * k) = 7 * 10 ^ 13 * Q := by rw [hQdef]; ring
  have e3 : 4 * 10 ^ 15 * (b + 1) * x ^ 45 * Real.log (2 * k) = 4 * 10 ^ 15 * ((b + 1) * Q) := by
    rw [hQdef]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  have hNR : (numRounds b : ℝ) * (roundBudget k : ℝ) ≤ 51 * (b + 1) * (7 * 10 ^ 13 * Q) :=
    mul_le_mul hN h2 (Nat.cast_nonneg _) (by linarith)
  have hbQ : Q ≤ (b + 1) * Q := le_mul_of_one_le_left hQ (by linarith)
  have e4 : 51 * (b + 1) * (7 * 10 ^ 13 * Q) = 357 * 10 ^ 13 * ((b + 1) * Q) := by ring
  unfold b1Budget
  push_cast at h1 ⊢
  linarith

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound.PriceGrid

open Set MeasureTheory LeanCubic.UpperBound.RWTree

/-! ### J. Lemma B.1 -/

section Main

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

/-- Iterated rounds keep the invariant and only add to the grants. -/
theorem main_runRounds {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (d : Buyer) (hk : 2 ≤ k) (hcard : Fintype.card Buyer ≤ k) :
    ∀ (m t : ℕ) (st : PState Buyer Title), RoundInv V rd G A k bank t st →
      Spec V (fun st' => RoundInv V rd G A k bank (t + m) st' ∧
          ∀ l h, RChart.rval (st.grants l) h ≤ RChart.rval (st'.grants l) h)
        (m * roundBudget k) (runRounds rd G A k d m st)
  | 0, t, st, hinv => by
      simp only [runRounds]
      exact .pure ⟨hinv, fun _ _ => le_rfl⟩
  | m + 1, t, st, hinv => by
      simp only [runRounds]
      have e : t + 1 + m = t + (m + 1) := by omega
      refine spec_bind_le (spec_roundStep rd G A k bank d hk hcard hinv)
        (fun st' hst' => (main_runRounds rd G A k bank d hk hcard m (t + 1) st' hst'.1).mono_post
          (fun st'' h => ⟨e ▸ h.1, fun l h' => (hst'.2.1 l h').trans (h.2 l h')⟩))
        (by rw [Nat.succ_mul]; omega)

/-- Facts on `optMatch` when `G` has a perfect matching. -/
theorem main_optMatch (G : BipOpenGraph Buyer Title) (S : Buyer → Title → ℝ)
    {M₀ : Buyer ≃ Title} (hM₀ : G.IsPerfectMatching M₀) :
    G.IsPerfectMatching (optMatch G S M₀) ∧
      ∀ M' : Buyer ≃ Title, G.IsPerfectMatching M' →
        BipOpenGraph.matchingScore S M' ≤ BipOpenGraph.matchingScore S (optMatch G S M₀) := by
  have hne : G.perfectMatchings.Nonempty := ⟨M₀, BipOpenGraph.mem_perfectMatchings.mpr hM₀⟩
  have h := (G.exists_max_matching hne S).choose_spec
  have he : optMatch G S M₀ = (G.exists_max_matching hne S).choose := by
    unfold optMatch; rw [dite_eq_left hne]
  rw [he]
  refine ⟨BipOpenGraph.mem_perfectMatchings.mp h.1, fun M' hM' => ?_⟩
  rw [h.2]
  exact G.matchingScore_le_maxMatchingScore hne S (BipOpenGraph.mem_perfectMatchings.mpr hM')

/-- An optimal perfect matching is supported by its minimal subsidies. -/
theorem main_support_min (G : BipOpenGraph Buyer Title) (S : Buyer → Title → ℝ)
    {M : Buyer ≃ Title} (hM : G.IsPerfectMatching M)
    (hopt : ∀ M' : Buyer ≃ Title, G.IsPerfectMatching M' →
      BipOpenGraph.matchingScore S M' ≤ BipOpenGraph.matchingScore S M) :
    G.IsSupportingSubsidy S M (G.minSubsidy S M) := by
  have hne : G.perfectMatchings.Nonempty := ⟨M, BipOpenGraph.mem_perfectMatchings.mpr hM⟩
  refine isSupportingSubsidy_minSubsidy hne S (BipOpenGraph.mem_perfectMatchings.mpr hM) ?_
  refine le_antisymm (G.matchingScore_le_maxMatchingScore hne S
    (BipOpenGraph.mem_perfectMatchings.mpr hM)) ?_
  exact Finset.sup'_le hne _ fun M' hM' => hopt M' (BipOpenGraph.mem_perfectMatchings.mp hM')

/-- `gridNm` is monotone in the number of rows. -/
theorem main_gridNm_mono {p q : ℕ} (hpq : p ≤ q) {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    gridNm p P δ ≤ gridNm q P δ := by
  unfold gridNm
  apply Nat.floor_mono
  have h1 : 0 ≤ Real.log ((1 + δ) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h2 : 0 < Real.log (1 + P / 2) := Real.log_pos (by linarith)
  apply div_le_div_of_nonneg_right _ h2.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) h1

/-- Facts on the pieces of a state from the invariant. -/
theorem main_pieces {V : Fin n → CakeValuation} {rd : Buyer → Fin n}
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {k : ℕ} {bank : RChart Buyer} {t : ℕ}
    {st : PState Buyer Title} (hinv : RoundInv V rd G A k bank t st) :
    (∀ l, RChart.OK V rd (st.grants l)) ∧
    (∀ c ∈ st.cells, RChart.OK V rd c.2) ∧
    RChart.OK V rd (RChart.join (st.cells.map Prod.snd)) ∧
    RChart.OK V rd st.Lprev ∧
    (∀ l l', l ≠ l' → Disjoint (RChart.toSet (st.grants l)) (RChart.toSet (st.grants l'))) ∧
    (∀ l, Disjoint (RChart.toSet (st.grants l))
      (RChart.toSet (RChart.join (st.cells.map Prod.snd)))) ∧
    (∀ l, Disjoint (RChart.toSet (st.grants l)) (RChart.toSet st.Lprev)) ∧
    Disjoint (RChart.toSet (RChart.join (st.cells.map Prod.snd))) (RChart.toSet st.Lprev) := by
  have hd := hinv.disj
  unfold stPieces at hd
  rw [List.pairwise_append, List.pairwise_append] at hd
  obtain ⟨⟨hgg, hcc, hgc⟩, -, hL⟩ := hd
  have hok := hinv.ok
  unfold stPieces at hok
  have hgmem : ∀ l, st.grants l ∈ (allRows : List Title).map st.grants :=
    fun l => List.mem_map_of_mem (mem_allRows l)
  have hgOK : ∀ l, RChart.OK V rd (st.grants l) := fun l =>
    hok _ (List.mem_append_left _ (List.mem_append_left _ (hgmem l)))
  have hcOK : ∀ C ∈ st.cells.map Prod.snd, RChart.OK V rd C := fun C hC =>
    hok _ (List.mem_append_left _ (List.mem_append_right _ hC))
  have hLOK : RChart.OK V rd st.Lprev := hok _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨hgOK, fun c hc => hcOK _ (List.mem_map_of_mem hc), RChart.ok_join hcOK hcc, hLOK,
    ?_, ?_, ?_, ?_⟩
  · intro l l' hne
    rw [List.pairwise_map] at hgg
    have : Std.Symm (fun a b : Title =>
        Disjoint (RChart.toSet (st.grants a)) (RChart.toSet (st.grants b))) :=
      ⟨fun _ _ h => h.symm⟩
    exact hgg.forall (mem_allRows l) (mem_allRows l') hne
  · intro l
    rw [RChart.toSet_join, Set.disjoint_iUnion₂_right]
    exact fun C hC => hgc _ (hgmem l) C hC
  · intro l
    exact hL _ (List.mem_append_left _ (hgmem l)) _ (List.mem_singleton_self _)
  · rw [RChart.toSet_join, Set.disjoint_iUnion₂_left]
    exact fun C hC => hL C (List.mem_append_right _ hC) _ (List.mem_singleton_self _)

/-- The final allocation: accuracy, and each title keeps at least its grants. -/
theorem main_final {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ) (bank : RChart Buyer)
    (d : Buyer) (hb : 0 < b) (hk : 2 ≤ k) {st : PState Buyer Title}
    (hinv : RoundInv V rd G A k bank (numRounds b) st) :
    AccPost V rd G A k b bank (finalize st d) ∧
      ∀ l i, RChart.rval (st.grants l) i ≤
        (V (rd i)).val (RChart.toSet ((finalize st d).1 l)) := by
  obtain ⟨hgOK, hcOK, hJOK, hLOK, hgg, hgJ, hgL, hJL⟩ := main_pieces hinv
  set J := RChart.join (st.cells.map Prod.snd) with hJdef
  have hout : ∀ l, (finalize st d).1 l =
      if l = st.M d then st.grants l ++ J ++ st.Lprev else st.grants l := fun l => rfl
  have hOK : ∀ l, RChart.OK V rd ((finalize st d).1 l) := by
    intro l
    rw [hout]
    split_ifs
    · refine ((hgOK l).append hJOK (hgJ l)).append hLOK ?_
      rw [RChart.toSet_append, Set.disjoint_union_left]
      exact ⟨hgL l, hJL⟩
    · exact hgOK l
  have hJval : ∀ i, RChart.rval J i = st.T i := by
    intro i
    rw [hJdef, RChart.rval_join, hinv.T_eq i, List.map_map]
    rfl
  have hval : ∀ l i, (V (rd i)).val (RChart.toSet ((finalize st d).1 l)) =
      RChart.rval ((finalize st d).1 l) i := fun l i => (hOK l).val_eq i
  have hup : ∀ l i, RChart.rval ((finalize st d).1 l) i ≤
      RChart.rval (st.grants l) i + (st.T i + RChart.rval st.Lprev i) := by
    intro l i
    rw [hout]
    split_ifs
    · simp only [RChart.rval_append, hJval]; linarith
    · linarith [hinv.T_pos i, hLOK.rval_nonneg i]
  have hlow : ∀ l i, RChart.rval (st.grants l) i ≤ RChart.rval ((finalize st d).1 l) i := by
    intro l i
    rw [hout]
    split_ifs
    · simp only [RChart.rval_append, hJval]; linarith [hinv.T_pos i, hLOK.rval_nonneg i]
    · exact le_rfl
  refine ⟨⟨fun l => ⟨hOK l, (hOK l).isCakeBundle⟩, ?_, ?_, hinv.pm, ?_⟩,
    fun l i => (hlow l i).trans_eq (hval l i).symm⟩
  · -- pairwise disjoint
    intro l l' hne
    rw [hout, hout]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · simp only [RChart.toSet_append, Set.disjoint_union_left]
      exact ⟨⟨hgg l l' hne, (hgJ l').symm⟩, (hgL l').symm⟩
    · simp only [RChart.toSet_append, Set.disjoint_union_right]
      exact ⟨⟨hgg l l' hne, hgJ l⟩, hgL l⟩
    · exact hgg l l' hne
  · -- coverage
    intro _
    rw [← hinv.cover]
    ext x
    simp only [Set.mem_iUnion, stPieces, List.mem_append, List.mem_map, List.mem_singleton,
      exists_prop]
    constructor
    · rintro ⟨l, hx⟩
      rw [hout] at hx
      split_ifs at hx
      · simp only [RChart.toSet_append, Set.mem_union] at hx
        rcases hx with (hx | hx) | hx
        · exact ⟨_, Or.inl (Or.inl ⟨l, mem_allRows l, rfl⟩), hx⟩
        · rw [hJdef, RChart.toSet_join] at hx
          simp only [Set.mem_iUnion, exists_prop] at hx
          obtain ⟨C, hC, hx⟩ := hx
          exact ⟨C, Or.inl (Or.inr (List.mem_map.mp hC)), hx⟩
        · exact ⟨_, Or.inr rfl, hx⟩
      · exact ⟨_, Or.inl (Or.inl ⟨l, mem_allRows l, rfl⟩), hx⟩
    · rintro ⟨C, hC, hx⟩
      have hMd : (finalize st d).1 (st.M d) = st.grants (st.M d) ++ J ++ st.Lprev := by
        rw [hout, ite_eq_left rfl]
      rcases hC with (⟨l, -, rfl⟩ | hC) | rfl
      · by_cases hl : l = st.M d
        · refine ⟨st.M d, ?_⟩
          rw [hMd, RChart.toSet_append, RChart.toSet_append]
          exact Or.inl (Or.inl (hl ▸ hx))
        · refine ⟨l, ?_⟩
          rw [hout, ite_eq_right hl]; exact hx
      · refine ⟨st.M d, ?_⟩
        rw [hMd, RChart.toSet_append, RChart.toSet_append, hJdef, RChart.toSet_join]
        refine Or.inl (Or.inr ?_)
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨C, List.mem_map.mpr hC, hx⟩
      · refine ⟨st.M d, ?_⟩
        rw [hMd, RChart.toSet_append]
        exact Or.inr hx
  · -- open shortfall
    intro i l hil
    have h2 : (finalize st d).2 = st.M := rfl
    rw [h2, hval, hval]
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hA, -, -, -, -, -, hP, hPA, -, -, hδ, hxi, -⟩ := prm_basic k hk1
    have hA1 := (prm_basic k hk1).2.1
    have hTpos := hinv.T_pos i
    have hcs : ∀ c ∈ stCs st, ∀ h, 0 ≤ c h := by
      intro c hc h
      simp only [stCs, cellVals, List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact div_nonneg ((hcOK c' hc').rval_nonneg h) (hinv.T_pos h).le
    have hsum : ((stCs st).map (fun c => c i)).sum = 1 := by
      simp only [stCs, cellVals, List.map_map, Function.comp_def, nv]
      simp_rw [div_eq_mul_inv]
      rw [List.sum_map_mul_right, ← hinv.T_eq i, mul_inv_cancel₀ hTpos.ne']
    have hu0 : 0 < eqU (stCs st) (prmDelta k) i := eqU_pos _ _ hcs hδ i
    have hu1 : eqU (stCs st) (prmDelta k) i ≤ 1 + prmDelta k := by
      have := eqU_le_sum _ _ hcs hδ i; rwa [hsum] at this
    have hu : 0 < stU k st i := mul_pos hu0 hTpos
    have hule : stU k st i ≤ (1 + prmDelta k) * st.T i :=
      mul_le_mul_of_nonneg_right hu1 hTpos.le
    have hδ1 : prmDelta k ≤ 1 := by
      have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      unfold prmDelta
      rw [div_le_iff₀ (by positivity)]
      linarith
    -- support of the final matching
    have hsupp := main_support_min G (stTable A k st) hinv.pm hinv.opt
    have hs := hsupp.2 i l hil
    have hq0 := hsupp.1 l
    have hq20 : G.minSubsidy (stTable A k st) st.M (st.M i) ≤ prmA k / 20 :=
      hinv.subsidy (st.M i)
    simp only [stTable] at hs
    have hkey : A i l + RChart.rval (st.grants l) i ≤
        A i (st.M i) + RChart.rval (st.grants (st.M i)) i + prmA k / 20 * stU k st i := by
      have h3 : (A i l + RChart.rval (st.grants l) i) / stU k st i ≤
          (A i (st.M i) + RChart.rval (st.grants (st.M i)) i) / stU k st i + prmA k / 20 := by
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hu.le
      rwa [add_mul, div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hu.ne'] at h4
    have hau : prmA k / 20 * stU k st i ≤ prmA k / 10 * st.T i := by
      have : prmA k / 20 * stU k st i ≤ prmA k / 20 * ((1 + prmDelta k) * st.T i) :=
        mul_le_mul_of_nonneg_left hule (by positivity)
      have h5 : prmA k / 20 * (prmDelta k * st.T i) ≤ prmA k / 20 * (1 * st.T i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ1 hTpos.le) (by positivity)
      linarith
    -- decay
    have hv0 : 0 ≤ (V (rd i)).val (RChart.toSet bank) := (V (rd i)).val_nonneg _
    obtain ⟨m, hm⟩ : ∃ m, numRounds b = m + 1 :=
      ⟨numRounds b - 1, by have := (numRounds_pos b hb).1; omega⟩
    have hdT := hinv.decayT i
    have hdL := hinv.decayL i
    have hreg := prm_final_regret k hk b hb
    rw [hm, Nat.add_sub_cancel] at hreg
    rw [hm] at hdT hdL
    set c := 2 * Real.sqrt (prmXi k) with hc
    have hc0 : 0 < c := by
      have := Real.sqrt_pos.mpr hxi
      positivity
    have hL' : RChart.rval st.Lprev i ≤ prmXi k * c ^ m * (V (rd i)).val (RChart.toSet bank) := by
      have : c * RChart.rval st.Lprev i ≤
          c * (prmXi k * c ^ m * (V (rd i)).val (RChart.toSet bank)) := by
        calc c * RChart.rval st.Lprev i ≤
            prmXi k * c ^ (m + 1) * (V (rd i)).val (RChart.toSet bank) := hdL
          _ = c * (prmXi k * c ^ m * (V (rd i)).val (RChart.toSet bank)) := by ring
      exact le_of_mul_le_mul_left this hc0
    have hT' : (1 + prmA k / 10) * st.T i ≤
        (1 + prmA k / 10) * (c ^ (m + 1) * (V (rd i)).val (RChart.toSet bank)) :=
      mul_le_mul_of_nonneg_left hdT (by positivity)
    have hfin := mul_le_mul_of_nonneg_right hreg hv0
    have hup' := hup l i
    have hlow' := hlow (st.M i) i
    nlinarith

/-- Everything after the first grid, from the initial invariant: accuracy, and each buyer's final
holding beats her title under the re-optimized first matching plus the first round's grant. -/
theorem main_core {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ) (bank : RChart Buyer)
    (M : Buyer ≃ Title) (d : Buyer) (cells : List (ℕ × RChart Buyer)) (hb : 0 < b) (hk : 2 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hinv : RoundInv V rd G A k bank 0 (firstState G A k bank M cells)) :
    Spec V (fun out => AccPost V rd G A k b bank out ∧
        ∀ i, A i ((firstState G A k bank M cells).M i) +
            (1 - 4 * prmA k - prmGamma k) * stU k (firstState G A k bank M cells) i ≤
          A i (out.2 i) + (V (rd i)).val (RChart.toSet (out.1 (out.2 i))) +
            (k : ℝ) ^ (-b) * (V (rd i)).val (RChart.toSet bank))
      (numRounds b * roundBudget k) (afterFirstGrid rd G A k b bank M d cells) := by
  set st₀ := firstState G A k bank M cells with hst₀
  obtain ⟨m, hm⟩ : ∃ m, numRounds b = m + 1 :=
    ⟨numRounds b - 1, by have := (numRounds_pos b hb).1; omega⟩
  have hrun : Spec V (fun st => RoundInv V rd G A k bank (numRounds b) st ∧
      ∀ i, (1 - 4 * prmA k - prmGamma k) * stU k st₀ i ≤
        RChart.rval (st.grants (st₀.M i)) i)
      (numRounds b * roundBudget k) (runRounds rd G A k d (numRounds b) st₀) := by
    rw [hm]
    simp only [runRounds]
    refine spec_bind_le (spec_roundStep rd G A k bank d hk hcard hinv)
      (fun st₁ h₁ => (main_runRounds rd G A k bank d hk hcard m 1 st₁ h₁.1).mono_post
        (fun st h => ⟨by rw [add_comm]; exact h.1, fun i => ?_⟩))
      (by rw [Nat.succ_mul]; omega)
    have h0 : RChart.rval (st₀.grants (st₀.M i)) i = 0 := by
      simp [hst₀, firstState]
    have := h₁.2.2 i
    rw [h0, sub_zero] at this
    exact this.trans (h.2 _ _)
  unfold afterFirstGrid
  refine spec_bind_le (q₂ := 0) hrun (fun st hst => .pure ?_) (by simp)
  obtain ⟨hacc, hgr⟩ := main_final rd G A k b bank d hb hk hst.1
  refine ⟨hacc, fun i => ?_⟩
  have hedge : (i, st₀.M i) ∈ G.edges := hinv.pm i
  have h1 := hacc.2.2.2.2 i (st₀.M i) hedge
  have h2 := hgr (st₀.M i) i
  have h3 := hst.2 i
  linarith

/-- An optimal perfect matching attains the maximum score. -/
theorem main_opt_eq_max (G : BipOpenGraph Buyer Title) (S : Buyer → Title → ℝ)
    {M : Buyer ≃ Title} (hM : G.IsPerfectMatching M)
    (hopt : ∀ M' : Buyer ≃ Title, G.IsPerfectMatching M' →
      BipOpenGraph.matchingScore S M' ≤ BipOpenGraph.matchingScore S M) :
    BipOpenGraph.matchingScore S M = G.maxMatchingScore
      ⟨M, BipOpenGraph.mem_perfectMatchings.mpr hM⟩ S :=
  le_antisymm (G.matchingScore_le_maxMatchingScore _ S
    (BipOpenGraph.mem_perfectMatchings.mpr hM))
    (Finset.sup'_le _ _ fun M' hM' => hopt M' (BipOpenGraph.mem_perfectMatchings.mp hM'))

/-- The initial invariant after the first grid, given the subsidy bound. -/
theorem main_inv0 {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (M : Buyer ≃ Title) (cells : List (ℕ × RChart Buyer)) (hk : 1 ≤ k)
    (hbank : RChart.OK V rd bank) (hpos : ∀ i, 0 < (V (rd i)).val (RChart.toSet bank))
    (hM : G.IsPerfectMatching M)
    (hgrid : GridOK V rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank] cells)
    (hsub : ∀ l, stQ G A k (firstState G A k bank M cells) l ≤ prmA k / 20) :
    RoundInv V rd G A k bank 0 (firstState G A k bank M cells) where
  ok := by
    intro C hC
    simp only [stPieces, firstState, List.mem_append, List.mem_map, List.mem_singleton] at hC
    rcases hC with (⟨_, _, rfl⟩ | ⟨c, hc, rfl⟩) | rfl
    · exact RChart.ok_nil
    · exact hgrid.ok c hc
    · exact RChart.ok_nil
  disj := by
    simp only [stPieces, firstState]
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => by simp),
      List.pairwise_map.mpr hgrid.disj, ?_⟩,
      List.pairwise_singleton _ _, ?_⟩
    · intro C hC D _
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC
      simp
    · intro C _ D hD
      rw [List.mem_singleton.mp hD]
      simp
  cover := by
    have hcov := hgrid.cover 0 (by simp)
    simp only [List.getElem_cons_zero] at hcov
    rw [hcov]
    ext x
    simp only [stPieces, firstState, Set.mem_iUnion, List.mem_append, List.mem_map,
      List.mem_singleton, exists_prop, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨C, (⟨_, _, rfl⟩ | ⟨c, hc, rfl⟩) | rfl, hx⟩
      · simp at hx
      · have h0 := hgrid.blk_lt c hc
        simp only [List.length_singleton, Nat.lt_one_iff] at h0
        exact ⟨c, ⟨hc, h0⟩, hx⟩
      · simp at hx
    · rintro ⟨c, ⟨hc, -⟩, hx⟩
      exact ⟨c.2, Or.inl (Or.inr ⟨c, hc, rfl⟩), hx⟩
  T_eq := fun h => by
    have := hgrid.sum_rval h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    exact this.symm
  T_pos := fun h => by
    change 0 < RChart.rval bank h
    rw [← hbank.val_eq h]; exact hpos h
  cost := hgrid.cost
  pm := (main_optMatch G (firstTable A k bank M cells) hM).1
  opt := (main_optMatch G (firstTable A k bank M cells) hM).2
  subsidy := hsub
  decayT := fun h => by
    change RChart.rval bank h ≤ _
    rw [pow_zero, one_mul, hbank.val_eq h]
  decayL := fun h => by
    change 2 * Real.sqrt (prmXi k) * RChart.rval [] h ≤ _
    rw [RChart.rval_nil, mul_zero]
    exact mul_nonneg (mul_nonneg (prm_basic k hk).2.2.2.2.2.2.2.2.2.2.2.1.le (pow_nonneg
      (by positivity) _)) ((V (rd h)).val_nonneg _)

/-- Grid utilities of the first grid: positive and at least `v_h(V)/k`. -/
theorem main_firstU {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (bank : RChart Buyer)
    (M : Buyer ≃ Title) (cells : List (ℕ × RChart Buyer)) (hk : 1 ≤ k)
    (hcard : Fintype.card Buyer ≤ k)
    (hbank : RChart.OK V rd bank) (hpos : ∀ i, 0 < (V (rd i)).val (RChart.toSet bank))
    (hgrid : GridOK V rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank] cells)
    (h : Buyer) :
    0 < stU k (firstState G A k bank M cells) h ∧
      (V (rd h)).val (RChart.toSet bank) / k ≤ stU k (firstState G A k bank M cells) h := by
  obtain ⟨hA, hA1, -, -, -, -, hP, hPA, -, -, hδ, -, -⟩ := prm_basic k hk
  have hTpos : ∀ h, 0 < RChart.rval bank h := fun h => by rw [← hbank.val_eq h]; exact hpos h
  have hT : ∀ h, RChart.rval bank h = (cells.map (fun c => RChart.rval c.2 h)).sum := fun h => by
    have := hgrid.sum_rval h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    exact this.symm
  have hcs : ∀ c ∈ cellVals (fun h => RChart.rval bank h) cells, ∀ h, 0 ≤ c h := by
    intro c hc h
    simp only [cellVals, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact div_nonneg ((hgrid.ok c' hc').rval_nonneg h) (hTpos h).le
  have hsum : ∀ h, ((cellVals (fun h => RChart.rval bank h) cells).map (fun c => c h)).sum = 1 := by
    intro h
    simp only [cellVals, List.map_map, Function.comp_def, nv]
    simp_rw [div_eq_mul_inv]
    rw [List.sum_map_mul_right, ← hT h, mul_inv_cancel₀ (hTpos h).ne']
  have hP1 : prmP k ≤ 1 := by
    have : prmA k / 10 ^ 6 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    linarith
  have hcost : ∀ j : Fin (cellVals (fun h => RChart.rval bank h) cells).length, ∀ i,
      (cellVals (fun h => RChart.rval bank h) cells)[j] i ≤
        prmP k / 2 *
          eqU ((cellVals (fun h => RChart.rval bank h) cells).take j) (prmDelta k) i := by
    intro j i
    have hj : (j : ℕ) < cells.length := by
      have := j.2; simp only [cellVals, List.length_map] at this; exact this
    have := hgrid.cost j hj i
    simp only [cellVals, ← List.map_take] at this ⊢
    change (List.map (fun c => nv (fun h => RChart.rval bank h) c.2) cells)[(j : ℕ)] i ≤ _
    rw [List.getElem_map]
    exact this
  set cs := cellVals (fun h => RChart.rval bank h) cells with hcsdef
  have hf := (grid_market_facts cs (prmP k) (prmDelta k) k h hcs hsum hP hP1 hcard rfl hcost).1 h
  have hU : stU k (firstState G A k bank M cells) h = eqU cs (prmDelta k) h * RChart.rval bank h :=
    rfl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hU, hbank.val_eq h]
  refine ⟨mul_pos (lt_of_lt_of_le (by positivity) hf.1) (hTpos h), ?_⟩
  rw [div_le_iff₀ hk0]
  have := mul_le_mul_of_nonneg_right hf.1 (hTpos h).le
  rw [one_div, inv_mul_le_iff₀ hk0] at this
  linarith

omit [Fintype Buyer] in
/-- Row shortfalls scale with the row normalizer. -/
theorem main_rowShortfall_div (G : BipOpenGraph Buyer Title) (S A : Buyer → Title → ℝ)
    (c : Buyer → ℝ) (hc : ∀ h, 0 < c h) (hS : ∀ h l, S h l = A h l / c h) (M : Buyer ≃ Title)
    (u : Buyer) : G.rowShortfall S M u ≤ G.rowShortfall A M u / c u := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · apply Finset.sup'_le
    intro l hl
    rw [hS, hS, ← sub_div]
    exact div_le_div_of_nonneg_right (Finset.le_sup' (fun l => A u l - A u (M u)) hl) (hc u).le
  · simp

/-- A supporting subsidy of range `x` for `M` gives minimal subsidies at most `x` for every
optimal matching. -/
theorem main_sub_range (G : BipOpenGraph Buyer Title) (S : Buyer → Title → ℝ)
    {M M₁ : Buyer ≃ Title} (hM₁ : G.IsPerfectMatching M₁) (hM : G.IsPerfectMatching M)
    (hopt : ∀ M' : Buyer ≃ Title, G.IsPerfectMatching M' →
      BipOpenGraph.matchingScore S M' ≤ BipOpenGraph.matchingScore S M₁)
    {p : Title → ℝ} (hp : G.IsSupportingSubsidy S M p) {x : ℝ} (hx : ∀ l l', p l - p l' ≤ x)
    (l : Title) : G.minSubsidy S M₁ l ≤ x := by
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_min_image Finset.univ p ⟨l, Finset.mem_univ l⟩
  set p' : Title → ℝ := fun l => p l - p l₀ with hp'def
  have hp' : G.IsSupportingSubsidy S M p' :=
    ⟨fun l => sub_nonneg.mpr (hl₀ l (Finset.mem_univ l)), fun i l hil => by
      have := hp.2 i l hil; simp only [hp'def]; linarith⟩
  have hnn : ∀ i ∈ (Finset.univ : Finset Buyer),
      0 ≤ BipOpenGraph.supportSlack S M p' i (M₁ i) := fun i _ => by
    unfold BipOpenGraph.supportSlack; linarith [hp'.2 i (M₁ i) (hM₁ i)]
  have hsum := BipOpenGraph.sum_supportSlack_matching S M M₁ p'
  have hle := hopt M hM
  have h0 : ∑ i, BipOpenGraph.supportSlack S M p' i (M₁ i) = 0 :=
    le_antisymm (by rw [hsum]; linarith) (Finset.sum_nonneg hnn)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
  have hp₁ : G.IsSupportingSubsidy S M₁ p' := ⟨hp'.1, fun i l hil => by
    have h1 := hp'.2 i l hil
    have h2 := hz i (Finset.mem_univ i)
    unfold BipOpenGraph.supportSlack at h2
    linarith⟩
  calc G.minSubsidy S M₁ l ≤ p' l := BipOpenGraph.minSubsidy_le_of_isSupportingSubsidy hp₁ l
    _ ≤ x := hx l l₀

/-- **Lemma B.1 (Accurate allocation with fixed holdings).** At most `k` buyers, all positive on
a recorded bank `V`, have an open matching `M` with row shortfall at most `3(1000k)⁻⁸ v_i(V)`.
The protocol allocates all of `V` to the titles and assigns them by an open matching with open
shortfall at most `k^{-b} v_i(V)`; every final holder gains at least
`v_i(V)/(2k) − k^{-b} v_i(V)` over her initial assigned value. -/
theorem lemma_B_1_spec {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ)
    (bank : RChart Buyer) (M : Buyer ≃ Title) (hb : 0 < b)
    (hcard : Fintype.card Buyer ≤ k) (hbank : RChart.OK V rd bank)
    (hpos : ∀ i, 0 < (V (rd i)).val (RChart.toSet bank)) (hM : G.IsPerfectMatching M)
    (hshort : ∀ i, G.rowShortfall A M i ≤
      3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * (V (rd i)).val (RChart.toSet bank)) :
    Spec V (B1Post V rd G A k b bank M) (b1Budget k b) (accurateAllocation rd G A k b bank M) := by
  unfold accurateAllocation
  split
  · -- no buyer
    rename_i heq
    have hempty : IsEmpty Buyer := ⟨fun i => by
      have := mem_allRows i; rw [heq] at this; simp at this⟩
    exact .pure ⟨⟨fun _ => ⟨RChart.ok_nil, (RChart.ok_nil (V := V) (rd := rd)).isCakeBundle⟩,
      fun _ _ _ => by simp,
      fun ⟨i⟩ => hempty.elim i, hM, fun i => hempty.elim i⟩, fun i => hempty.elim i⟩
  · -- one buyer
    rename_i d heq
    have hall : ∀ i : Buyer, i = d := fun i => by
      have := mem_allRows i; rw [heq] at this; simpa using this
    have hcard1 : Fintype.card Buyer = 1 := by rw [← allRows_length, heq]; rfl
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hcard1 ▸ hcard
    have htitle : ∀ l l' : Title, l = l' := fun l l' => by
      rw [← M.apply_symm_apply l, ← M.apply_symm_apply l', hall (M.symm l), hall (M.symm l')]
    have hkb : ∀ i, 0 ≤ (k : ℝ) ^ (-b) * (V (rd i)).val (RChart.toSet bank) := fun i =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) ((V (rd i)).val_nonneg _)
    refine .pure ⟨⟨fun _ => ⟨hbank, hbank.isCakeBundle⟩, fun l l' hne => absurd (htitle l l') hne,
      fun ⟨i⟩ => ?_, hM, fun i l _ => ?_⟩, fun i => ?_⟩
    · have : Nonempty Title := ⟨M i⟩
      exact Set.iUnion_const (RChart.toSet bank)
    · rw [htitle l (M i)]
      linarith [hkb i]
    · have hv := (V (rd i)).val_nonneg (RChart.toSet bank)
      have : (V (rd i)).val (RChart.toSet bank) / (2 * k) ≤ (V (rd i)).val (RChart.toSet bank) :=
        div_le_self hv (by linarith)
      linarith [hkb i]
  · -- at least two buyers
    rename_i d e rest heq
    have hcard2 : 2 ≤ Fintype.card Buyer := by rw [← allRows_length, heq]; simp
    have hk : 2 ≤ k := hcard2.trans hcard
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨-, -, -, -, -, -, hP, -, hG, -, hδ, -, -⟩ := prm_basic k hk1
    have hTpos : ∀ h, 0 < RChart.rval bank h := fun h => by rw [← hbank.val_eq h]; exact hpos h
    refine spec_bind_le (spec_buildGrid rd hP hδ
      (fun B hB => by rw [List.mem_singleton.mp hB]; exact hbank) (List.pairwise_singleton _ _)
      (fun h => by simp) hTpos) (fun cells hgrid => ?_)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard)
        (main_gridNm_mono hcard hP hδ)) _)
    set S := firstTable A k bank M cells with hSdef
    set st₀ := firstState G A k bank M cells with hst₀
    have hM₁ : st₀.M = optMatch G S M := rfl
    obtain ⟨hpm₁, hopt₁⟩ := main_optMatch G S hM
    have hne : G.perfectMatchings.Nonempty := ⟨M, BipOpenGraph.mem_perfectMatchings.mpr hM⟩
    have hmax := main_opt_eq_max G S hpm₁ hopt₁
    have hU := fun h => main_firstU rd G A k bank M cells hk1 hcard hbank hpos hgrid h
    have hSeq : ∀ h l, S h l = A h l / stU k st₀ h := fun h l => by
      change (A h l + RChart.rval [] h) / _ = _
      rw [RChart.rval_nil, add_zero]
      rfl
    have hc0 : 0 ≤ 3 * ((1000 * (k : ℝ))⁻¹) ^ 8 := by positivity
    have hshortS : ∀ u, G.rowShortfall S M u ≤ 3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * k := by
      intro u
      have h1 := main_rowShortfall_div G S A (stU k st₀) (fun h => (hU h).1) hSeq M u
      have h3 := (hU u).2
      rw [div_le_iff₀ hk0] at h3
      calc G.rowShortfall S M u ≤ G.rowShortfall A M u / stU k st₀ u := h1
        _ ≤ 3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * (V (rd u)).val (RChart.toSet bank) / stU k st₀ u :=
            div_le_div_of_nonneg_right (hshort u) (hU u).1.le
        _ ≤ 3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * k := by
            rw [div_le_iff₀ (hU u).1]
            have := mul_le_mul_of_nonneg_left h3 hc0
            linarith
    have hsumS : ∑ u, G.rowShortfall S M u ≤ 3 * (k : ℝ) ^ 2 * ((1000 * (k : ℝ))⁻¹) ^ 8 := by
      calc ∑ u, G.rowShortfall S M u ≤ ∑ _u : Buyer, 3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * k :=
            Finset.sum_le_sum fun u _ => hshortS u
        _ = (Fintype.card Buyer : ℝ) * (3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * k) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * (3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * k) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 3 * (k : ℝ) ^ 2 * ((1000 * (k : ℝ))⁻¹) ^ 8 := by ring
    have hinit := prm_init_range k hk1
    have hsub : ∀ l, stQ G A k st₀ l ≤ prmA k / 20 := fun l => by
      have := BipOpenGraph.minSubsidy_le_sum_entrance_rowShortfall hne S
        (BipOpenGraph.mem_perfectMatchings.mpr hM) (BipOpenGraph.mem_perfectMatchings.mpr hpm₁)
        hmax l
      change G.minSubsidy S (optMatch G S M) l ≤ _
      linarith
    have hinv := main_inv0 rd G A k bank M cells hk1 hbank hpos hM hgrid hsub
    refine (main_core rd G A k b bank M d cells hb hk hcard hinv).mono_post
      fun out hout => ⟨hout.1, fun i => ?_⟩
    have h1 := hout.2 i
    rw [hM₁] at h1
    have h2 := BipOpenGraph.rematch_loss_le_sum_rowShortfall hne S
      (BipOpenGraph.mem_perfectMatchings.mpr hM) (BipOpenGraph.mem_perfectMatchings.mpr hpm₁)
      hmax i
    rw [hSeq, hSeq, ← sub_div, div_le_iff₀ (hU i).1] at h2
    have h4 := mul_le_mul_of_nonneg_right hsumS (hU i).1.le
    have hgain := prm_gain k hk1
    have hU2 := (hU i).2
    have hv := (V (rd i)).val_nonneg (RChart.toSet bank)
    have e : (V (rd i)).val (RChart.toSet bank) / (2 * k) =
        (V (rd i)).val (RChart.toSet bank) / k / 2 := by
      field_simp
    have h5 : (1 / 2 + prmGamma k) * stU k st₀ i ≤
        (1 - 4 * prmA k - prmGamma k - 3 * (k : ℝ) ^ 2 * ((1000 * (k : ℝ))⁻¹) ^ 8) *
          stU k st₀ i :=
      mul_le_mul_of_nonneg_right (by linarith) (hU i).1.le
    have h6 : 0 ≤ prmGamma k * stU k st₀ i := mul_nonneg hG.le (hU i).1.le
    rw [e]
    nlinarith

/-- **Lemma B.1, subsidy-range variant.** For at least two buyers the protocol first builds the
grid on the bank. For the accuracy conclusion alone it suffices that, in these first
grid-utility units, the input matching has supporting subsidies of range at most `a/20`. -/
theorem lemma_B_1_subsidy_range_spec {V : Fin n → CakeValuation} (rd : Buyer → Fin n)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ)
    (bank : RChart Buyer) (M : Buyer ≃ Title) (d e : Buyer) (rest : List Buyer)
    (hrows : (allRows : List Buyer) = d :: e :: rest) (hb : 0 < b)
    (hcard : Fintype.card Buyer ≤ k) (hbank : RChart.OK V rd bank)
    (hpos : ∀ i, 0 < (V (rd i)).val (RChart.toSet bank)) (hM : G.IsPerfectMatching M) :
    accurateAllocation rd G A k b bank M =
      (buildGrid rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank]).bind
        (afterFirstGrid rd G A k b bank M d) ∧
    ∀ cells, GridOK V rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank] cells →
      (∃ p : Title → ℝ, G.IsSupportingSubsidy (firstTable A k bank M cells) M p ∧
        ∀ l l', p l - p l' ≤ prmA k / 20) →
      Spec V (AccPost V rd G A k b bank) (numRounds b * roundBudget k)
        (afterFirstGrid rd G A k b bank M d cells) := by
  refine ⟨by unfold accurateAllocation; rw [hrows], fun cells hgrid ⟨p, hp, hrange⟩ => ?_⟩
  have hcard2 : 2 ≤ Fintype.card Buyer := by rw [← allRows_length, hrows]; simp
  have hk : 2 ≤ k := hcard2.trans hcard
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hpm₁, hopt₁⟩ := main_optMatch G (firstTable A k bank M cells) hM
  have hsub : ∀ l, stQ G A k (firstState G A k bank M cells) l ≤ prmA k / 20 := fun l =>
    main_sub_range G (firstTable A k bank M cells) hpm₁ hM hopt₁ hp hrange l
  have hinv := main_inv0 rd G A k bank M cells hk1 hbank hpos hM hgrid hsub
  exact (main_core rd G A k b bank M d cells hb hk hcard hinv).mono_post fun out h => h.1

end Main

end LeanCubic.UpperBound.PriceGrid


namespace LeanCubic.UpperBound.PriceGrid

/-- The quadratic correction identity of Section B.2: with `Φ(d) = d² / (2s)`,
`r(dᵢ − dⱼ) − Φ(dᵢ) + Φ(dⱼ) = ((dⱼ − s r)² − (dᵢ − s r)²) / (2s)`. -/
theorem quadratic_correction_identity (s r di dj : ℝ) (hs : s ≠ 0) :
    r * (di - dj) - di ^ 2 / (2 * s) + dj ^ 2 / (2 * s) =
      ((dj - s * r) ^ 2 - (di - s * r) ^ 2) / (2 * s) := by
  field_simp
  ring

end LeanCubic.UpperBound.PriceGrid

namespace LeanCubic.UpperBound

open PriceGrid

/-- **Lemma B.1 (`res:B.1`, Accurate allocation with fixed holdings).** Suppose at most `k ≥ 1`
buyers, all positive on a recorded bank `V`, have an open matching `M` with row shortfall at most
`3(1000k)⁻⁸ v_i(V)`, and let `b > 0`. The Robertson–Webb protocol `accurateAllocation` (a fixed
query tree built from the recorded data) allocates all of `V` to the titles and assigns them by an
open matching with open shortfall at most `k^{-b} v_i(V)`; each final holder gains at least
`v_i(V)/(2k) − k^{-b} v_i(V)` over her initial assigned value; and it uses
`O((b + 1) k^{45/16} log(2k))` queries, with an absolute constant. -/
theorem lemma_B_1_accurate_allocation :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → ∀ k : ℕ, 1 ≤ k →
    ∀ {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
      [DecidableEq Title] (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title)
      (A : Buyer → Title → ℝ) (bank : RChart Buyer) (M : Buyer ≃ Title),
      Fintype.card Buyer ≤ k →
      ∃ q : ℕ, (q : ℝ) ≤ C * (b + 1) * (k : ℝ) ^ ((45 : ℝ) / 16) * Real.log (2 * k) ∧
        ∀ V : Fin n → CakeValuation, RChart.OK V rd bank →
          (∀ i, 0 < (V (rd i)).val (RChart.toSet bank)) → G.IsPerfectMatching M →
          (∀ i, G.rowShortfall A M i ≤
            3 * ((1000 * (k : ℝ))⁻¹) ^ 8 * (V (rd i)).val (RChart.toSet bank)) →
          RWTree.Spec V (B1Post V rd G A k b bank M) q (accurateAllocation rd G A k b bank M) := by
  obtain ⟨C, hC, hbound⟩ := b1Budget_bound
  refine ⟨C, hC, fun b hb k hk n Buyer Title _ _ _ _ rd G A bank M hcard => ?_⟩
  exact ⟨b1Budget k b, hbound k hk b hb, fun V hbank hpos hM hshort =>
    lemma_B_1_spec rd G A k b bank M hb hcard hbank hpos hM hshort⟩

/-- **Lemma B.1, subsidy-range variant.** With at least two buyers the protocol first builds the
price grid on the bank and then runs `afterFirstGrid`. For the accuracy conclusion alone it
suffices that, in these first grid-utility units, the input matching has supporting subsidies of
range at most `a/20`, where `a = 10⁻⁵ k^{-1/16}`. -/
theorem lemma_B_1_subsidy_range_variant {n : ℕ} {Buyer Title : Type} [Fintype Buyer]
    [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] {V : Fin n → CakeValuation}
    (rd : Buyer → Fin n) (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (k : ℕ) (b : ℝ)
    (bank : RChart Buyer) (M : Buyer ≃ Title) (d e : Buyer) (rest : List Buyer)
    (hrows : (allRows : List Buyer) = d :: e :: rest) (hb : 0 < b)
    (hcard : Fintype.card Buyer ≤ k) (hbank : RChart.OK V rd bank)
    (hpos : ∀ i, 0 < (V (rd i)).val (RChart.toSet bank)) (hM : G.IsPerfectMatching M) :
    accurateAllocation rd G A k b bank M =
      (buildGrid rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank]).bind
        (afterFirstGrid rd G A k b bank M d) ∧
    ∀ cells, GridOK V rd (prmP k) (prmDelta k) (fun h => RChart.rval bank h) [bank] cells →
      (∃ p : Title → ℝ, G.IsSupportingSubsidy (firstTable A k bank M cells) M p ∧
        ∀ l l', p l - p l' ≤ prmA k / 20) →
      RWTree.Spec V (AccPost V rd G A k b bank) (numRounds b * roundBudget k)
        (afterFirstGrid rd G A k b bank M d cells) :=
  lemma_B_1_subsidy_range_spec rd G A k b bank M d e rest hrows hb hcard hbank hpos hM

end LeanCubic.UpperBound
