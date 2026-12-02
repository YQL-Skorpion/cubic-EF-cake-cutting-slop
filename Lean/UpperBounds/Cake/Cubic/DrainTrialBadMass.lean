import Cake.Cubic.DrainTrialCouponProbability

/-! Bad group positions are carried into their own bands on the joined
block chart. The joined bad mass is bounded by the sum of their original
owner masses. -/

namespace Cake.Cubic

open MeasureTheory NearCubic NearCubic.Physical Finset Set
open scoped BigOperators ENNReal Classical

noncomputable section

variable {n : ℕ}

def virtualOwner (v : Valuation) (C : PricedGroup n) : Measure ℝ :=
  ((virtualChartLayout C).joined v).measure

instance (v : Valuation) (C : PricedGroup n) : IsFiniteMeasure (virtualOwner v C) :=
  (virtualChartLayout C).joined v |>.finite

def chartShift (C : PricedGroup n) : ℝ := 2 * (C.length : ℝ)

theorem virtualOwner_support (v : Valuation) (C : PricedGroup n) :
    virtualOwner v C (Ioo 0 (chartShift C))ᶜ = 0 := by
  change (∑ p, (virtualChartLayout C).piece v p) _ = 0
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p _
  let layout := virtualChartLayout C
  change layout.piece v p _ = 0
  rw [ChartLayout.piece, Measure.map_apply (layout.measurable_place p) measurableSet_Ioo.compl,
    Measure.restrict_apply ((layout.measurable_place p) measurableSet_Ioo.compl)]
  have disjoint : layout.place p ⁻¹' (Ioo 0 (chartShift C))ᶜ ∩ Ioc (layout.left p) (layout.right p) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : layout.left p < x ∧ x ≤ layout.right p := hx.2
    apply hx.1
    change 0 < layout.place p x ∧ layout.place p x < chartShift C
    change 0 < 2 * (p.val : ℝ) + C[p.val].interval.left.val + (x - layout.left p) ∧ _
    have lb : 0 ≤ (p.val : ℝ) := Nat.cast_nonneg _
    have hb : (p.val : ℝ) + 1 ≤ C.length := by exact_mod_cast p.isLt
    have xb : x ≤ 1 := hx'.2.trans C[p.val].interval.right.property.2
    have xa : 0 < x := C[p.val].interval.left.property.1.trans_lt hx'.1
    change 0 < 2 * (p.val : ℝ) + C[p.val].interval.left.val + (x - C[p.val].interval.left.val) ∧
      2 * (p.val : ℝ) + C[p.val].interval.left.val + (x - C[p.val].interval.left.val) < 2 * (C.length : ℝ)
    constructor <;> linarith
  rw [disjoint, measure_empty]

theorem virtualOwner_append (v : Valuation) (C D : PricedGroup n) :
    virtualOwner v (C ++ D) = virtualOwner v C +
      (virtualOwner v D).map (fun x => chartShift C + x) := by
  ext B hB
  have shift : Measurable (fun x => chartShift C + x) := measurable_const.add measurable_id
  rw [Measure.add_apply, Measure.map_apply shift hB]
  have mass (P : PricedGroup n) (E : Set ℝ) (hE : MeasurableSet E) :
      virtualOwner v P E = ∑ p : Fin P.length,
        v.measure ((virtualChartLayout P).place p ⁻¹' E ∩
          Ioc P[p.val].interval.left.val P[p.val].interval.right.val) := by
    change (∑ p, (virtualChartLayout P).piece v p) E = _
    rw [Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [ChartLayout.piece, Measure.map_apply ((virtualChartLayout P).measurable_place p) hE,
      Measure.restrict_apply (((virtualChartLayout P).measurable_place p) hE)]
    rfl
  rw [mass _ _ hB, mass _ _ hB, mass _ _ (shift hB)]
  let f (p : Fin (C ++ D).length) : ℝ≥0∞ :=
    v.measure ((virtualChartLayout (C ++ D)).place p ⁻¹' B ∩
      Ioc (C ++ D)[p.val].interval.left.val (C ++ D)[p.val].interval.right.val)
  let cast : Fin (C.length + D.length) ≃ Fin (C ++ D).length :=
    finCongr List.length_append.symm
  change (∑ p, f p) = _
  rw [← Equiv.sum_comp cast f, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    have index : (cast (Fin.castAdd D.length p)).val = p.val := rfl
    have item : (C ++ D)[(cast (Fin.castAdd D.length p)).val] = C[p.val] :=
      List.getElem_append_left p.isLt
    have placed : (virtualChartLayout (C ++ D)).place (cast (Fin.castAdd D.length p)) =
        (virtualChartLayout C).place p := by
      funext x
      unfold ChartLayout.place
      simp only [virtualChartLayout, index]
      ring
    dsimp only [f]
    rw [placed, item]
  · apply Finset.sum_congr rfl
    intro p _
    have index : (cast (Fin.natAdd C.length p)).val = C.length + p.val := rfl
    have item : (C ++ D)[(cast (Fin.natAdd C.length p)).val] = D[p.val] := by
      rw [List.getElem_append_right (by rw [index]; omega)]
      congr 1
      omega
    have placed : (virtualChartLayout (C ++ D)).place (cast (Fin.natAdd C.length p)) =
        (fun x => chartShift C + x) ∘ (virtualChartLayout D).place p := by
      funext x
      simp only [ChartLayout.place, virtualChartLayout, chartShift, index, Nat.cast_add, Function.comp_apply]
      ring
    dsimp only [f]
    rw [placed, item, Set.preimage_comp]


def groupBadSet (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ) (C : PricedGroup n) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) (chartShift C) | ∃ i, T i < trueEndpointFeature v C scale h i false x}

theorem groupBadSet_measurable (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ)
    (C : PricedGroup n) : MeasurableSet (groupBadSet v h scale T C) := by
  have eq : groupBadSet v h scale T C =
      Icc 0 (chartShift C) ∩ ⋃ i, {x | T i < trueEndpointFeature v C scale h i false x} := by
    ext x
    simp [groupBadSet, and_assoc]
  rw [eq]
  exact measurableSet_Icc.inter (MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (measurable_trueEndpointFeature v C scale h i false))

def groupBadMass (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ) (C : PricedGroup n) : ℝ :=
  (virtualOwner (v h) C).real (groupBadSet v h scale T C)

def blockBadSet (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ) :
    List (PricedGroup n) → Set ℝ
  | [] => ∅
  | C :: Cs => groupBadSet v h scale T C ∪ (fun x => x - chartShift C) ⁻¹' blockBadSet v h scale T Cs

theorem blockBadSet_measurable (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ)
    (L : List (PricedGroup n)) : MeasurableSet (blockBadSet v h scale T L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons g G ih =>
    exact (groupBadSet_measurable v h scale T g).union ((measurable_id.sub measurable_const) ih)

theorem blockBadSet_nonnegative (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ)
    (L : List (PricedGroup n)) : blockBadSet v h scale T L ⊆ Ici 0 := by
  induction L with
  | nil => exact empty_subset _
  | cons g G ih =>
    intro x hx
    rcases hx with hhead | htail
    · exact hhead.1.1
    · have t : 0 ≤ x - chartShift g := ih htail
      have pos : 0 ≤ chartShift g := by unfold chartShift; positivity
      change 0 ≤ x
      linarith

theorem groupBadSet_shift_mem (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ)
    (L : List (PricedGroup n)) (g : PricedGroup n) (R : List (PricedGroup n)) {b : ℝ}
    (bad : b ∈ groupBadSet v h scale T g) :
    chartShift L.flatten + b ∈ blockBadSet v h scale T (L ++ g :: R) := by
  induction L with
  | nil =>
    have z : chartShift ([] : PricedGroup n) = 0 := by simp [chartShift]
    simp only [List.nil_append, List.flatten_nil, z, zero_add]
    exact Or.inl bad
  | cons C L ih =>
    apply Or.inr
    change chartShift (C :: L).flatten + b - chartShift C ∈ blockBadSet v h scale T (L ++ g :: R)
    have eq : chartShift (C :: L).flatten + b - chartShift C = chartShift L.flatten + b := by
      simp only [chartShift, List.flatten_cons, List.length_append, Nat.cast_add]
      ring
    rwa [eq]

theorem blockBadMass_le_group_sums (v : Fin n → Valuation) (h : Fin n) (scale T : Fin n → ℝ)
    (L : List (PricedGroup n)) :
    (virtualOwner (v h) L.flatten).real (blockBadSet v h scale T L) ≤
      signedTotal (groupBadMass v h scale T) L := by
  induction L with
  | nil => simp [blockBadSet, signedTotal]
  | cons C Cs ih =>
    let μ := virtualOwner (v h) C
    let ν := virtualOwner (v h) Cs.flatten
    let shift := fun x => chartShift C + x
    let X := (fun x => x - chartShift C) ⁻¹' blockBadSet v h scale T Cs
    let Y := groupBadSet v h scale T C
    have hy : MeasurableSet Y := groupBadSet_measurable v h scale T C
    have hx : MeasurableSet X := (measurable_id.sub measurable_const) (blockBadSet_measurable v h scale T Cs)
    have measurableShift : Measurable shift := measurable_const.add measurable_id
    have first_zero : μ X = 0 := by
      apply measure_mono_null _ (virtualOwner_support (v h) C)
      intro x hm
      have ge : 0 ≤ x - chartShift C := blockBadSet_nonnegative v h scale T Cs hm
      exact fun inBand => (not_le_of_gt inBand.2) (sub_nonneg.mp ge)
    have last_zero : ν.map shift Y = 0 := by
      rw [Measure.map_apply measurableShift hy]
      apply measure_mono_null _ (virtualOwner_support (v h) Cs.flatten)
      intro x hm
      have le : chartShift C + x ≤ chartShift C := hm.1.2
      exact fun inBand => (not_le_of_gt inBand.1) (by linarith)
    have last : ν.map shift X = ν (blockBadSet v h scale T Cs) := by
      rw [Measure.map_apply measurableShift hx]
      congr 1
      ext x
      simp [shift, X]
    have addReal (P : Set ℝ) : (μ + ν.map shift).real P = μ.real P + (ν.map shift).real P := by
      rw [measureReal_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    have z1 : (ν.map shift).real Y = 0 := by rw [measureReal_def, last_zero]; rfl
    have z2 : μ.real X = 0 := by rw [measureReal_def, first_zero]; rfl
    have tail : (ν.map shift).real X = ν.real (blockBadSet v h scale T Cs) := by
      simp only [measureReal_def, last]
    rw [List.flatten_cons, virtualOwner_append]
    change (μ + ν.map shift).real (Y ∪ X) ≤ μ.real Y + signedTotal (groupBadMass v h scale T) Cs
    exact (measureReal_union_le Y X).trans (by rw [addReal, addReal, z1, z2, tail]; simpa using ih)

theorem SegmentedCoupon.block_rejection_cover_sum (v : Fin n → Valuation) (h : Fin n) (first : PricedGroup n)
    (rest : List (PricedGroup n)) (target : ℝ) (result : UnitPoint → SegmentedCoupon n)
    (valid : ∀ u, (result u).Correct v h first rest u target)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g)
    (scale thresholds : Fin n → ℝ) {unit δ : ℝ}
    (positive : 0 < unit) (width : unit ≤ total h first) (hδ : 0 ≤ δ)
    (small : signedTotal (groupBadMass v h scale thresholds) (first :: rest) ≤ δ * unit) :
    ∃ reject : Set UnitPoint, MeasurableSet reject ∧ uniformUnit.real reject ≤ 2 * δ ∧
      ∀ u, ¬ (result u).passes scale h thresholds → u ∈ reject := by
  let B := blockBadSet v h scale thresholds (first :: rest)
  apply SegmentedCoupon.block_rejection_cover v h first rest target result valid firstSound restSound
    scale thresholds positive width hδ (bad := B) (blockBadSet_measurable ..)
  · exact (measureReal_mono inter_subset_left).trans
      ((blockBadMass_le_group_sums v h scale thresholds (first :: rest)).trans small)
  · intro a ha good i
    by_contra! bad
    exact good (Or.inl ⟨ha, i, bad⟩)
  · intro L g R b order hb good i
    by_contra! bad
    have hit : b ∈ groupBadSet v h scale thresholds g := ⟨hb, i, bad⟩
    have m := groupBadSet_shift_mem v h scale thresholds (first :: L) g R hit
    rw [List.cons_append, order] at m
    exact good m

theorem SegmentedCoupon.block_rejection_le_sum (v : Fin n → Valuation) (h : Fin n) (first : PricedGroup n)
    (rest : List (PricedGroup n)) (target : ℝ) (result : UnitPoint → SegmentedCoupon n)
    (valid : ∀ u, (result u).Correct v h first rest u target)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g)
    (scale thresholds : Fin n → ℝ) {unit δ : ℝ}
    (positive : 0 < unit) (width : unit ≤ total h first) (hδ : 0 ≤ δ)
    (small : signedTotal (groupBadMass v h scale thresholds) (first :: rest) ≤ δ * unit) :
    uniformUnit.real {u | ¬ (result u).passes scale h thresholds} ≤ 2 * δ := by
  obtain ⟨reject, _, bound, contains⟩ := SegmentedCoupon.block_rejection_cover_sum v h first rest target
    result valid firstSound restSound scale thresholds positive width hδ small
  exact (measureReal_mono (fun u hu => contains u hu)).trans bound

end

end Cake.Cubic
