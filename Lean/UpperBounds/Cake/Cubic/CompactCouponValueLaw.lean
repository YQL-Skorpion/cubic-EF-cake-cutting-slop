import Cake.Cubic.WeightedSampling
import Cake.Cubic.CertificateArcLaw
import Cake.Cubic.CompactTrialCouponCycle

/-! Selecting a parent proportionally to its owner mass, and then drawing
uniformly inside that parent's owner-value coordinate, is a uniform draw
on the full concatenated owner-value coordinate. -/

namespace Cake.Cubic

open MeasureTheory Set Function
open scoped ENNReal Classical BigOperators
noncomputable section

variable {m : ℕ}

def weightedValueStart (weight : Fin m → ℝ) (default : Fin m) : UnitPoint × UnitPoint → ℝ :=
  weightedSample weight default (fun i => affineDraw (tagLower weight i) (weight i))

theorem measurable_weightedValueStart (weight : Fin m → ℝ) (default : Fin m) : Measurable (weightedValueStart weight default) :=
  weightedSample_measurable weight default (fun _ => affineDraw_measurable ..)

theorem weightedValueStart_law (weight : Fin m → ℝ) (default : Fin m)
    (nonnegative : ∀ j, 0 ≤ weight j) (normalized : ∑ j, weight j = 1) :
    (uniformUnit.prod uniformUnit).map (weightedValueStart weight default) =
      uniformUnit.map (affineDraw 0 1) := by
  let band (i : Fin m) := Ioc (tagLower weight i) (tagUpper weight i)
  let all := ⋃ i, band i
  have eachLaw (i : Fin m) : ENNReal.ofReal (weight i) • uniformUnit.map (affineDraw (tagLower weight i) (weight i)) =
      volume.restrict (band i) := by
    by_cases pos : 0 < weight i
    · rw [affineDraw_law _ pos, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top, one_smul]
      unfold band
      rw [tagUpper_eq, restrict_Ioc_eq_restrict_Icc]
    · have zero : weight i = 0 := le_antisymm (le_of_not_gt pos) (nonnegative i)
      simp [band,tagUpper_eq,zero]
  have disjoint : Pairwise (Disjoint on band) := by
    intro i j different
    have ordered {i j : Fin m} (before : i < j) : tagUpper weight i ≤ tagLower weight j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp ht).trans_lt before)) (fun t _ _ => nonnegative t)
    rcases lt_or_gt_of_ne different with earlier | later
    · exact Set.disjoint_left.mpr fun _ hi hj => (not_lt_of_ge (hi.2.trans (ordered earlier))) hj.1
    · exact Set.disjoint_left.mpr fun _ hi hj => (not_lt_of_ge (hj.2.trans (ordered later))) hi.1
  have each : ∀ i, MeasurableSet (band i) := fun _ => measurableSet_Ioc
  have allowed : all ⊆ Icc 0 1 := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have low : 0 ≤ tagLower weight i := Finset.sum_nonneg fun j _ => nonnegative j
    have high : tagUpper weight i ≤ 1 := by
      rw [← normalized]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => nonnegative j)
    exact ⟨low.trans hi.1.le,hi.2.trans high⟩
  have mass : volume all = 1 := by
    rw [show all = ⋃ i, band i from rfl, measure_iUnion disjoint each, tsum_fintype]
    simp_rw [show ∀ j, volume (band j) = ENNReal.ofReal (weight j) from fun j => by
      simp only [band,Real.volume_Ioc,tagUpper_eq,add_sub_cancel_left]]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => nonnegative j), normalized, ENNReal.ofReal_one]
  have allEq : all =ᵐ[volume] Icc (0 : ℝ) 1 :=
    ae_eq_of_subset_of_measure_ge allowed (by rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mass])
      (MeasurableSet.iUnion each).nullMeasurableSet (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  unfold weightedValueStart
  rw [weightedSample_law weight nonnegative normalized default (fun i => affineDraw_measurable ..) _ (fun _ => rfl)]
  simp_rw [eachLaw]
  rw [← Measure.restrict_iUnion disjoint each, show (⋃ i, band i) = all from rfl,
    Measure.restrict_congr_set allEq, affineDraw_law _ (by norm_num : (0 : ℝ) < 1)]
  simp

def weightedUnitStart (weight : Fin m → ℝ) (default : Fin m)
    (nonnegative : ∀ j, 0 ≤ weight j) (normalized : ∑ j, weight j = 1)
    (seed : UnitPoint × UnitPoint) : UnitPoint :=
  ⟨weightedValueStart weight default seed, by
    let j := weightedTag weight default seed.1
    have lo : 0 ≤ tagLower weight j := Finset.sum_nonneg (fun i _ => nonnegative i)
    have hi : tagUpper weight j ≤ 1 := by
      rw [← normalized]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nonnegative i)
    change tagLower weight j + weight j * seed.2.val ∈ Icc (0 : ℝ) 1
    constructor
    · exact add_nonneg lo (mul_nonneg (nonnegative j) seed.2.property.1)
    · have c := mul_le_of_le_one_right (nonnegative j) seed.2.property.2
      rw [tagUpper_eq] at hi
      linarith only [c,hi]⟩

theorem weightedUnitStart_preserving (weight : Fin m → ℝ) (default : Fin m)
    (nonnegative : ∀ j, 0 ≤ weight j) (normalized : ∑ j, weight j = 1) :
    MeasurePreserving (weightedUnitStart weight default nonnegative normalized) (uniformUnit.prod uniformUnit) uniformUnit := by
  let A := weightedUnitStart weight default nonnegative normalized
  let e : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Icc
  have meas : Measurable A := (measurable_weightedValueStart weight default).subtype_mk
  refine ⟨meas,e.map_injective ?_⟩
  rw [Measure.map_map e.measurable meas]
  change (uniformUnit.prod uniformUnit).map (weightedValueStart weight default) = uniformUnit.map Subtype.val
  rw [weightedValueStart_law weight default nonnegative normalized]
  congr 1
  funext x
  simp [affineDraw]

theorem weightedUnitStart_endpoints (weight : Fin m → ℝ) (default : Fin m)
    (nonnegative : ∀ j, 0 ≤ weight j) (normalized : ∑ j, weight j = 1)
    (step : UnitPoint) {bad : Set UnitPoint} (hbad : MeasurableSet bad) :
    let start := weightedUnitStart weight default nonnegative normalized
    (uniformUnit.prod uniformUnit) (start ⁻¹' (bad ∪ circularValueShift step ⁻¹' bad)) ≤ 2 * uniformUnit bad := by
  let start := weightedUnitStart weight default nonnegative normalized
  have law := weightedUnitStart_preserving weight default nonnegative normalized
  dsimp only
  rw [← Measure.map_apply law.measurable (hbad.union ((circularValueShift_preserving step).measurable hbad)), law.map_eq]
  exact circular_bad_endpoints step hbad

open NearCubic.Physical in
theorem compactCycleWeights_sum {n : ℕ} (h : Fin n) (groups : List (PricedGroup n))
    (positive : 0 < total h groups.flatten) : ∑ j, compactCycleWeights h groups j = 1 := by
  have eq (ls : List (PricedGroup n)) : (ls.map (total h)).sum = total h ls.flatten := by
    induction ls with
    | nil => rfl
    | cons g gs ih => simp [total_append, ih]
  unfold compactCycleWeights
  rw [← Finset.sum_div, ← Fin.sum_ofFn]
  change (List.ofFn (total h ∘ groups.get)).sum / total h groups.flatten = 1
  rw [← List.map_ofFn, List.ofFn_get, eq, div_self positive.ne']

end
end Cake.Cubic
