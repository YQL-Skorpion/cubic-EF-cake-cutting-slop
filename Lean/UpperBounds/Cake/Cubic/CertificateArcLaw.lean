import Cake.Cubic.ConcentrationCircle

/-! # Endpoint laws in the actual seed coordinate

Lift circular translation from a Lebesgue interval to the protocol's
unit-valued seed. The numerical endpoint is also computed in the owner's
original chart units. -/
namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal
noncomputable section

def circularValueShift (step u : UnitPoint) : UnitPoint :=
  ⟨circularShift 1 step.val u.val, circularShift_mem step.property u.property⟩

theorem circularValueShift_preserving (step : UnitPoint) :
    MeasurePreserving (circularValueShift step) uniformUnit uniformUnit := by
  have coeMeas := measurable_subtype_coe (p := fun x : ℝ => x ∈ Icc (0 : ℝ) 1)
  have shifted : Measurable (circularValueShift step) :=
    ((circularShift_measurable 1 step.val).comp coeMeas).subtype_mk
  refine ⟨shifted, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective ?_⟩
  rw [Measure.map_map coeMeas shifted]
  change uniformUnit.map (circularShift 1 step.val ∘ (Subtype.val : UnitPoint → ℝ)) =
    uniformUnit.map (Subtype.val : UnitPoint → ℝ)
  rw [← Measure.map_map (circularShift_measurable ..) coeMeas, uniformUnit,
    map_comap_subtype_coe measurableSet_Icc, circularShift_preserves_restriction step.property]

/-- Convert the circular endpoint law back to the original owner-value
units used by the chart-cut primitive. This chooses zero at the seam. -/
theorem circularValueShift_value {total length : ℝ} (u : UnitPoint) (ht : 0 < total)
    (hl : 0 ≤ length) (fits : length ≤ total) :
    let step : UnitPoint := ⟨length / total, div_nonneg hl ht.le, (div_le_one ht).mpr fits⟩
    (circularValueShift step u : ℝ) * total =
      if (u : ℝ) * total + length < total then (u : ℝ) * total + length
      else (u : ℝ) * total + length - total := by
  change circularShift 1 (length / total) u.val * total =
    if u.val * total + length < total then u.val * total + length else u.val * total + length - total
  have sum : (u.val + length / total) * total = u.val * total + length := by
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
  have wrapChoice : u.val < 1 - length / total ↔ u.val * total + length < total := by
    rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ ht, sum, one_mul]
  by_cases h : u.val * total + length < total
  · rw [circularShift, if_pos (wrapChoice.mpr h), if_pos h]
    exact sum
  · rw [circularShift, if_neg (mt wrapChoice.mp h), if_neg h,
      sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
    ring

/-- The two endpoints use the same fresh seed. Their marginal laws suffice
for the union bound. -/
theorem circular_bad_endpoints (step : UnitPoint) {bad : Set UnitPoint} (hbad : MeasurableSet bad) :
    uniformUnit (bad ∪ circularValueShift step ⁻¹' bad) ≤ 2 * uniformUnit bad := by
  have shift := circularValueShift_preserving step
  have same : uniformUnit (circularValueShift step ⁻¹' bad) = uniformUnit bad := by
    rw [← Measure.map_apply shift.measurable hbad, shift.map_eq]
  exact (measure_union_le _ _).trans_eq (by rw [same, two_mul])

end
end Cake.Cubic
