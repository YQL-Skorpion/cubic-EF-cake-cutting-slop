import Cake.Cubic.ConcentrationCoupons

/-! The compact-stage and equalization proposals choose a uniform circular
start. Rotating by the chosen target is again uniform in value coordinates. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

/-- Rotate a coordinate in `[0,width]` by an offset in `[0,width]`, wrapping
at the seam. The seam convention has no effect on the continuous law. -/
noncomputable def circularShift (width offset x : ℝ) : ℝ :=
  if x < width - offset then x + offset else x - (width - offset)

theorem circularShift_measurable (width offset : ℝ) : Measurable (circularShift width offset) :=
  (measurable_id.add_const offset).ite measurableSet_Iio (measurable_id.sub_const _)

theorem circularShift_mem {width offset x : ℝ} (ho : offset ∈ Icc 0 width)
    (hx : x ∈ Icc 0 width) : circularShift width offset x ∈ Icc 0 width := by
  unfold circularShift
  split <;> constructor <;> linarith [ho.1, ho.2, hx.1, hx.2]

/-- Translation on the circular coordinate preserves Lebesgue measure
restricted to one period, including for zero translation. -/
theorem circularShift_preserves_restriction {width offset : ℝ} (ho : offset ∈ Icc 0 width) :
    (volume.restrict (Icc 0 width)).map (circularShift width offset) = volume.restrict (Icc 0 width) := by
  let μ := volume.restrict (Icc 0 width)
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Icc 0 width) from rfl, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_Icc_lt_top⟩
  change μ.map (circularShift width offset) = μ
  apply Measure.ext_of_Iic
  intro x
  have hmeas := circularShift_measurable width offset
  rw [Measure.map_apply hmeas measurableSet_Iic]
  change (volume.restrict (Icc 0 width)) (circularShift width offset ⁻¹' Iic x) =
    (volume.restrict (Icc 0 width)) (Iic x)
  rw [Measure.restrict_apply (hmeas measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  by_cases hneg : x < 0
  · have pre : circularShift width offset ⁻¹' Iic x ∩ Icc 0 width = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hneg.not_ge ((circularShift_mem ho hy.2).1.trans hy.1)
    have post : Iic x ∩ Icc 0 width = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hneg.not_ge (hy.2.1.trans hy.1)
    rw [pre, post]
  · have hx0 : 0 ≤ x := le_of_not_gt hneg
    by_cases hwx : width ≤ x
    · have pre : circularShift width offset ⁻¹' Iic x ∩ Icc 0 width = Icc 0 width :=
        inter_eq_right.mpr fun y hy => (circularShift_mem ho hy).2.trans hwx
      have post : Iic x ∩ Icc 0 width = Icc 0 width := inter_eq_right.mpr fun y hy => hy.2.trans hwx
      rw [pre, post]
    · have hxw : x < width := lt_of_not_ge hwx
      have post : Iic x ∩ Icc 0 width = Icc 0 x := by
        ext y
        constructor
        · intro hy; exact ⟨hy.2.1, hy.1⟩
        · intro hy; exact ⟨hy.2, hy.1, hy.2.trans hxw.le⟩
      rw [post, Real.volume_Icc, sub_zero]
      by_cases hl : x < offset
      · have pre : circularShift width offset ⁻¹' Iic x ∩ Icc 0 width =
            Icc (width - offset) (width - offset + x) := by
          ext y
          change (circularShift width offset y ≤ x ∧ 0 ≤ y ∧ y ≤ width) ↔
            width - offset ≤ y ∧ y ≤ width - offset + x
          unfold circularShift
          split
          · constructor
            · rintro ⟨hy, hy₀, _⟩
              exfalso; linarith
            · rintro ⟨hy, _⟩
              exfalso; linarith
          · rename_i hright
            constructor
            · rintro ⟨hy, _, _⟩
              exact ⟨le_of_not_gt hright, by linarith⟩
            · rintro ⟨hy, hyx⟩
              exact ⟨by linarith, by linarith [ho.2], by linarith⟩
        rw [pre, Real.volume_Icc, add_sub_cancel_left]
      · have hxl : offset ≤ x := le_of_not_gt hl
        have pre : circularShift width offset ⁻¹' Iic x ∩ Icc 0 width =
            Icc 0 (x - offset) ∪ Icc (width - offset) width := by
          ext y
          change (circularShift width offset y ≤ x ∧ 0 ≤ y ∧ y ≤ width) ↔
            (0 ≤ y ∧ y ≤ x - offset) ∨ (width - offset ≤ y ∧ y ≤ width)
          unfold circularShift
          split
          · rename_i hleft
            constructor
            · intro h
              exact Or.inl ⟨h.2.1, by linarith [h.1]⟩
            · rintro (h | h)
              · exact ⟨by linarith [h.2], h.1, by linarith [h.2, ho.1]⟩
              · linarith [h.1]
          · rename_i hright
            constructor
            · intro h
              exact Or.inr ⟨le_of_not_gt hright, h.2.2⟩
            · rintro (h | h)
              · exfalso; apply hright; linarith [h.2]
              · exact ⟨by linarith [h.2], by linarith [h.1, ho.2], h.2⟩
        have disj : Disjoint (Icc 0 (x - offset)) (Icc (width - offset) width) := by
          apply Set.disjoint_left.mpr
          intro y h1 h2
          linarith [h1.2, h2.1]
        rw [pre, measure_union disj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_add (by linarith) (by linarith [ho.1])]
        congr 1
        ring

/-- Independent of the target, the ending coordinate has the same law as
the starting coordinate. -/
theorem circular_endpoint_law {width offset : ℝ} (hw : 0 < width) (ho : offset ∈ Icc 0 width) :
    uniformUnit.map (circularShift width offset ∘ affineDraw 0 width) =
      uniformUnit.map (affineDraw 0 width) := by
  rw [← Measure.map_map (circularShift_measurable ..) (affineDraw_measurable ..), affineDraw_law 0 hw,
    Measure.map_smul, zero_add, circularShift_preserves_restriction ho]

/-- A union bound for two uniform coordinates works even when the same
random start determines both. -/
theorem circular_coupon_failure_le {width offset u δ : ℝ} (hu : 0 < u) (huw : u ≤ width)
    (hδ : 0 ≤ δ) (ho : offset ∈ Icc 0 width) {bad : Set ℝ} (meas : MeasurableSet bad)
    (small : volume.real (bad ∩ Icc 0 width) ≤ δ * u) :
    uniformUnit.real {x | affineDraw 0 width x ∈ bad ∨
      circularShift width offset (affineDraw 0 width x) ∈ bad} ≤ 2 * δ := by
  have hstart := affineDraw_bad_le 0 hu huw hδ meas (by simp) small
  let endpoint := circularShift width offset ∘ affineDraw 0 width
  have hend : uniformUnit.real (endpoint ⁻¹' bad) = uniformUnit.real (affineDraw 0 width ⁻¹' bad) := by
    simp only [measureReal_def]
    rw [← Measure.map_apply ((circularShift_measurable ..).comp (affineDraw_measurable ..)) meas,
      ← Measure.map_apply (affineDraw_measurable ..) meas, circular_endpoint_law (hu.trans_le huw) ho]
  change uniformUnit.real (affineDraw 0 width ⁻¹' bad ∪ endpoint ⁻¹' bad) ≤ _
  exact (measureReal_union_le _ _).trans (by rw [hend]; linarith)

end Cake.Cubic
