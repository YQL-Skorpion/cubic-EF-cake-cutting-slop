import Cake.Cubic.RandomOracle

/-! A value-coordinate draw samples according to the valuation even when
the owner has plateaus and the oracle may choose any legal mark. -/

namespace Cake.Cubic

open MeasureTheory Set NearCubic
open scoped ENNReal

noncomputable section

theorem uniformUnit_le (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    uniformUnit {u | u.val ≤ q} = ENNReal.ofReal q := by
  have embed : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have support : (Subtype.val : UnitPoint → ℝ) '' {u | u.val ≤ q} = Icc (0 : ℝ) q := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property.1, hu⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.trans hq.2⟩, hx.2, rfl⟩
  have measurable : MeasurableSet {u : UnitPoint | u.val ≤ q} :=
    measurable_subtype_coe measurableSet_Iic
  rw [uniformUnit, Measure.comap_apply _ embed.injective (fun _ => embed.measurableSet_image.mpr)
    _ measurable, support, Real.volume_Icc, sub_zero]

theorem uniformUnit_lt (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    uniformUnit {u | u.val < q} = ENNReal.ofReal q := by
  have embed : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have support : (Subtype.val : UnitPoint → ℝ) '' {u | u.val < q} = Ico (0 : ℝ) q := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property.1, hu⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.le.trans hq.2⟩, hx.2, rfl⟩
  have measurable : MeasurableSet {u : UnitPoint | u.val < q} :=
    measurable_subtype_coe measurableSet_Iio
  rw [uniformUnit, Measure.comap_apply _ embed.injective (fun _ => embed.measurableSet_image.mpr)
    _ measurable, support, Real.volume_Ico, sub_zero]

theorem mass_monotone (v : Valuation) (a : ℝ) : Monotone (v.mass a) := by
  intro x y hxy
  exact measureReal_mono (Ioc_subset_Ioc_right hxy)

/-- Any legal rule for returning the mark induces the same normalized
restriction of the owner's measure. Plateaus need no uniqueness hypothesis. -/
theorem legal_value_draw_law (v : Valuation) {a b : ℝ} (positive : 0 < v.mass a b)
    {mark : UnitPoint → ℝ} (within : ∀ u, mark u ∈ Icc a b)
    (attains : ∀ u, v.mass a (mark u) = u.val * v.mass a b) :
    uniformUnit.map mark = (ENNReal.ofReal (v.mass a b))⁻¹ • v.measure.restrict (Ioc a b) := by
  have monotone : Monotone mark := by
    intro u w huw
    rcases eq_or_lt_of_le huw with e | h
    · rw [e]
    · by_contra! wrong
      have m := mass_monotone v a wrong.le
      rw [attains, attains] at m
      exact (not_lt_of_ge m) (mul_lt_mul_of_pos_right h positive)
  have measurable := monotone.measurable
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply measurable measurableSet_Iic, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hx : b ≤ x
  · have univ_eq : mark ⁻¹' Iic x = univ := eq_univ_of_forall fun u => (within u).2.trans hx
    have inter_eq : Iic x ∩ Ioc a b = Ioc a b :=
      inter_eq_right.mpr (fun _ z => z.2.trans hx)
    have mass_eq : v.measure (Ioc a b) = ENNReal.ofReal (v.mass a b) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [univ_eq, inter_eq, measure_univ, mass_eq,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr positive).ne' ENNReal.ofReal_ne_top]
  · have hxb : x ≤ b := (lt_of_not_ge hx).le
    rw [Iic_inter_Ioc_of_le hxb]
    let q := v.mass a x / v.mass a b
    have hq : q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (v.mass_nonneg ..) positive.le,
      (div_le_one positive).2 (mass_monotone v a hxb)⟩
    have lower : {u : UnitPoint | u.val < q} ⊆ mark ⁻¹' Iic x := by
      intro u hu
      by_contra! hout
      have hmono := mass_monotone v a (show x ≤ mark u from (lt_of_not_ge hout).le)
      rw [attains] at hmono
      exact (not_le_of_gt ((lt_div_iff₀ positive).mp hu)) hmono
    have upper : mark ⁻¹' Iic x ⊆ {u : UnitPoint | u.val ≤ q} := by
      intro u hu
      exact (le_div_iff₀ positive).2 (attains u ▸ mass_monotone v a hu)
    have measured : uniformUnit (mark ⁻¹' Iic x) = ENNReal.ofReal q :=
      le_antisymm ((measure_mono upper).trans_eq (uniformUnit_le q hq))
        ((uniformUnit_lt q hq).symm.le.trans (measure_mono lower))
    rw [measured]
    have mass_eq : v.measure (Ioc a x) = ENNReal.ofReal (v.mass a x) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [mass_eq, ← ENNReal.div_eq_inv_mul]
    exact ENNReal.ofReal_div_of_pos positive

end
end Cake.Cubic
