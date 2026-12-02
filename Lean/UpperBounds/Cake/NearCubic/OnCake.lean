import Cake.NearCubic.MeasureAgreement

/-! A finite nonatomic valuation supplied directly on [0,1] extends to the
real-line representation used by the scalar oracle, with the same values for
all cake intervals. -/
namespace Cake.NearCubic
open Set MeasureTheory IntervalRW
noncomputable section

def Valuation.fromCake (μ : Measure UnitPoint) [IsFiniteMeasure μ] [NullSingletonClass μ] : Valuation where
  measure := μ.map Subtype.val
  finite := inferInstance
  atomless := ⟨fun x => by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    by_cases h : x ∈ Icc (0:ℝ) 1
    · have eq : Subtype.val ⁻¹' ({x} : Set ℝ) = {(⟨x,h⟩ : UnitPoint)} := by
        ext y; exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
      simp [eq]
    · have eq : (Subtype.val : UnitPoint → ℝ) ⁻¹' {x} = ∅ := by
        ext y; simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun e => h (e ▸ y.property)
      simp [eq]⟩

theorem Valuation.fromCake_mass (μ : Measure UnitPoint) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (x y : UnitPoint) : (Valuation.fromCake μ).mass x y = μ.real (Ioc x y) := by
  unfold Valuation.mass Valuation.fromCake
  rw [map_measureReal_apply_of_aemeasurable measurable_subtype_coe.aemeasurable measurableSet_Ioc]
  rfl

end
end Cake.NearCubic
