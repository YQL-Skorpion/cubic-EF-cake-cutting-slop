import Cake.Cubic.WeightedTags
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Use one draw to select a group by its known mass and a separate fresh
draw to sample from that group. This implements the finite mixture of the
group sampling laws. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def weightedSample (weight : Fin m → ℝ) (default : Fin m) (inside : Fin m → UnitPoint → Ω)
    (seeds : UnitPoint × UnitPoint) : Ω := inside (weightedTag weight default seeds.1) seeds.2

theorem weightedSample_measurable (weight : Fin m → ℝ) (default : Fin m)
    {inside : Fin m → UnitPoint → Ω} (measurableInside : ∀ g, Measurable (inside g)) :
    Measurable (weightedSample weight default inside) := by
  have lookup : Measurable (fun p : Fin m × UnitPoint => inside p.1 p.2) :=
    measurable_from_prod_countable_right measurableInside
  exact lookup.comp (((weightedTag_measurable weight default).comp measurable_fst).prodMk measurable_snd)

/-- The oracle may remember the first draw and use it when answering the
interior draw. Each conditional law still determines the mixture. -/
theorem weightedSample_adaptive_law (weight : Fin m → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (normalized : (∑ i, weight i) = 1) (default : Fin m)
    {inside : UnitPoint × Fin m × UnitPoint → Ω} (measurableInside : Measurable inside)
    (law : Fin m → Measure Ω)
    (eachLaw : ∀ u, uniformUnit.map (fun v => inside (u, weightedTag weight default u, v)) =
      law (weightedTag weight default u)) :
    (uniformUnit.prod uniformUnit).map (fun uv => inside (uv.1, weightedTag weight default uv.1, uv.2)) =
      Measure.sum (fun g => ENNReal.ofReal (weight g) • law g) := by
  ext event measurableEvent
  have measurableMix : Measurable (fun uv : UnitPoint × UnitPoint =>
      inside (uv.1, weightedTag weight default uv.1, uv.2)) :=
    measurableInside.comp (measurable_fst.prodMk
      (((weightedTag_measurable weight default).comp measurable_fst).prodMk measurable_snd))
  rw [Measure.map_apply measurableMix measurableEvent, Measure.prod_apply (measurableMix measurableEvent),
    Measure.sum_apply _ measurableEvent, tsum_fintype]
  have sectionLaw (u : UnitPoint) :
      uniformUnit (Prod.mk u ⁻¹' ((fun uv => inside (uv.1, weightedTag weight default uv.1, uv.2)) ⁻¹' event)) =
      law (weightedTag weight default u) event := by
    have measurableSection : Measurable (fun w : UnitPoint => inside (u, weightedTag weight default u, w)) :=
      measurableInside.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← eachLaw u, Measure.map_apply measurableSection measurableEvent]
    rfl
  simp_rw [sectionLaw]
  have measurableLoad : Measurable (fun i : Fin m => law i event) := measurable_of_finite _
  rw [← lintegral_map measurableLoad (weightedTag_measurable weight default), lintegral_fintype]
  simp_rw [weightedTag_law weight nonnegative normalized default, Measure.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The law of the physical sample is the weighted sum of the group laws,
even though the queried group is selected from the first random reply. -/
theorem weightedSample_law (weight : Fin m → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (normalized : (∑ i, weight i) = 1) (default : Fin m) {inside : Fin m → UnitPoint → Ω}
    (measurableInside : ∀ g, Measurable (inside g)) (law : Fin m → Measure Ω)
    (eachLaw : ∀ g, uniformUnit.map (inside g) = law g) :
    (uniformUnit.prod uniformUnit).map (weightedSample weight default inside) =
      Measure.sum (fun g => ENNReal.ofReal (weight g) • law g) := by
  have measurableLookup : Measurable (fun p : Fin m × UnitPoint => inside p.1 p.2) :=
    measurable_from_prod_countable_right measurableInside
  exact weightedSample_adaptive_law weight nonnegative normalized default
    (measurableLookup.comp measurable_snd) law (fun u => eachLaw (weightedTag weight default u))

end
end Cake.Cubic
