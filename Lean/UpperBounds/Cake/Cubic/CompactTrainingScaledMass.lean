import Cake.Cubic.CompactTrainingMass

/-! Converting the normalized tagged endpoint probability to a raw mass
bound on the original bank, including parents with zero owner value. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Finset Set
open scoped ENNReal Classical
noncomputable section

variable {n q m : ℕ}

theorem stockSampleLaw_apply_nonnegative (v : Fin n → Valuation) (h : Fin n)
    (stock : Stock q n) (sound : ∀ g, Sound v (stock g))
    (nonnegative : ∀ g, 0 ≤ total h (stock g)) (positive : 0 < ∑ g, total h (stock g))
    {E : Set (Fin q × ℝ)} (measurableE : MeasurableSet E) :
    stockSampleLaw v h stock E =
      ENNReal.ofReal ((∑ g, stockEndpointMass v h stock E g) / ∑ g, total h (stock g)) := by
  let totalMass := ∑ g, total h (stock g)
  have totalPositive : 0 < totalMass := positive
  unfold stockSampleLaw
  rw [Measure.sum_apply _ measurableE, tsum_fintype]
  calc
    _ = ∑ g, ENNReal.ofReal (stockEndpointMass v h stock E g / totalMass) := by
      apply Finset.sum_congr rfl
      intro g _
      let L := virtualChartLayout (stock g)
      let μ := (L.joined (v h)).measure.restrict (Ioc 0 L.length)
      let event := Prod.mk g ⁻¹' E
      have embed : Measurable (fun x : ℝ => (g,x)) := measurable_const.prodMk measurable_id
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply embed measurableE,
        chartSampleLaw, Measure.smul_apply, smul_eq_mul]
      change ENNReal.ofReal (total h (stock g) / totalMass) *
          ((ENNReal.ofReal (total h (stock g)))⁻¹ * μ event) =
        ENNReal.ofReal (μ.real event / totalMass)
      by_cases parent : 0 < total h (stock g)
      · rw [← ENNReal.ofReal_toReal (measure_ne_top μ event), ← ENNReal.div_eq_inv_mul,
          ← ENNReal.ofReal_div_of_pos parent, ← ENNReal.ofReal_mul (div_nonneg parent.le totalPositive.le)]
        congr 1
        field_simp [parent.ne', totalPositive.ne']
        rfl
      · have empty : total h (stock g) = 0 := le_antisymm (le_of_not_gt parent) (nonnegative g)
        have mass : (L.joined (v h)).mass 0 L.length = total h (stock g) :=
          (L.joined_total (v h)).trans (virtualChartLayout_total v h (stock g) (sound g))
        have zero : μ univ = 0 := by
          unfold μ
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (measure_ne_top (L.joined (v h)).measure _)]
          change ENNReal.ofReal ((L.joined (v h)).mass 0 L.length) = 0
          rw [mass, empty, ENNReal.ofReal_zero]
        have μzero : μ event = 0 := measure_mono_null (Set.subset_univ _) zero
        have realZero : μ.real event = 0 := by simp [Measure.real, μzero]
        simp [empty, μzero, realZero]
    _ = _ := by
      have nonneg (g : Fin q) : 0 ≤ stockEndpointMass v h stock E g / totalMass :=
        div_nonneg measureReal_nonneg totalPositive.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => nonneg g), ← Finset.sum_div]

theorem compactLearned_scaled_mass_le (v : Fin n → Valuation) (stock : Stock q n) (scale : Fin n → ℝ)
    (h : Fin n) (rounds : ℕ) (u : ℝ) (live : Finset (Fin q)) (out : Fin m → GroupedSample q n)
    (valid : (groupedFeatureTable stock out).Valid v)
    (stockNonnegative : ∀ g, 0 ≤ total h (stock g)) (stockPositive : 0 < ∑ g, total h (stock g))
    (scaleNonnegative : 0 ≤ scale h) {ε : ℝ} (εnonnegative : 0 ≤ ε)
    (good : compactRecordPoints out ∉ compactMissedCenter v h stock scale live rounds (ENNReal.ofReal ε))
    (R : CompactTraining ((groupedFeatureTable stock out).featureValue scale)
      ((groupedFeatureTable stock out).compactLocalOffers Finset.univ live) h u rounds live) :
    scale h * (∑ g, stockEndpointMass v h stock (compactLearnedEvent v stock scale h live R.remaining R.threshold) g)
      ≤ ε * ∑ g, scale h * total h (stock g) := by
  have bound := compactLearned_mass_le v stock scale h rounds u live out valid (ENNReal.ofReal ε) good R
  rw [stockSampleLaw_apply_nonnegative v h stock valid.1 stockNonnegative stockPositive
    (measurableSet_compactLearnedEvent v stock scale h live R.remaining R.threshold),
    ENNReal.ofReal_le_ofReal_iff εnonnegative] at bound
  calc
    _ ≤ scale h * (ε * ∑ g, total h (stock g)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ stockPositive).mp bound) scaleNonnegative
    _ = _ := by simp only [← Finset.mul_sum]; ring

end
end Cake.Cubic
