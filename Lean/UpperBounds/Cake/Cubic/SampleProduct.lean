import Cake.Cubic.ValueSampling
import Mathlib.MeasureTheory.Constructions.Pi

/-! The point marked at a value-uniform seed is almost surely unique.
Consequently, a finite block of value-coordinate samples has the product
law even if the reply selector for one mark can see all seeds in the block. -/

namespace Cake.Cubic

open MeasureTheory Set NearCubic
open scoped ENNReal
noncomputable section

instance : NullSingletonClass uniformUnit where
  measure_singleton u := by
    have emb : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [uniformUnit, Measure.comap_apply _ emb.injective
      (fun _ => emb.measurableSet_image.mpr) _ (measurableSet_singleton u), image_singleton]
    exact measure_singleton u.val

theorem ae_unique_value_mark (v : Valuation) {a b : ℝ} (positive : 0 < v.mass a b) :
    ∀ᵐ u ∂uniformUnit, ∀ x y : ℝ, v.mass a x = u.val * v.mass a b →
      v.mass a y = u.val * v.mass a b → x = y := by
  let exceptional := (fun u : UnitPoint => u.val * v.mass a b) ⁻¹'
    (range fun q : ℚ => v.mass a (q : ℝ))
  have countable : exceptional.Countable := (countable_range _).preimage (by
    intro s t equal
    exact Subtype.ext ((mul_left_inj' positive.ne').mp equal))
  have good : ∀ᵐ u ∂uniformUnit, u ∉ exceptional := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using countable.measure_zero uniformUnit
  filter_upwards [good] with u okay x y hx hy
  by_contra different
  have rational : ∃ q : ℚ, min x y < (q : ℝ) ∧ (q : ℝ) < max x y :=
    exists_rat_btwn (min_lt_max.mpr different)
  obtain ⟨q, left, right⟩ := rational
  have a₁ : v.mass a (min x y) = u.val * v.mass a b := by
    rcases le_total x y with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have a₂ : v.mass a (max x y) = u.val * v.mass a b := by
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  apply okay
  refine ⟨q, ?_⟩
  change v.mass a q = u.val * v.mass a b
  apply le_antisymm
  · rw [← a₂]
    exact mass_monotone v a right.le
  · rw [← a₁]
    exact mass_monotone v a left.le

theorem exists_measurable_value_mark (v : Valuation) {a b : ℝ} (positive : 0 < v.mass a b) :
    ∃ f : UnitPoint → ℝ, Measurable f ∧
      (∀ u, f u ∈ Icc a b) ∧ (∀ u, v.mass a (f u) = u.val * v.mass a b) := by
  have order : a ≤ b := by
    by_contra! h
    have zero : v.mass a b = 0 := by simp [Valuation.mass, Ioc_eq_empty_of_le h.le]
    linarith
  have any (u : UnitPoint) : ∃ y ∈ Icc a b, v.mass a y = u.val * v.mass a b :=
    v.cut_exists order (mul_nonneg u.property.1 positive.le)
      (mul_le_of_le_one_left positive.le u.property.2)
  choose f within hits using any
  refine ⟨f, ?_, within, hits⟩
  apply Monotone.measurable
  intro u w uw
  by_contra! h
  have compare := mass_monotone v a h.le
  rw [hits, hits] at compare
  have wu : w.val ≤ u.val := (mul_le_mul_iff_left₀ positive).mp compare
  have same : u = w := Subtype.ext (le_antisymm uw wu)
  exact h.not_ge (same ▸ le_rfl)

/-- The prescribed joint law of the seeds is the only randomness premise.
Every legal array of returned marks has the product of the intended laws. -/
theorem valueMark_product_law {E I : Type*} [MeasurableSpace E] [Fintype I]
    (μ : Measure E) (v : I → Valuation) (a b : I → ℝ)
    (positive : ∀ i, 0 < (v i).mass (a i) (b i))
    {seed : E → I → UnitPoint} (measurableSeed : Measurable seed)
    (seedLaw : μ.map seed = Measure.pi fun _ : I => uniformUnit)
    (out : E → I → ℝ)
    (hits : ∀ z i, (v i).mass (a i) (out z i) = (seed z i).val * (v i).mass (a i) (b i)) :
    μ.map out = Measure.pi fun i =>
      (ENNReal.ofReal ((v i).mass (a i) (b i)))⁻¹ • (v i).measure.restrict (Ioc (a i) (b i)) := by
  classical
  choose f measured fWithin fHits using fun i => exists_measurable_value_mark (v i) (positive i)
  let model := fun u : I → UnitPoint => fun i => f i (u i)
  have modelMeasurable : Measurable model :=
    measurable_pi_lambda _ (fun i => (measured i).comp (measurable_pi_apply i))
  have good (i : I) : ∀ᵐ z ∂μ, ∀ x y : ℝ,
      (v i).mass (a i) x = (seed z i).val * (v i).mass (a i) (b i) →
      (v i).mass (a i) y = (seed z i).val * (v i).mass (a i) (b i) → x = y := by
    have same : μ.map (fun z => seed z i) = uniformUnit := by
      rw [show (fun z => seed z i) = Function.eval i ∘ seed from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurableSeed, seedLaw]
      exact (measurePreserving_eval (μ := fun _ : I => uniformUnit) i).map_eq
    have actual := ae_unique_value_mark (v i) (positive i)
    rw [← same] at actual
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurableSeed).aemeasurable actual
  have congruent : out =ᵐ[μ] model ∘ seed := by
    rw [← ae_all_iff] at good
    filter_upwards [good] with z hz
    funext i
    exact hz i _ _ (hits z i) (fHits i (seed z i))
  haveI finiteMap (i : I) : IsProbabilityMeasure (uniformUnit.map (f i)) :=
    Measure.isProbabilityMeasure_map (measured i).aemeasurable
  rw [Measure.map_congr congruent, ← Measure.map_map modelMeasurable measurableSeed, seedLaw]
  have law := Measure.pi_map_pi (μ := fun _ : I => uniformUnit)
    (fun i => (measured i).aemeasurable)
  rw [show model = (fun (u : I → UnitPoint) i => f i (u i)) from rfl, law]
  simp_rw [legal_value_draw_law _ (positive _) (fWithin _) (fHits _)]

end
end Cake.Cubic
