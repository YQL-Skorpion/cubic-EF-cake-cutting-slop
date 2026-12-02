import Cake.Cubic.ChartTrainingMachine
import Cake.Cubic.TrainingRate

/-! Apply the training estimate to physical points produced by the recorded
chart machine, including deletions and thresholds selected after replay. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem measurableSet_trainingFailure {A I Ω G : Type*} [Fintype A] [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : I → Ω → ℝ} (mf : ∀ i, Measurable (f i))
    {group : Ω → G} (mg : Measurable group) {eligible : Set Ω} (me : MeasurableSet eligible)
    (d : ℕ) (ε : ℝ≥0∞) :
    MeasurableSet (trainingFailure (A := A) μ f group eligible d ε) := by
  let J := {w : (I → ℚ) × Finset G // w.2.card ≤ d ∧
    ε < μ (thresholdSet f group eligible w.2 (fun i => w.1 i))}
  let family (j : J) := thresholdSet f group eligible j.val.2 (fun i => j.val.1 i)
  have repr : trainingFailure (A := A) μ f group eligible d ε = missesFamily family := by
    ext sample
    constructor
    · rintro ⟨t, deleted, few, mass, disjoint⟩
      obtain ⟨q, hq, misses⟩ := exists_rational_threshold_witness mass disjoint
      exact ⟨⟨(q, deleted), few, hq⟩, fun i member => Set.disjoint_left.mp misses ⟨i, rfl⟩ member⟩
    · rintro ⟨j, misses⟩
      exact ⟨fun i => j.val.1 i, j.val.2, j.property.1, j.property.2,
        Set.disjoint_left.mpr fun _ ⟨i, hx⟩ member => misses i (hx ▸ member)⟩
  rw [repr]
  exact measurableSet_missesFamily (family := family) (fun j =>
    measurableSet_thresholdSet mf mg me j.val.2 (fun i => j.val.1 i))

variable {n : ℕ}

def chartSampleLaw (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n)) : Measure ℝ :=
  (ENNReal.ofReal (total i C))⁻¹ •
    ((virtualChartLayout C).joined (v i)).measure.restrict (Ioc 0 (virtualChartLayout C).length)

theorem isProbabilityMeasure_chartSampleLaw (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (positive : 0 < total i C) : IsProbabilityMeasure (chartSampleLaw v i C) where
  measure_univ := by
    unfold chartSampleLaw
    let L := virtualChartLayout C
    have mass : (L.joined (v i)).mass 0 L.length = total i C :=
      (L.joined_total (v i)).trans (virtualChartLayout_total v i C sound)
    have full : (L.joined (v i)).measure (Ioc 0 L.length) = ENNReal.ofReal (total i C) := by
      rw [← mass]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, full,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr positive).ne' ENNReal.ofReal_ne_top]

theorem chartTraining_machine_rate {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    [Countable G] (deletionFactor decay : ℕ) {ε : ℝ} (εpositive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ v (π : ReplyPolicy v) (i : Fin n) (chart : List (Cell n)),
      Sound v chart → 0 < total i chart →
      ∀ (f : Fin k → ℝ → ℝ), (∀ j, Measurable (f j)) →
      ∀ (group : ℝ → G), Measurable group → ∀ eligible : Set ℝ, MeasurableSet eligible →
      tapeLaw {tape | (fun j : Fin (C*k) => (pricedTrainingResult i chart π tape j).point) ∈
        trainingFailure (chartSampleLaw v i chart) f group eligible
          (deletionFactor * k) (ENNReal.ofReal ε)} ≤ (2⁻¹ : ℝ≥0∞) ^ (decay * k) := by
  obtain ⟨C, positiveC, rate⟩ := exists_linear_training_sample (Ω := ℝ) (G := G) deletionFactor decay εpositive
  refine ⟨C, positiveC, ?_⟩
  intro k positiveK v π i chart sound positive f mf group mg eligible me
  let μ := chartSampleLaw v i chart
  let points := fun tape (j : Fin (C*k)) => (pricedTrainingResult i chart π tape j).point
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_chartSampleLaw v i chart sound positive
  have measurablePoints : Measurable points := measurable_pi_lambda _ (fun j =>
    measurable_sample_point.comp ((measurable_pi_apply j).comp (measurable_pricedTrainingResult i chart π)))
  change tapeLaw (points ⁻¹' trainingFailure μ f group eligible (deletionFactor * k) (ENNReal.ofReal ε)) ≤ _
  rw [← Measure.map_apply measurablePoints (measurableSet_trainingFailure μ mf mg me _ _)]
  rw [show tapeLaw.map points = sampleLaw μ from pricedTrainingResult_law i chart π sound positive]
  exact rate k positiveK μ f mf group mg eligible me

end
end Cake.Cubic
