import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Expected query cost for capped trials with a uniform conditional failure bound.
The events can depend on all earlier trials and oracle replies. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Retry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A trial is reached precisely on its pending event. Indexing starts at zero. -/
def trialCount (pending : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' m : ℕ, (pending m).indicator (fun _ => 1) ω

theorem pending_measure_le_pow {pending : ℕ → Set Ω} {failure : ℝ≥0∞}
    (step : ∀ m, μ (pending (m + 1)) ≤ failure * μ (pending m)) (m : ℕ) :
    μ (pending m) ≤ failure ^ m := by
  induction m with
  | zero => simpa using (measure_mono (μ := μ) (subset_univ (pending 0)))
  | succ m ih =>
    rw [pow_succ']
    exact (step m).trans (mul_le_mul_right ih failure)

theorem expected_trialCount_le {pending : ℕ → Set Ω} {failure : ℝ≥0∞}
    (events : ∀ m, MeasurableSet (pending m))
    (step : ∀ m, μ (pending (m + 1)) ≤ failure * μ (pending m)) :
    (∫⁻ ω, trialCount pending ω ∂μ) ≤ (1 - failure)⁻¹ := by
  classical
  unfold trialCount
  rw [lintegral_tsum (fun m => (measurable_const.indicator (events m)).aemeasurable)]
  simp only [lintegral_indicator_fun_one, events]
  rw [← ENNReal.tsum_geometric]
  exact ENNReal.tsum_le_tsum (pending_measure_le_pow step)

/-- Finite geometric expectation implies that the stopping event occurs almost surely. -/
theorem ae_stops_of_pending_decay {pending : ℕ → Set Ω} {failure : ℝ≥0∞}
    (events : ∀ m, MeasurableSet (pending m))
    (step : ∀ m, μ (pending (m + 1)) ≤ failure * μ (pending m)) (hf : failure < 1) :
    ∀ᵐ ω ∂μ, ∃ m, ω ∉ pending m := by
  classical
  have meas : Measurable (trialCount pending) :=
    Measurable.tsum fun m => measurable_const.indicator (events m)
  have finite : (∫⁻ ω, trialCount pending ω ∂μ) ≠ ∞ := by
    have bound := expected_trialCount_le events step
    rw [← ENNReal.tsum_geometric] at bound
    exact (bound.trans_lt (tsum_geometric_lt_top.mpr hf)).ne
  filter_upwards [ae_lt_top meas finite] with ω hω
  by_contra! all
  apply hω.ne
  simp [trialCount, Set.indicator_of_mem, all]

/-- The expected bill includes every reached trial, including rejected ones. -/
theorem expected_capped_query_cost {pending : ℕ → Set Ω} {failure : ℝ≥0∞}
    {queries : ℕ → Ω → ℝ≥0∞} {cap : ℝ≥0∞}
    (events : ∀ m, MeasurableSet (pending m))
    (step : ∀ m, μ (pending (m + 1)) ≤ failure * μ (pending m))
    (charged : ∀ m ω, queries m ω ≤ (pending m).indicator (fun _ => cap) ω) :
    (∫⁻ ω, ∑' m, queries m ω ∂μ) ≤ cap * (1 - failure)⁻¹ := by
  classical
  calc
    (∫⁻ ω, ∑' m, queries m ω ∂μ) ≤ ∫⁻ ω, ∑' m, (pending m).indicator (fun _ => cap) ω ∂μ :=
      lintegral_mono fun ω => ENNReal.tsum_le_tsum (fun m => charged m ω)
    _ = cap * ∑' m, μ (pending m) := by
      rw [lintegral_tsum (fun m => (measurable_const.indicator (events m)).aemeasurable),
        ← ENNReal.tsum_mul_left]
      congr 1 with m
      rw [lintegral_indicator_const (events m), mul_comm]
    _ ≤ cap * (1 - failure)⁻¹ := by
      rw [← ENNReal.tsum_geometric]
      exact mul_le_mul_right (ENNReal.tsum_le_tsum (pending_measure_le_pow step)) cap

end Retry

end
end Cake.Cubic
