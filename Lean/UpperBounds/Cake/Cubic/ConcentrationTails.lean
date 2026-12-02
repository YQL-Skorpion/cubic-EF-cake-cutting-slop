import Cake.Cubic.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit consequences for the block contents, the bin capacities and
the bad mass deposited in bins. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem sum_expected_nonneg {X : I → Ω → ℝ} (s : Finset I) {b : ℝ}
    (bounded : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 b) :
    0 ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ :=
  Finset.sum_nonneg fun i hi => integral_nonneg_of_ae ((bounded i hi).mono fun _ => And.left)

/-- An upper cutoff at least four times the mean has failure probability at
most `exp (-cut / (2*b))`. Applied to reserved blocks and bad bin mass. -/
theorem measure_sum_large_le_exp {X : I → Ω → ℝ} (indep : iIndepFun X μ)
    (meas : ∀ i, Measurable (X i)) (s : Finset I) {b : ℝ} (hb : 0 < b)
    (bounded : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 b) (cut : ℝ)
    (hcut : 4 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ cut) :
    μ.real {ω | cut ≤ (∑ i ∈ s, X i) ω} ≤ Real.exp (-cut / (2 * b)) := by
  let E := ∑ i ∈ s, ∫ ω, X i ω ∂μ
  have hE : 0 ≤ E := sum_expected_nonneg s bounded
  have hs := measure_sum_ge_le_exp_bounded_mean indep meas s hb bounded cut (t := 1 / b)
    (div_nonneg zero_le_one hb.le)
  refine hs.trans (Real.exp_le_exp.mpr ?_)
  change -(1 / b) * cut + ((Real.exp ((1 / b) * b) - 1) / b) * E ≤ _
  rw [one_div_mul_cancel hb.ne']
  have hexp : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  calc
    _ ≤ -(1 / b) * cut + (2 / b) * E := add_le_add_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp hb.le) hE) _
    _ = (2 * E - cut) / b := by ring
    _ ≤ (-cut / 2) / b := div_le_div_of_nonneg_right (by linarith [show 4 * E ≤ cut from hcut]) hb.le
    _ = -cut / (2 * b) := by ring

private theorem exp_small_pos {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hden : 0 < 1 - x := by linarith
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ hden]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]

private theorem exp_small_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  rw [Real.exp_neg]
  have hden : 0 < 1 + x := by linarith
  refine (inv_anti₀ hden (by simpa [add_comm] using Real.add_one_le_exp x)).trans ?_
  rw [← one_div, div_le_iff₀ hden]
  nlinarith [pow_nonneg hx 3]

/-- Two relative-deviation bounds for the regular-bin balance test. The exponent
scales with the mean divided by the permitted size of one summand. -/
theorem measure_sum_relative_le_exp {X : I → Ω → ℝ} (indep : iIndepFun X μ)
    (meas : ∀ i, Measurable (X i)) (s : Finset I) {b : ℝ} (hb : 0 < b)
    (bounded : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 b) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let E := ∑ i ∈ s, ∫ ω, X i ω ∂μ
    μ.real {ω | (1 + d) * E ≤ (∑ i ∈ s, X i) ω} ≤ Real.exp (-(d ^ 2 / 8) * (E / b)) ∧
      μ.real {ω | (∑ i ∈ s, X i) ω ≤ (1 - d) * E} ≤ Real.exp (-(d ^ 2 / 8) * (E / b)) := by
  let E := ∑ i ∈ s, ∫ ω, X i ω ∂μ
  let z := d / 4
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hz' : z ≤ 1 / 2 := by dsimp [z]; linarith
  have hE : 0 ≤ E / b := div_nonneg (sum_expected_nonneg s bounded) hb.le
  refine ⟨?_, ?_⟩
  · have hupper := measure_sum_ge_le_exp_bounded_mean indep meas s hb bounded ((1 + d) * E)
      (t := z / b) (div_nonneg hz hb.le)
    refine hupper.trans (Real.exp_le_exp.mpr ?_)
    change -(z / b) * ((1 + d) * E) + ((Real.exp ((z / b) * b) - 1) / b) * E ≤ _
    rw [div_mul_cancel₀ z hb.ne']
    calc
      _ = (-z * (1 + d) + (Real.exp z - 1)) * (E / b) := by ring
      _ ≤ -(d ^ 2 / 8) * (E / b) := by
        apply mul_le_mul_of_nonneg_right _ hE
        have he := exp_small_pos hz hz'
        dsimp [z] at *
        nlinarith
  · have hlower := measure_sum_le_le_exp_bounded_mean indep meas s hb bounded ((1 - d) * E)
      (t := -z / b) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hb.le)
    refine hlower.trans (Real.exp_le_exp.mpr ?_)
    change -(-z / b) * ((1 - d) * E) + ((Real.exp ((-z / b) * b) - 1) / b) * E ≤ _
    rw [div_mul_cancel₀ (-z) hb.ne']
    calc
      _ = (z * (1 - d) + (Real.exp (-z) - 1)) * (E / b) := by ring
      _ ≤ -(d ^ 2 / 8) * (E / b) := by
        apply mul_le_mul_of_nonneg_right _ hE
        have he := exp_small_neg hz
        dsimp [z] at *
        nlinarith [sq_nonneg d]

end Cake.Cubic
