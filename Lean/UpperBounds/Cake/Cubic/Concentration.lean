import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean-sensitive concentration for the bounded independent masses used
for coupon blocks, random bins and bad mass in the cubic protocol. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem exp_secant {x b : ℝ} (hb : 0 < b) (hx : x ∈ Icc 0 b) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + ((Real.exp (t * b) - 1) / b) * x := by
  have hq0 : 0 ≤ x / b := div_nonneg hx.1 hb.le
  have hq1 : x / b ≤ 1 := (div_le_one hb).mpr hx.2
  have bound := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * b))
    (sub_nonneg.mpr hq1) hq0 (by linarith : (1 - x / b) + x / b = 1)
  have arg_eq : (x / b) * (t * b) = t * x := by field_simp
  simp only [smul_eq_mul, mul_zero, zero_add, arg_eq, Real.exp_zero, mul_one] at bound
  have rhs_eq : 1 - x / b + (x / b) * Real.exp (t * b) =
      1 + ((Real.exp (t * b) - 1) / b) * x := by ring
  exact bound.trans_eq rhs_eq

omit [IsProbabilityMeasure μ] in
private theorem integrable_exp_of_ae_bounded [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {b : ℝ} (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 b) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  refine Integrable.of_bound ((hX.const_mul t).exp.aestronglyMeasurable) (Real.exp (|t| * b)) ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (le_abs_self _).trans (by
    rw [abs_mul, abs_of_nonneg hω.1]
    exact mul_le_mul_of_nonneg_left hω.2 (abs_nonneg _))

/-- The exponential moment of a variable in `[0,b]` is bounded in terms
of its mean, for either sign of the exponent. -/
theorem mgf_le_exp_bounded_mean {X : Ω → ℝ} (hX : AEMeasurable X μ) {b : ℝ}
    (hb : 0 < b) (bounded : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 b) (t : ℝ) :
    mgf X μ t ≤ Real.exp (((Real.exp (t * b) - 1) / b) * ∫ ω, X ω ∂μ) := by
  let c := (Real.exp (t * b) - 1) / b
  have h_int : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable b (by
    filter_upwards [bounded] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2)
  have cX : Integrable (fun ω => c * X ω) μ := h_int.const_mul c
  have h_exp := integrable_exp_of_ae_bounded hX bounded t
  calc
    mgf X μ t ≤ ∫ ω, 1 + c * X ω ∂μ := by
      apply integral_mono_ae h_exp ((integrable_const _).add cX)
      filter_upwards [bounded] with ω hω
      exact exp_secant hb hω t
    _ = 1 + c * ∫ ω, X ω ∂μ := by
      rw [integral_add (integrable_const _) cX, integral_const_mul]; simp
    _ ≤ Real.exp (c * ∫ ω, X ω ∂μ) := by simpa [add_comm] using Real.add_one_le_exp (c * ∫ ω, X ω ∂μ)

/-- Independence multiplies the individual moment bounds. The resulting
exponent is proportional to the total mean rather than to the number of terms. -/
theorem mgf_sum_le_exp_bounded_mean {X : I → Ω → ℝ} (indep : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (s : Finset I) {b : ℝ} (hb : 0 < b)
    (bounded : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 b) (t : ℝ) :
    mgf (∑ i ∈ s, X i) μ t ≤
      Real.exp (((Real.exp (t * b) - 1) / b) * ∑ i ∈ s, ∫ ω, X i ω ∂μ) := by
  rw [indep.mgf_sum₀ meas s, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => mgf_nonneg)
    (fun i hi => mgf_le_exp_bounded_mean (meas i) hb (bounded i hi) t)

/-- Upper-tail bound for a sum of independent variables in `[0,b]`. -/
theorem measure_sum_ge_le_exp_bounded_mean {X : I → Ω → ℝ} (indep : iIndepFun X μ)
    (meas : ∀ i, Measurable (X i)) (s : Finset I) {b : ℝ} (hb : 0 < b)
    (bounded : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 b) (cut : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | cut ≤ (∑ i ∈ s, X i) ω} ≤
      Real.exp (-t * cut + ((Real.exp (t * b) - 1) / b) * ∑ i ∈ s, ∫ ω, X i ω ∂μ) := by
  have h_int : Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i) ω)) μ :=
    indep.integrable_exp_mul_sum meas (fun i hi =>
      integrable_exp_of_ae_bounded (meas i).aemeasurable (bounded i hi) t)
  rw [Real.exp_add]
  exact (measure_ge_le_exp_mul_mgf cut ht h_int).trans
    (mul_le_mul_of_nonneg_left (mgf_sum_le_exp_bounded_mean indep
      (fun i => (meas i).aemeasurable) s hb bounded t) (Real.exp_nonneg _))

/-- Lower-tail bound for a sum of independent variables in `[0,b]`. -/
theorem measure_sum_le_le_exp_bounded_mean {X : I → Ω → ℝ} (indep : iIndepFun X μ)
    (meas : ∀ i, Measurable (X i)) (s : Finset I) {b : ℝ} (hb : 0 < b)
    (bounded : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 b) (cut : ℝ) {t : ℝ} (ht : t ≤ 0) :
    μ.real {ω | (∑ i ∈ s, X i) ω ≤ cut} ≤
      Real.exp (-t * cut + ((Real.exp (t * b) - 1) / b) * ∑ i ∈ s, ∫ ω, X i ω ∂μ) := by
  have h_int : Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i) ω)) μ :=
    indep.integrable_exp_mul_sum meas (fun i hi =>
      integrable_exp_of_ae_bounded (meas i).aemeasurable (bounded i hi) t)
  rw [Real.exp_add]
  exact (measure_le_le_exp_mul_mgf cut ht h_int).trans
    (mul_le_mul_of_nonneg_left (mgf_sum_le_exp_bounded_mean indep
      (fun i => (meas i).aemeasurable) s hb bounded t) (Real.exp_nonneg _))

end Cake.Cubic
