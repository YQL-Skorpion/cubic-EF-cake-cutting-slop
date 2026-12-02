import Cake.Cubic.CertificateDrainScale
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Absolute choices for the drain's price cap, reserve count, and coupon
cap. Logarithmic reserves give a polynomially decreasing residue cap. -/

namespace Cake.Cubic.DrainParameters

noncomputable section

def priceUnit (n : ℕ) : ℝ := 1 / (16777216 * (n : ℝ)^2)
def blockCount (n : ℕ) : ℕ := ⌈128 * Real.log (2 * (n : ℝ))⌉₊
def couponCount (n : ℕ) : ℕ := 16*n
def residueCap (n : ℕ) : ℝ := 4096 * (n : ℝ) * priceUnit n * blockCount n
def badTolerance : ℝ := 1/1000000
def endpointTolerance : ℝ := 1/16

theorem good_block_constants :
    0 < badTolerance ∧ 0 < endpointTolerance ∧ 128*badTolerance ≤ endpointTolerance/100 := by
  norm_num [badTolerance, endpointTolerance]

theorem priceUnit_pos {n : ℕ} (hn : 0 < n) : 0 < priceUnit n := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold priceUnit
  positivity

theorem priceUnit_small {n : ℕ} (hn : 0 < n) :
    priceUnit n ≤ 1 / (1024 * (n : ℝ)^2) := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold priceUnit
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

private theorem log_two_population {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * (n : ℝ)) := by
  have nlarge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have positive : 0 < 2 * (n : ℝ) := by linarith
  apply (Real.le_log_iff_exp_le positive).mpr
  linarith [Real.exp_one_lt_three]

theorem blockCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < blockCount n := by
  have ceil : 128 * Real.log (2 * (n : ℝ)) ≤ (blockCount n : ℝ) := Nat.le_ceil _
  have log := log_two_population hn
  have positive : 0 < (blockCount n : ℝ) := by linarith
  exact_mod_cast positive

theorem blockCount_le_log {n : ℕ} (hn : 2 ≤ n) :
    (blockCount n : ℝ) ≤ 129 * Real.log (2 * (n : ℝ)) := by
  have log := log_two_population hn
  have hi : (blockCount n : ℝ) < 128 * Real.log (2 * (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

theorem blockCount_le_population {n : ℕ} (hn : 2 ≤ n) :
    blockCount n ≤ 258*n := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have log := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (n : ℝ))
  have cap := blockCount_le_log hn
  exact_mod_cast (show (blockCount n : ℝ) ≤ 258 * (n : ℝ) by linarith)

theorem blockCount_error {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.exp (-(blockCount n : ℝ) / 8) ≤ 1/100 := by
  have nlarge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by linarith
  have np2 : 1 ≤ 2 * (n : ℝ) := by linarith
  have ceil : 128 * Real.log (2 * (n : ℝ)) ≤ (blockCount n : ℝ) := Nat.le_ceil _
  have exponent : -(blockCount n : ℝ) / 8 ≤ -(16 * Real.log (2 * (n : ℝ))) := by linarith
  have expBound := Real.exp_le_exp.mpr exponent
  have identity : Real.exp (-(16 * Real.log (2 * (n : ℝ)))) = ((2 * (n : ℝ))⁻¹)^16 := by
    rw [Real.exp_neg, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity), inv_pow]
  rw [identity] at expBound
  refine (mul_le_mul_of_nonneg_left expBound np.le).trans ?_
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have powers : (2 * (n : ℝ)) ^ 5 ≤ (2 * (n : ℝ)) ^ 16 := pow_le_pow_right₀ np2 (by norm_num)
  have small : (100 : ℝ) * n ≤ (2 * (n : ℝ)) ^ 5 := by
    have fourth : (2 : ℝ)^4 ≤ (n : ℝ)^4 := pow_le_pow_left₀ (by norm_num) nlarge _
    have mul := mul_le_mul_of_nonneg_right fourth np.le
    rw [mul_pow, pow_succ]
    norm_num at *
    linarith
  linarith [small.trans powers]

theorem linear_trials_error {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (2⁻¹ : ℝ) ^ couponCount n ≤ 1/100 := by
  have bound : 100*n ≤ 2 ^ couponCount n := by
    calc
      100*n ≤ 2^7 * (2^n) :=
        Nat.mul_le_mul (by norm_num) (Nat.lt_two_pow_self (n := n)).le
      _ = 2^(7+n) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by unfold couponCount; omega)
  have realBound : (100 : ℝ)*n ≤ (2 : ℝ)^couponCount n := by exact_mod_cast bound
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

theorem residueCap_nonneg (n : ℕ) : 0 ≤ residueCap n := by
  unfold residueCap priceUnit
  positivity

theorem residueCap_log {n : ℕ} (hn : 2 ≤ n) :
    residueCap n ≤ (129/4096 : ℝ) * Real.log (2 * (n : ℝ)) / n := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : residueCap n = ((blockCount n : ℝ) / (4096 * (n : ℝ))) := by
    unfold residueCap priceUnit
    field_simp
    ring
  rw [eq]
  calc
    _ ≤ (129 * Real.log (2 * (n : ℝ))) / (4096 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (blockCount_le_log hn) (by positivity)
    _ = _ := by ring

theorem residueCap_small {n : ℕ} (hn : 2 ≤ n) : residueCap n ≤ 1/8 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have log := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (n : ℝ))
  apply (residueCap_log hn).trans
  apply (div_le_iff₀ np).mpr
  linarith

theorem residueCap_polynomial (factor : ℝ) (hFactor : 0 < factor) (degree : ℕ) :
    ∃ repeats : ℕ, ∀ n : ℕ, 2 ≤ n →
      residueCap n ^ repeats ≤ 1 / (factor * (n : ℝ)^degree) :=
  drain_fixed_repetitions residueCap (by norm_num : 0 ≤ (129/4096 : ℝ)) residueCap_nonneg
    (fun _ => residueCap_small) (fun _ => residueCap_log) factor hFactor degree

end
end Cake.Cubic.DrainParameters
