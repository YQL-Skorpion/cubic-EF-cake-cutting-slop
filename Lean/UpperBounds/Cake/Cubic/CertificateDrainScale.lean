import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The polynomial residue reduction

Corollary 7 uses a fixed number of drains because the per-drain fraction
already decreases with population. These estimates connect that statement
to the cross margins used for the final child. -/
namespace Cake.Cubic

open Filter Set
open scoped Topology
noncomputable section

/-- An eventual square bound follows directly from the logarithmic
fraction; a fourth power avoids fractional powers in the conclusion. -/
theorem drain_square_bound {r C k : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (original : r ≤ C * Real.log (2 * k) / k) (large : 512 * C ^ 4 ≤ k) :
    r ^ 2 ≤ 1 / k := by
  let q := (2 * k) ^ (1 / 4 : ℝ)
  have q4 : q ^ 4 = 2 * k := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have logBound : Real.log (2 * k) ≤ 4 * q := by
    have h := Real.log_le_rpow_div (x := 2 * k) (ε := (1 / 4 : ℝ)) (by positivity) (by norm_num)
    dsimp [q]
    linarith
  have product : r * k ≤ 4 * C * q := by
    have lower := (le_div_iff₀ hk).mp original
    have upper := mul_le_mul_of_nonneg_left logBound hC
    linarith
  have raised := pow_le_pow_left₀ (mul_nonneg hr hk.le) product 4
  have step : (r * k) ^ 4 ≤ k ^ 2 := by
    refine raised.trans ?_
    rw [mul_pow, mul_pow, q4]
    nlinarith [mul_le_mul_of_nonneg_right large hk.le]
  have squared : (r ^ 2 * k) ^ 2 ≤ 1 := by
    have h : (r ^ 2 * k) ^ 2 * k ^ 2 ≤ 1 * k ^ 2 := by
      convert step using 1 <;> ring
    exact le_of_mul_le_mul_right h (by positivity)
  by_contra! h
  have bad : 1 < r ^ 2 * k := (div_lt_iff₀ hk).mp h
  nlinarith [sq_nonneg (r ^ 2 * k - 1)]

/-- Apply a uniform number of drains to get any fixed inverse polynomial
factor. All powers in the resulting bound have natural exponents. -/
theorem drain_fixed_repetitions (r : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (rnonneg : ∀ k, 0 ≤ r k)
    (uniformCap : ∀ k, 2 ≤ k → r k ≤ 1 / 8)
    (logCap : ∀ k, 2 ≤ k → r k ≤ C * Real.log (2 * (k : ℝ)) / k)
    (factor : ℝ) (hFactor : 0 < factor) (degree : ℕ) :
    ∃ drains : ℕ, ∀ k : ℕ, 2 ≤ k → r k ^ drains ≤ 1 / (factor * (k : ℝ) ^ degree) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max 2 (512 * C ^ 4))
  have hK2 : (2 : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < (K : ℝ) := by linarith
  have hKlarge : 512 * C ^ 4 ≤ K := (le_max_right _ _).trans hK
  let goal : ℝ := min (1 / factor) (1 / (factor * (K : ℝ) ^ degree))
  have goalPositive : 0 < goal := by dsimp [goal]; positivity
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (lim.eventually (Iio_mem_nhds goalPositive))
  have smallT : (1 / 8 : ℝ) ^ T ≤ goal := (hT T le_rfl).le
  refine ⟨2 * degree + T, fun k hk => ?_⟩
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have rT : r k ^ T ≤ goal :=
    (pow_le_pow_left₀ (rnonneg k) (uniformCap k hk) T).trans smallT
  have rT0 : 0 ≤ r k ^ T := pow_nonneg (rnonneg k) _
  rw [pow_add, pow_mul]
  by_cases large : K ≤ k
  · have klarge := hKlarge.trans (Nat.cast_le.mpr large)
    have sq := drain_square_bound kpos hC (rnonneg k) (logCap k hk) klarge
    have sqP := pow_le_pow_left₀ (sq_nonneg _) sq degree
    have goalBound : goal ≤ 1 / factor := min_le_left ..
    calc
      (r k ^ 2) ^ degree * r k ^ T ≤ (1 / (k : ℝ)) ^ degree * (1 / factor) :=
        mul_le_mul sqP (rT.trans goalBound) rT0 (by positivity)
      _ = 1 / (factor * (k : ℝ) ^ degree) := by rw [one_div_pow]; field_simp
  · have ksmall : (k : ℝ) ≤ K := Nat.cast_le.mpr (Nat.le_of_not_ge large)
    have rP : (r k ^ 2) ^ degree ≤ 1 := by
      have rone : r k ≤ 1 := (uniformCap k hk).trans (by norm_num)
      have rr := pow_le_pow_left₀ (rnonneg k) rone 2
      simpa using pow_le_pow_left₀ (sq_nonneg (r k)) rr degree
    have goalBound : goal ≤ 1 / (factor * (K : ℝ) ^ degree) := min_le_right ..
    calc
      (r k ^ 2) ^ degree * r k ^ T ≤ 1 * (1 / (factor * (K : ℝ) ^ degree)) :=
        mul_le_mul rP (rT.trans goalBound) rT0 (by norm_num)
      _ ≤ 1 / (factor * (k : ℝ) ^ degree) := by
        rw [one_mul]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kpos.le ksmall degree) hFactor.le)

theorem repeated_drain_mass (mass : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (step : ∀ t, mass (t + 1) ≤ r * mass t) (t : ℕ) :
    mass t ≤ r ^ t * mass 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      mass (t + 1) ≤ r * mass t := step t
      _ ≤ r * (r ^ t * mass 0) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (t + 1) * mass 0 := by rw [pow_succ', mul_assoc]

/-- In the large-buffer branch the existing cross margin, scaled by the
advertised polynomial factor, already pays for the entire residue. -/
theorem omitted_buffer_bound {k L d τ γ : ℝ} (hk : 0 < k)
    (size : γ = 4 * (L * d) / τ) (largeBuffer : 1 / (8 * k) ≤ γ) :
    1 ≤ (32 * k * L / τ) * d := by
  have p : 0 < 8 * k := by positivity
  have large := (div_le_iff₀ p).mp largeBuffer
  rw [size] at large
  calc
    1 ≤ 4 * (L * d) / τ * (8 * k) := large
    _ = (32 * k * L / τ) * d := by ring

end
end Cake.Cubic
