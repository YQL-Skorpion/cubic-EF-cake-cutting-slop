import Cake.Cubic.TrainingSample
import Mathlib.Data.Nat.Choose.Sum

/-! A linear training sample is enough. Weighting the binomial coefficients
before summing avoids an extra factor of the logarithm of the population. -/

namespace Cake.Cubic

open Finset MeasureTheory
open scoped ENNReal

theorem choose_sum_le_weighted (N d : ℕ) (C : ℝ) (hC : 1 ≤ C) (hd : d ≤ N) :
    ((∑ j ∈ Iic d, N.choose j : ℕ) : ℝ) ≤ C ^ d * (1 + C⁻¹) ^ N := by
  have positive : 0 < C := zero_lt_one.trans_le hC
  rw [Nat.cast_sum]
  calc
    (∑ j ∈ Iic d, (N.choose j : ℝ)) ≤ ∑ j ∈ Iic d, C ^ d * ((C⁻¹) ^ j * (N.choose j : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hjd := mem_Iic.mp hj
      calc
        (N.choose j : ℝ) = C ^ j * ((C⁻¹) ^ j * (N.choose j : ℝ)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ positive.ne', one_pow, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hjd) (by positivity)
    _ ≤ ∑ j ∈ Iic N, C ^ d * (C⁻¹ ^ j * (N.choose j : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hd)
      intro j _ _
      positivity
    _ = _ := by
      rw [← mul_sum, add_comm 1, add_pow, Nat.range_succ_eq_Iic]
      simp

private theorem one_plus_inv_pow_le_four (C : ℕ) (pos : 0 < C) :
    (1 + (C : ℝ)⁻¹) ^ C ≤ 4 := by
  have hC : 0 < (C : ℝ) := by exact_mod_cast pos
  calc
    (1 + (C : ℝ)⁻¹) ^ C ≤ (Real.exp ((C : ℝ)⁻¹)) ^ C :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ((C : ℝ)⁻¹)) _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hC.ne']
    _ ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)

theorem choose_sum_training_bound (z k d : ℕ) (hd : d ≤ 2 * 2 ^ z * k) :
    (∑ j ∈ Iic d, (2 * 2 ^ z * k).choose j) ≤ 2 ^ (z * d + 4 * k) := by
  let C : ℕ := 2 ^ z
  have pos : 0 < C := by dsimp [C]; positivity
  have oneC : (1 : ℝ) ≤ C := by exact_mod_cast pos
  have weight := choose_sum_le_weighted (2 * C * k) d (C : ℝ) oneC hd
  have tail : (1 + (C : ℝ)⁻¹) ^ (2 * C * k) ≤ (2 : ℝ) ^ (4 * k) := by
    rw [show 2 * C * k = C * (2 * k) by ac_rfl, pow_mul]
    calc
      _ ≤ (4 : ℝ) ^ (2 * k) := pow_le_pow_left₀ (by positivity) (one_plus_inv_pow_le_four C pos) _
      _ = _ := by rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]; congr 1; omega
  have value := weight.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have coef : (C : ℝ) ^ d = (2 : ℝ) ^ (z * d) := by simp [C, pow_mul]
  rw [coef, ← pow_add] at value
  exact_mod_cast value

private theorem quadratic_le_power_two (z : ℕ) (hz : 6 ≤ z) : (z + 1) ^ 2 ≤ 2 ^ z := by
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases small : z < 6
    · have eq : z = 5 := by omega
      subst z
      decide
    · have hz' : 6 ≤ z := by omega
      rw [pow_succ]
      have hm : 2 ≤ z := by omega
      have poly : (z + 1 + 1) ^ 2 ≤ (z + 1) ^ 2 * 2 := by
        nlinarith
      exact poly.trans (Nat.mul_le_mul_right _ (ih hz'))

theorem choose_training_multiplier (deletionFactor decay : ℕ) {ε : ℝ} (εpositive : 0 < ε) :
    ∃ z : ℕ, 6 ≤ z ∧ deletionFactor ≤ 2 ^ z ∧
      ((((deletionFactor + 1) * z + 8 + decay + 1) : ℕ) : ℝ) + 16 ≤
        ε / 2 * (2 : ℝ) ^ z := by
  let slope := (deletionFactor : ℝ) + 1
  let fixed := (decay : ℝ) + 25
  obtain ⟨m, hm⟩ := exists_nat_gt ((slope + fixed) / (ε / 2))
  let z := max 6 (max deletionFactor m)
  have hz : 6 ≤ z := le_max_left ..
  have zg : deletionFactor ≤ z := (le_max_left ..).trans (le_max_right ..)
  have zm : m ≤ z := (le_max_right ..).trans (le_max_right ..)
  have expQuad := quadratic_le_power_two z hz
  refine ⟨z, hz, zg.trans (le_trans ?_ expQuad), ?_⟩
  · nlinarith
  have coeff : slope + fixed ≤ ε / 2 * ((z : ℝ) + 1) := by
    have order : ((slope + fixed) / (ε / 2)) < (z : ℝ) + 1 :=
      hm.trans_le ((show (m : ℝ) ≤ z by exact_mod_cast zm).trans (by linarith))
    have multiplied := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp order
    nlinarith
  have quad : ((z : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ z := by exact_mod_cast expQuad
  calc
    _ = slope * (z : ℝ) + fixed := by push_cast; dsimp [slope, fixed]; ring
    _ ≤ (slope + fixed) * ((z : ℝ) + 1) := by
      have hz0 : 0 ≤ (z : ℝ) := by positivity
      have hfixed : 0 ≤ fixed := by dsimp [fixed]; positivity
      have hslope : 0 ≤ slope := by dsimp [slope]; positivity
      nlinarith [mul_nonneg hfixed hz0]
    _ ≤ (ε / 2 * ((z : ℝ) + 1)) * ((z : ℝ) + 1) := mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = ε / 2 * ((z : ℝ) + 1) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left quad (by positivity)

/-- Fix the desired mass and decay rate, then one absolute sample-size
multiplier works at every population. The conclusion is uniform over all
measurable features, groupings, and eligible sets fixed before the draw. -/
theorem exists_uniform_linear_training_sample (deletionFactor decay : ℕ) {ε : ℝ}
    (εpositive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ (Ω : Type u) (G : Type w) [MeasurableSpace Ω] [MeasurableSpace G]
      [MeasurableSingletonClass G] [Countable G], ∀ k : ℕ, 0 < k → ∀ (μ : Measure Ω)
      [IsProbabilityMeasure μ]
      (f : Fin k → Ω → ℝ), (∀ i, Measurable (f i)) → ∀ (group : Ω → G), Measurable group →
      ∀ eligible : Set Ω, MeasurableSet eligible →
      sampleLaw μ (trainingFailure (A := Fin (C * k)) μ f group eligible
        (deletionFactor * k) (ENNReal.ofReal ε)) ≤ (2⁻¹ : ℝ≥0∞) ^ (decay * k) := by
  obtain ⟨z, _, deletion, enough⟩ := choose_training_multiplier deletionFactor decay εpositive
  let C : ℕ := 2 ^ z
  let weight : ℕ := (deletionFactor + 1) * z + 8
  let rate : ℕ := weight + decay + 1
  have Cpos : 0 < C := by dsimp [C]; positivity
  have enough' : (rate : ℝ) + 16 ≤ ε / 2 * (C : ℝ) := by simpa [C, rate, weight] using enough
  refine ⟨C, Cpos, ?_⟩
  intro Ω G _ _ _ _ k hk μ _ f fMeasurable group groupMeasurable eligible eligibleMeasurable
  let M := C * k
  let big := 2 * C * k
  have productSize : Fintype.card (Fin M × Bool) = big := by
    simp [M, big, Fintype.card_prod]; ac_rfl
  have order₁ : k ≤ big := by
    calc
      k = 1 * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k (by omega)
  have order₂ : deletionFactor * k ≤ big :=
    Nat.mul_le_mul_right k (deletion.trans (by omega))
  have growth : (∑ j ∈ Iic k, big.choose j) * (∑ j ∈ Iic (deletionFactor * k), big.choose j)
      ≤ 2 ^ (weight * k) := by
    refine (Nat.mul_le_mul (choose_sum_training_bound z k k order₁)
      (choose_sum_training_bound z k (deletionFactor * k) order₂)).trans_eq ?_
    rw [← pow_add]
    congr 1
    dsimp [weight]
    ring
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have rate0 : 0 ≤ (rate : ℝ) := by positivity
  have scaled := mul_le_mul_of_nonneg_right enough' (show 0 ≤ (k : ℝ) by positivity)
  have cutoff : ((rate * k : ℕ) : ℝ) ≤ (Fintype.card (Fin M) : ℝ) * ε / 2 := by
    simp only [Fintype.card_fin, Nat.cast_mul, M]
    nlinarith only [scaled, hkr]
  have lower : 32 ≤ (Fintype.card (Fin M) : ℝ) * ε := by
    simp only [Fintype.card_fin, Nat.cast_mul, M]
    nlinarith only [scaled, hkr, mul_nonneg rate0 (show 0 ≤ (k : ℝ) by positivity)]
  have sampled := sampleLaw_trainingFailure_le μ fMeasurable groupMeasurable eligibleMeasurable
    (deletionFactor * k) (rate * k) εpositive.le cutoff lower
  rw [Fintype.card_fin, productSize] at sampled
  refine sampled.trans ?_
  have grows : (((∑ j ∈ Iic k, big.choose j) *
    (∑ j ∈ Iic (deletionFactor * k), big.choose j) : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (weight * k) := by
    exact_mod_cast growth
  calc
    _ ≤ 2 * (2 : ℝ≥0∞) ^ (weight * k) * (2⁻¹ : ℝ≥0∞) ^ (rate * k) :=
      mul_le_mul_left (mul_le_mul_right grows _) _
    _ = 2 * (2⁻¹ : ℝ≥0∞) ^ ((decay + 1) * k) := by
      rw [show rate * k = weight * k + (decay + 1) * k by dsimp [rate]; ring,
        pow_add, mul_assoc (2 : ℝ≥0∞), ← mul_assoc ((2 : ℝ≥0∞) ^ (weight * k)), ← ENNReal.inv_pow,
        ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
    _ ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ (decay * k + 1) := by
      apply mul_le_mul_right
      apply pow_le_pow_of_le_one zero_le (by simp)
      rw [Nat.add_mul, one_mul]
      omega
    _ = (2⁻¹ : ℝ≥0∞) ^ (decay * k) := by
      rw [pow_succ', ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]

theorem exists_linear_training_sample {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSingletonClass G] [Countable G] (deletionFactor decay : ℕ) {ε : ℝ}
    (εpositive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Fin k → Ω → ℝ), (∀ i, Measurable (f i)) → ∀ (group : Ω → G), Measurable group →
      ∀ eligible : Set Ω, MeasurableSet eligible →
      sampleLaw μ (trainingFailure (A := Fin (C * k)) μ f group eligible
        (deletionFactor * k) (ENNReal.ofReal ε)) ≤ (2⁻¹ : ℝ≥0∞) ^ (decay * k) := by
  obtain ⟨C, positive, uniform⟩ := exists_uniform_linear_training_sample deletionFactor decay εpositive
  exact ⟨C, positive, uniform Ω G⟩

end Cake.Cubic
