import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Scalar inequalities for the price potential in Lemma 5. -/

namespace Cake.Cubic.Market

noncomputable section

/-- The additional charge beyond the ordinary price. -/
def premium (a p : ℝ) : ℝ :=
  if p ≤ a then p else a + a * Real.log (p / a)

/-- A cell's contribution to the price potential. -/
def tariff (a p : ℝ) : ℝ := p + premium a p

/-- Spending measured in the first-order conditions. -/
def charge (a p : ℝ) : ℝ := p + min p a

theorem tariff_zero (p : ℝ) : tariff 0 p = p + min p 0 := by
  by_cases hp : p ≤ 0
  · simp [tariff, premium, hp]
  · simp [tariff, premium, hp, min_eq_right (le_of_not_ge hp)]

theorem log_ratio_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.log (q / p) ≤ q - p := by
  calc
    p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    _ = q - p := by field_simp

theorem premium_nonneg {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) : 0 ≤ premium a p := by
  unfold premium
  split
  · exact hp
  · rename_i h
    have hlog : 0 ≤ Real.log (p / a) := Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
    positivity

theorem premium_le_price {a p : ℝ} (ha : 0 < a) : premium a p ≤ p := by
  unfold premium
  split
  · rfl
  · rename_i h
    have hp : 0 < p := ha.trans (lt_of_not_ge h)
    linarith [log_ratio_bound ha hp]

theorem price_le_tariff {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    p ≤ tariff a p := by
  unfold tariff
  linarith [premium_nonneg ha hp]

theorem tariff_le_twice_price {a p : ℝ} (ha : 0 < a) : tariff a p ≤ 2 * p := by
  unfold tariff
  linarith [premium_le_price (p := p) ha]

theorem tariff_eq_twice_price {a p : ℝ} (h : p ≤ a) : tariff a p = 2 * p := by
  simp [tariff, premium, h]
  ring

theorem tariff_compare_parameters {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) :
    tariff b p - tariff a p ≤ p := by
  linarith [price_le_tariff ha hp, tariff_le_twice_price (p := p) hb]

theorem premium_mono {a : ℝ} (ha : 0 < a) : Monotone (premium a) := by
  intro p q hpq
  by_cases hq : q ≤ a
  · simpa [premium, hq, hpq.trans hq] using hpq
  · by_cases hp : p ≤ a
    · have hlog : 0 ≤ Real.log (q / a) :=
        Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
      simpa only [premium, if_pos hp, if_neg hq] using
        hp.trans (le_add_of_nonneg_right (mul_nonneg ha.le hlog))
    · have hpos : 0 < p := ha.trans (lt_of_not_ge hp)
      have hlog : Real.log (p / a) ≤ Real.log (q / a) :=
        Real.log_le_log (div_pos hpos ha) (div_le_div_of_nonneg_right hpq ha.le)
      simpa only [premium, if_neg hp, if_neg hq] using
        add_le_add_right (mul_le_mul_of_nonneg_left hlog ha.le) a

theorem tariff_mono {a : ℝ} (ha : 0 < a) : Monotone (tariff a) := by
  intro p q hpq
  exact add_le_add hpq (premium_mono ha hpq)

theorem tariff_mono_of_nonneg {a : ℝ} (ha : 0 ≤ a) : Monotone (tariff a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    intro p q hpq
    rw [tariff_zero, tariff_zero]
    exact add_le_add hpq (min_le_min_right 0 hpq)
  · exact tariff_mono h

theorem price_le_tariff_of_nonneg {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) :
    p ≤ tariff a p := by
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [tariff_zero, min_eq_right hp, add_zero]
  · exact price_le_tariff h hp

/-- Supporting-line inequality in the logarithmic multiplier coordinate. -/
theorem premium_support {a p q : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) :
    min p a * Real.log (q / p) ≤ premium a q - premium a p := by
  have log_decompose :
      Real.log (q / p) = Real.log (q / a) - Real.log (p / a) := by
    rw [Real.log_div hq.ne' hp.ne', Real.log_div hq.ne' ha.ne',
      Real.log_div hp.ne' ha.ne']
    ring
  by_cases hpa : p ≤ a
  · by_cases hqa : q ≤ a
    · simpa [premium, hpa, hqa] using log_ratio_bound hp hq
    · have hlog : 0 ≤ Real.log (q / a) :=
        Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
      have h₁ := log_ratio_bound hp ha
      have h₂ := mul_le_mul_of_nonneg_right hpa hlog
      have hreverse : Real.log (a / p) = -Real.log (p / a) := by
        rw [Real.log_div ha.ne' hp.ne', Real.log_div hp.ne' ha.ne']
        ring
      rw [hreverse, mul_neg] at h₁
      rw [log_decompose]
      simp only [min_eq_left hpa, premium, if_pos hpa, if_neg hqa]
      linarith only [h₁, h₂, mul_sub p (Real.log (q / a)) (Real.log (p / a))]
  · rw [log_decompose, min_eq_right (le_of_not_ge hpa)]
    by_cases hqa : q ≤ a
    · simp only [premium, if_pos hqa, if_neg hpa]
      linarith only [log_ratio_bound ha hq, mul_sub a (Real.log (q / a)) (Real.log (p / a))]
    · simp only [premium, if_neg hpa, if_neg hqa]
      ring_nf
      exact le_rfl

theorem tariff_support {a p r : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hr : 0 < r) :
    p * (r - 1 - Real.log r) + charge a p * Real.log r ≤
      tariff a (r * p) - tariff a p := by
  rcases hp.eq_or_lt with h | hp
  · subst p
    simp [tariff, premium, charge, ha.le]
  · have h := premium_support ha hp (mul_pos hr hp)
    have hratio : r * p / p = r := mul_div_cancel_right₀ r hp.ne'
    rw [hratio] at h
    unfold tariff charge
    linarith only [h, mul_sub p (r - 1) (Real.log r), mul_sub p r 1,
      add_mul p (min p a) (Real.log r), mul_comm p r]

/-- The strict improvement when both child prices exceed the threshold. -/
theorem quarter_parameter_le_split_gain {a x y : ℝ}
    (ha : 0 < a) (hx : a < x) (hy : a < y) :
    a / 4 ≤ tariff a x + tariff a y - tariff a (x + y) := by
  have hx₀ : 0 < x := ha.trans hx
  have hy₀ : 0 < y := ha.trans hy
  have hxy₀ : 0 < x + y := add_pos hx₀ hy₀
  have hxy : a < x + y := by linarith
  have hprod : a * (x + y) ≤ 2 * (x * y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) hy₀.le,
      mul_nonneg (sub_nonneg.mpr hy.le) hx₀.le]
  have hhalf : 1 / 2 ≤ (x * y) / (a * (x + y)) := by
    apply (le_div_iff₀ (mul_pos ha hxy₀)).2
    linarith
  have hlog : -Real.log 2 ≤ Real.log ((x * y) / (a * (x + y))) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by simpa [one_div] using hhalf)
  have hcombine :
      Real.log ((x * y) / (a * (x + y))) =
        Real.log (x / a) + Real.log (y / a) - Real.log ((x + y) / a) := by
    rw [Real.log_div (mul_ne_zero hx₀.ne' hy₀.ne') (mul_ne_zero ha.ne' hxy₀.ne'),
      Real.log_mul hx₀.ne' hy₀.ne', Real.log_mul ha.ne' hxy₀.ne',
      Real.log_div hx₀.ne' ha.ne', Real.log_div hy₀.ne' ha.ne', Real.log_div hxy₀.ne' ha.ne']
    ring
  rw [hcombine] at hlog
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hnonneg : 0 ≤ Real.log (x / a) + Real.log (y / a) -
      Real.log ((x + y) / a) + 3 / 4 := by linarith
  simp only [tariff, premium, if_neg (not_le_of_gt hx), if_neg (not_le_of_gt hy),
    if_neg (not_le_of_gt hxy)]
  nlinarith only [mul_nonneg ha.le hnonneg]

theorem tariff_subadditive {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tariff a (x + y) ≤ tariff a x + tariff a y := by
  have largeSmall : ∀ {p q : ℝ}, a < p → 0 ≤ q → q ≤ a →
      tariff a (p + q) ≤ tariff a p + tariff a q := by
    intro p q hp hq hqa
    have hp₀ := ha.trans hp
    have hpq₀ : 0 < p + q := by linarith
    have hpq : a < p + q := by linarith
    have hlog : 0 ≤ Real.log ((p + q) / p) :=
      Real.log_nonneg ((le_div_iff₀ hp₀).2 (by linarith))
    have hbound : a * Real.log ((p + q) / p) ≤ q := by
      have h₁ := mul_le_mul_of_nonneg_right hp.le hlog
      linarith only [h₁, log_ratio_bound hp₀ hpq₀]
    rw [Real.log_div hpq₀.ne' hp₀.ne'] at hbound
    simp only [tariff, premium, if_neg (not_le_of_gt hp), if_neg (not_le_of_gt hpq), if_pos hqa]
    rw [Real.log_div hpq₀.ne' ha.ne', Real.log_div hp₀.ne' ha.ne']
    linarith only [hbound, mul_sub a (Real.log (p + q)) (Real.log p),
      mul_sub a (Real.log (p + q)) (Real.log a), mul_sub a (Real.log p) (Real.log a)]
  by_cases hxa : x ≤ a
  · by_cases hya : y ≤ a
    · rw [tariff_eq_twice_price hxa, tariff_eq_twice_price hya]
      linarith [tariff_le_twice_price (p := x + y) ha]
    · rw [add_comm x y, add_comm (tariff a x) (tariff a y)]
      exact largeSmall (lt_of_not_ge hya) hx hxa
  · by_cases hya : y ≤ a
    · exact largeSmall (lt_of_not_ge hxa) hy hya
    · have h := quarter_parameter_le_split_gain ha (lt_of_not_ge hxa) (lt_of_not_ge hya)
      linarith

theorem logarithmic_gap_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ r - 1 - Real.log r := by
  linarith [Real.log_le_sub_one_of_pos hr]

theorem eighth_le_logarithmic_gap {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 1 / 2) :
    1 / 8 ≤ r - 1 - Real.log r := by
  have hlog₁ := log_ratio_bound (p := 1 / 2) (by norm_num) hr
  have hlog₂ : Real.log (r / (1 / 2)) = Real.log r + Real.log 2 := by
    rw [Real.log_div hr.ne' (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div, Real.log_inv]
    ring
  rw [hlog₂] at hlog₁
  linarith only [hlog₁, hr₂, Real.log_two_gt_d9]

end
end Cake.Cubic.Market
