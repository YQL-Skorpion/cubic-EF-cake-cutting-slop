import Cake.Cubic.CertificateDrainScale

/-! The residue bound at a split is polynomial in the population times
the actual margin. These estimates apply at arbitrarily small positive
margins and do not pay for the number of digits in the margin. -/

namespace Cake.Cubic

theorem forcing_residue_bound {k m discrepancy scale η β C bank : ℝ}
    (hk : 0 < k) (βPositive : 0 < β) (CPositive : 0 < C) (ηNonnegative : 0 ≤ η)
    (histogram : β / k ≤ discrepancy) (scaleLower : 1 / (2 * k) ≤ scale)
    (cells : m ≤ C * k ^ 2) (difference : scale * discrepancy ≤ 2 * m * η) (bankBound : bank ≤ 1) :
    let d := η / (8 * k ^ 2)
    0 < d ∧ bank ≤ (32 * C / β) * k ^ 6 * d := by
  have δpositive : 0 < discrepancy := (div_pos βPositive hk).trans_le histogram
  have scalePositive : 0 < scale := (div_pos zero_lt_one (by positivity)).trans_le scaleLower
  have left : β / (2 * k ^ 2) ≤ scale * discrepancy := by
    calc
      β / (2 * k ^ 2) = (1 / (2 * k)) * (β / k) := by field_simp
      _ ≤ scale * discrepancy := mul_le_mul scaleLower histogram (by positivity) scalePositive.le
  have right : 2 * m * η ≤ 2 * C * k ^ 2 * η := by
    exact mul_le_mul_of_nonneg_right (by linarith [show 2 * m ≤ 2 * (C * k ^ 2) by linarith])
      ηNonnegative
  have total := left.trans (difference.trans right)
  have key : β ≤ 4 * C * k ^ 4 * η := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 2 * k ^ 2 by positivity)).mp total
    calc
      β ≤ (2 * C * k ^ 2 * η) * (2 * k ^ 2) := h
      _ = 4 * C * k ^ 4 * η := by ring
  have ηPositive : 0 < η := by
    by_contra! bad
    have eq : η = 0 := le_antisymm bad ηNonnegative
    simp [eq] at key
    linarith
  dsimp only
  refine ⟨by positivity, bankBound.trans ?_⟩
  calc
    (1 : ℝ) ≤ (4 * C * k ^ 4 * η) / β := (le_div_iff₀ βPositive).2 (by simpa using key)
    _ = (32 * C / β) * k ^ 6 * (η / (8 * k ^ 2)) := by field_simp; ring

theorem compact_large_residue_bound {k L B d τ c γ bank : ℝ}
    (hk : 0 < k) (dPositive : 0 < d) (cPositive : 0 < c)
    (LR : L ≤ B * k ^ 3) (τeq : τ = c / k ^ 2) (γeq : γ = 4 * L * d / τ)
    (large : 1 / (8 * k) ≤ γ) (bankBound : bank ≤ 1) :
    bank ≤ (32 * B / c) * k ^ 6 * d := by
  have τpos : 0 < τ := by rw [τeq]; positivity
  have h1 : 1 ≤ (8 * k) * γ := by
    have h := (div_le_iff₀ (show 0 < 8 * k by positivity)).mp large
    simpa only [mul_comm] using h
  calc
    bank ≤ 1 := bankBound
    _ ≤ (8 * k) * γ := h1
    _ ≤ (8 * k) * (4 * (B * k ^ 3) * d / τ) := by
      rw [γeq]
      gcongr
    _ = _ := by rw [τeq]; field_simp; ring

theorem compact_repaired_residue_bound {k L B d τ c γ bank : ℝ}
    (hk : 1 ≤ k) (dPositive : 0 < d) (cPositive : 0 < c) (LR : L ≤ B * k ^ 3)
    (τeq : τ = c / k ^ 2) (τsmall : τ ≤ 1) (γeq : γ = 4 * L * d / τ)
    (LNonnegative : 0 ≤ L) (bankBound : bank ≤ γ + L * d) :
    bank ≤ (5 * B / c) * k ^ 6 * d := by
  have kPos : 0 < k := by linarith
  have τpos : 0 < τ := by rw [τeq]; positivity
  have inverse : L * d ≤ L * d / τ := (le_div_iff₀ τpos).2
    (mul_le_of_le_one_right (mul_nonneg LNonnegative dPositive.le) τsmall)
  have BNonnegative : 0 ≤ B := nonneg_of_mul_nonneg_left (LNonnegative.trans LR) (by positivity)
  calc
    bank ≤ γ + L * d := bankBound
    _ ≤ 5 * L * d / τ := by rw [γeq, show 5 * L * d / τ = 4 * L * d / τ + L * d / τ by ring]; linarith
    _ ≤ 5 * (B * k ^ 3) * d / τ := by gcongr
    _ = (5 * B / c) * k ^ 5 * d := by rw [τeq]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk (show (5 : ℕ) ≤ 6 by decide)) (by positivity)) dPositive.le

end Cake.Cubic
