import Cake.Cubic.ScanQueries
import Mathlib.Algebra.Order.Floor.Semiring

/-! The disagreement grid uses only strictly interior value-coordinate
marks. The terminal prefix is the whole cached cell, including a suffix
which could have zero value in the cutting row. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

def scanMarks (mass step : ℝ) : ℕ := ⌈mass / step⌉₊ - 1

def scanTargets (mass step : ℝ) (j : Fin (scanMarks mass step)) : ℝ :=
  (j.val + 1 : ℝ) * step

theorem scanTargets_interior {mass step : ℝ} (stepPositive : 0 < step)
    (j : Fin (scanMarks mass step)) : 0 < scanTargets mass step j ∧ scanTargets mass step j < mass := by
  have count := j.isLt
  unfold scanMarks at count
  have below : j.val + 1 < ⌈mass / step⌉₊ := by omega
  have ratio : (j.val + 1 : ℝ) < mass / step := by
    exact_mod_cast (Nat.lt_ceil.mp below : ((j.val + 1 : ℕ) : ℝ) < mass / step)
  exact ⟨mul_pos (by positivity) stepPositive, (lt_div_iff₀ stepPositive).mp ratio⟩

theorem scanMarks_le_ratio {mass step : ℝ} (massNonnegative : 0 ≤ mass) (stepPositive : 0 < step) :
    (scanMarks mass step : ℝ) ≤ mass / step := by
  by_cases small : ⌈mass / step⌉₊ = 0
  · simpa [scanMarks, small] using div_nonneg massNonnegative stepPositive.le
  · have positive : 1 ≤ ⌈mass / step⌉₊ := Nat.one_le_iff_ne_zero.mpr small
    have almost := Nat.ceil_lt_add_one (div_nonneg massNonnegative stepPositive.le)
    rw [scanMarks, Nat.cast_sub positive, Nat.cast_one]
    linarith

theorem scan_interiors_checked {n : ℕ} (v : Fin n → Valuation) (owner observer : Fin n)
    (C : List (Cell n)) (sound : Sound v C) (step : ℝ) (stepPositive : 0 < step) :
    let value := total owner C
    Dialogue.Checked v (fun out => ∀ j,
      ScanReadingCorrect v owner observer C (scanTargets value step j) (out j))
      (scanMarks value step * 2) (scanGrid owner observer C (scanTargets value step)) := by
  apply scanGrid_checked v owner observer C sound
  intro j
  exact ⟨(scanTargets_interior stepPositive j).1.le, (scanTargets_interior stepPositive j).2.le⟩

/-- If the scaled cutting owner's cell value is `O(k⁻²)` and the signed
chunk increment is at least a constant times `k⁻⁵`, querying the two rows
and repricing at most `2k` endpoints has a cubic bound. -/
theorem forcing_scan_query_cost {k retained : ℕ} {mass step upper lower : ℝ} (hk : 0 < k)
    (massNonnegative : 0 ≤ mass) (stepPositive : 0 < step) (lowerPositive : 0 < lower)
    (cell : mass ≤ upper / (k : ℝ) ^ 2) (chunk : lower / (k : ℝ) ^ 5 ≤ step)
    (few : retained ≤ 2 * k) :
    ((2 * scanMarks mass step + retained * k : ℕ) : ℝ) ≤ (2 * (upper / lower) + 2) * (k : ℝ) ^ 3 := by
  have kr : 0 < (k : ℝ) := by exact_mod_cast hk
  have kr1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ratio : mass / step ≤ (upper / lower) * (k : ℝ) ^ 3 := by
    calc
      mass / step ≤ mass / (lower / (k : ℝ) ^ 5) :=
        div_le_div_of_nonneg_left massNonnegative (by positivity) chunk
      _ ≤ (upper / (k : ℝ) ^ 2) / (lower / (k : ℝ) ^ 5) :=
        div_le_div_of_nonneg_right cell (by positivity)
      _ = _ := by field_simp
  have repricing : (retained : ℝ) * k ≤ 2 * (k : ℝ) ^ 3 := by
    have le : (retained : ℝ) ≤ 2 * k := by exact_mod_cast few
    calc
      (retained : ℝ) * k ≤ (2 * (k : ℝ)) * k := mul_le_mul_of_nonneg_right le kr.le
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.mpr kr1)]
  have marks := (scanMarks_le_ratio massNonnegative stepPositive).trans ratio
  push_cast
  nlinarith only [marks, repricing]

end
end Cake.Cubic
