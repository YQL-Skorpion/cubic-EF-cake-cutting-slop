import CakeCutting.Prerequisites
import CakeCutting.LowerBoundDet
import CakeCutting.ShortfallDigit

namespace CakeCutting.LowerBoundChain

open CakeCutting.LowerBoundDet

/-- (Paper: "Proof of Theorem detlb:main", final chain) Let `w = B^{-p}`, `B ≥ 2`, and `c` odd with
`2c < B`. Suppose the coefficient rule holds: for every prediction `y ∈ Pred`, no integer `m` with
`|y - m w| < w/2` (i.e. `y` rounded to `p` places) has last digit `m mod B ∈ {c, 2c}`.
Suppose further the shortfall reading (`X` is within `w/8` of `S = s w` with `s mod B ∈ {c, 2c}`)
and the grid reading (some prediction `y ∈ Pred` is within `w/8` of `X`). Then `|y - S| < w/4`,
so `S` is the rounding of `y` and has a forbidden last digit: contradiction. -/
theorem two_readings_contradiction
    (B p c : ℕ) (hB : 2 ≤ B) (w : ℝ) (hw : w = (B : ℝ) ^ (-(p : ℤ)))
    (hc_odd : Odd c) (hc1 : 1 ≤ c) (hcB : 2 * c < B)
    (Pred : Finset ℝ)
    (hrule : ∀ y ∈ Pred, ∀ m : ℤ, |y - m * w| < w / 2 →
      m % (B : ℤ) ≠ (c : ℤ) ∧ m % (B : ℤ) ≠ 2 * (c : ℤ))
    (X : ℝ) (s : ℤ)
    (hs : s % (B : ℤ) = (c : ℤ) ∨ s % (B : ℤ) = 2 * (c : ℤ))
    (hshort : |X - s * w| < w / 8)
    (hgrid : ∃ y ∈ Pred, |y - X| < w / 8) : False := by
  have hBpos : (0 : ℝ) < B := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hwpos : 0 < w := by rw [hw]; exact zpow_pos hBpos _
  obtain ⟨y, hy, hyX⟩ := hgrid
  have h4 : |y - s * w| < w / 4 := by
    have : |y - s * w| ≤ |y - X| + |X - s * w| := by
      calc |y - s * w| = |(y - X) + (X - s * w)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  exact digit_contradiction hwpos B s c hs h4 (hrule y hy)

/-- (Paper: eq. detlb:lower-base, grid side) If `B > 100 n (Q+1) D / η` with `0 < η ≤ 1`,
`n, Q ≥ 1`, `D ≥ 1`, then `2 n Q D / (η B) < 1/8`. -/
theorem grid_small (n Q : ℕ) (D η B : ℝ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hD : 1 ≤ D)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hB : 100 * n * (Q + 1) * D / η < B) :
    2 * n * Q * D / (η * B) < 1 / 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpos : 0 < 100 * (n : ℝ) * (Q + 1) * D / η := by positivity
  have hBpos : 0 < B := lt_trans hpos hB
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hη0] at hB
  have h1 : 2 * (n : ℝ) * Q * D ≤ 2 * n * (Q + 1) * D := by
    have : 0 ≤ (n : ℝ) * D := by positivity
    nlinarith
  have h2 : 0 < (n : ℝ) * (Q + 1) * D := by positivity
  nlinarith

/-- (Paper: grid side, with `z = 2 D w / (η B)`) Under the hypotheses of `grid_small`
and `w > 0`: `n Q z < w / 8`. -/
theorem grid_small_z (n Q : ℕ) (D η B w : ℝ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hD : 1 ≤ D)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hw : 0 < w) (hB : 100 * n * (Q + 1) * D / η < B) :
    n * Q * (2 * D * w / (η * B)) < w / 8 := by
  have h := grid_small n Q D η B hn hQ hD hη0 hη1 hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpos : 0 < 100 * (n : ℝ) * (Q + 1) * D / η := by positivity
  have hBpos : 0 < B := lt_trans hpos hB
  have e : (n : ℝ) * Q * (2 * D * w / (η * B)) = (2 * n * Q * D / (η * B)) * w := by
    field_simp
  rw [e]
  nlinarith

/-- (Paper: shortfall side) If `B - 1 > 16 n D`, `D ≥ 0`, `w > 0`, then the geometric-tail error
`t ≤ D w / (B - 1)` gives `2 n t < w / 8`. -/
theorem tail_small (n : ℕ) (D B w t : ℝ) (hD : 0 ≤ D) (hw : 0 < w)
    (hB : 16 * n * D < B - 1) (ht : t ≤ D * w / (B - 1)) :
    2 * n * t < w / 8 := by
  have := geom_tail_small (B := B) n hD hw hB
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  nlinarith

/-- (Paper: grid-digit lemma, arithmetic) If `|L - ℓ| ≤ Q z`, `y = n ℓ - 1`, `X = n L - 1` and
`n Q z < w/8`, then `|y - X| < w/8`. -/
theorem grid_close (n : ℕ) (Q z w L ℓ y X : ℝ) (hy : y = n * ℓ - 1) (hX : X = n * L - 1)
    (hz : |L - ℓ| ≤ Q * z) (hsmall : n * Q * z < w / 8) : |y - X| < w / 8 := by
  have : |y - X| = n * |L - ℓ| := by
    rw [hy, hX, show (n : ℝ) * ℓ - 1 - (n * L - 1) = -(n * (L - ℓ)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
  rw [this]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * |L - ℓ| ≤ n * (Q * z) := mul_le_mul_of_nonneg_left hz hn
    _ = n * Q * z := by ring
    _ < w / 8 := hsmall

/-- (Paper: "Proof of Theorem detlb:main", full arithmetic chain from the paper's parameters)
With `w = B^{-p}`, `B > 100 n (Q+1) D / η` and `B - 1 > 16 n D` (so `B ≥ 2`), the coefficient rule,
the shortfall data (`|X - S| ≤ 2 n t`, `t ≤ D w / (B-1)`, `S = s w`, `s mod B ∈ {c, 2c}`) and the
grid data (`|L - ℓ| ≤ Q z`, `z = 2 D w / (η B)`, `y = n ℓ - 1 ∈ Pred`, `X = n L - 1`) are
contradictory. -/
theorem full_chain
    (B p c n Q : ℕ) (D η : ℝ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hD : 1 ≤ D)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hBbig : 100 * n * (Q + 1) * D / η < B) (hBtail : 16 * n * D < B - 1)
    (w : ℝ) (hw : w = (B : ℝ) ^ (-(p : ℤ)))
    (hc_odd : Odd c) (hc1 : 1 ≤ c) (hcB : 2 * c < B)
    (Pred : Finset ℝ)
    (hrule : ∀ y ∈ Pred, ∀ m : ℤ, |y - m * w| < w / 2 →
      m % (B : ℤ) ≠ (c : ℤ) ∧ m % (B : ℤ) ≠ 2 * (c : ℤ))
    (X : ℝ) (s : ℤ) (t : ℝ) (ht : t ≤ D * w / ((B : ℝ) - 1))
    (hs : s % (B : ℤ) = (c : ℤ) ∨ s % (B : ℤ) = 2 * (c : ℤ))
    (hshort : |X - s * w| ≤ 2 * n * t)
    (y L ℓ : ℝ) (hy : y ∈ Pred) (hyℓ : y = n * ℓ - 1) (hXL : X = n * L - 1)
    (hLℓ : |L - ℓ| ≤ Q * (2 * D * w / (η * B))) : False := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpos : 0 < 100 * (n : ℝ) * (Q + 1) * D / η := by positivity
  have hBpos : (0 : ℝ) < B := lt_trans hpos hBbig
  have hB2 : 2 ≤ B := by
    have : 16 * (n : ℝ) * D ≥ 16 := by nlinarith
    have : (2 : ℝ) ≤ B := by linarith
    exact_mod_cast this
  have hwpos : 0 < w := by rw [hw]; exact zpow_pos hBpos _
  have hshort' : |X - s * w| < w / 8 :=
    lt_of_le_of_lt hshort (tail_small n D B w t (by linarith) hwpos hBtail ht)
  have hgrid : |y - X| < w / 8 :=
    grid_close n _ _ w L ℓ y X hyℓ hXL hLℓ (grid_small_z n Q D η B w hn hQ hD hη0 hη1 hwpos hBbig)
  exact two_readings_contradiction B p c hB2 w hw hc_odd hc1 hcB Pred hrule X s hs hshort'
    ⟨y, hy, hgrid⟩

end CakeCutting.LowerBoundChain

-- SUMMARY:
-- two_readings_contradiction: coefficient rule + shortfall reading (|X - s w| < w/8, s mod B in {c,2c}) + grid reading (|y - X| < w/8) is False.
-- grid_small: B > 100 n (Q+1) D/η implies 2 n Q D/(η B) < 1/8.
-- grid_small_z: same hypotheses give n Q z < w/8 for z = 2 D w/(η B).
-- tail_small: B-1 > 16 n D and t ≤ D w/(B-1) give 2 n t < w/8.
-- grid_close: |L-ℓ| ≤ Q z, y = nℓ-1, X = nL-1, n Q z < w/8 give |y-X| < w/8.
-- full_chain: all of the above combined, from the paper's parameters, ends in False.
