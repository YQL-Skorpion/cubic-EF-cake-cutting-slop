import Mathlib.Algebra.BigOperators.Intervals
import CakeCutting.Prerequisites

namespace CakeCutting.LowerBoundDet

open Finset

/-! ### 1. Averaging: the least-queried agents -/

/-- Averaging core: among any `r ≤ card E` elements of `E`, some `r`-subset `S` has
`card E * Σ_S q ≤ r * Σ_E q` (the `r` smallest have at most average weight). -/
theorem least_queried_aux {α : Type*} [DecidableEq α] (q : α → ℕ) (r : ℕ) :
    ∀ (n : ℕ) (E : Finset α), E.card = n → r ≤ n →
      ∃ S ⊆ E, S.card = r ∧ n * ∑ a ∈ S, q a ≤ r * ∑ a ∈ E, q a := by
  intro n
  induction n with
  | zero =>
    intro E hE hr
    refine ⟨∅, empty_subset _, by simp; omega, by simp⟩
  | succ n ih =>
    intro E hE hr
    rcases Nat.eq_or_lt_of_le hr with h | h
    · refine ⟨E, subset_refl _, by omega, ?_⟩
      rw [h]
    · have hne : E.Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨a, haE, hmax⟩ := exists_max_image E q hne
      have hcard : (E.erase a).card = n := by rw [card_erase_of_mem haE]; omega
      obtain ⟨S, hSsub, hScard, hSle⟩ := ih (E.erase a) hcard (by omega)
      refine ⟨S, hSsub.trans (erase_subset _ _), hScard, ?_⟩
      have hsum : ∑ x ∈ E, q x = ∑ x ∈ E.erase a, q x + q a :=
        (sum_erase_add _ _ haE).symm
      have hS : ∑ x ∈ S, q x ≤ r * q a := by
        calc ∑ x ∈ S, q x ≤ ∑ x ∈ S, q a :=
              sum_le_sum fun x hx => hmax x (erase_subset _ _ (hSsub hx))
          _ = r * q a := by simp [hScard]
      rw [hsum]
      nlinarith

/-- (Paper: "least-queried agents", averaging step) If `r ≤ c ≤ card E`, then some `r`-subset
`S ⊆ E` satisfies `c * Σ_S q ≤ r * Σ_E q`. -/
theorem least_queried {α : Type*} [DecidableEq α] (E : Finset α) (q : α → ℕ) (c r : ℕ)
    (hc : c ≤ E.card) (hr : r ≤ c) :
    ∃ S ⊆ E, S.card = r ∧ c * ∑ a ∈ S, q a ≤ r * ∑ a ∈ E, q a := by
  obtain ⟨S, hS, hcard, hle⟩ := least_queried_aux q r E.card E rfl (hr.trans hc)
  refine ⟨S, hS, hcard, ?_⟩
  calc c * ∑ a ∈ S, q a ≤ E.card * ∑ a ∈ S, q a := Nat.mul_le_mul_right _ hc
    _ ≤ _ := hle

/-- (Paper: "five least-queried agents") If `card E ≥ 5k` (with `k ≥ 1`) and the total number
of queries to agents of `E` is at most `k^2`, then there are 5 agents in `E` queried at most `k`
times in total. -/
theorem five_least_queried {α : Type*} [DecidableEq α] (E : Finset α) (q : α → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hE : 5 * k ≤ E.card) (hq : ∑ a ∈ E, q a ≤ k ^ 2) :
    ∃ S ⊆ E, S.card = 5 ∧ ∑ a ∈ S, q a ≤ k := by
  obtain ⟨S, hS, hcard, hle⟩ := least_queried E q (5 * k) 5 hE (by omega)
  refine ⟨S, hS, hcard, ?_⟩
  have h1 : 5 * k * ∑ a ∈ S, q a ≤ 5 * k ^ 2 := hle.trans (Nat.mul_le_mul_left 5 hq)
  have h2 : k * ∑ a ∈ S, q a ≤ k * k := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-! ### 2. Digit choice -/

/-- (Paper: choice of the last digit `c`) Let `D = 2M+1`. If `P` is a finite set of integers
(the last digits of the predictions) with at most `M` elements, then there is an odd
`c ∈ [1, D]` such that neither `c` nor `2c` lies in `P`. (The `M+1` sets `{c, 2c}`, `c` odd,
are pairwise disjoint and each element of `P` kills at most one.) -/
theorem digit_choice (M : ℕ) (P : Finset ℤ) (hP : P.card ≤ M) :
    ∃ c : ℕ, Odd c ∧ 1 ≤ c ∧ c ≤ 2 * M + 1 ∧ (c : ℤ) ∉ P ∧ 2 * (c : ℤ) ∉ P := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i ∈ range (M + 1), ((2 * (i : ℤ) + 1) ∈ P ∨ 2 * (2 * (i : ℤ) + 1) ∈ P) := by
    intro i hi
    have hi' := mem_range.mp hi
    have := hcon (2 * i + 1) ⟨i, rfl⟩ (by omega) (by omega)
    by_cases h : ((2 * i + 1 : ℕ) : ℤ) ∈ P
    · left; exact_mod_cast h
    · right
      have := this h
      exact_mod_cast this
  let g : ℕ → ℤ := fun i => if (2 * (i : ℤ) + 1) ∈ P then 2 * (i : ℤ) + 1 else 2 * (2 * (i : ℤ) + 1)
  have hmaps : ∀ i ∈ range (M + 1), g i ∈ P := by
    intro i hi
    simp only [g]
    split_ifs with h
    · exact h
    · exact (key i hi).resolve_left h
  have hinj : Set.InjOn g (range (M + 1) : Finset ℕ) := by
    intro i _ j _ hij
    simp only [g] at hij
    split_ifs at hij <;> omega
  have := card_le_card_of_injOn g hmaps hinj
  simp at this
  omega

/-! ### 3. Rounding to a multiple of `w` -/

/-- (Paper: unique rounding) If `|y - m w| < w/2` and `|y - m' w| < w/2` with `w > 0`, then
`m' = m`; i.e. `m * w` is the unique multiple of `w` within `w/2` of `y`. -/
theorem round_unique {w y : ℝ} (hw : 0 < w) (m : ℤ) (hm : |y - m * w| < w / 2) :
    ∀ m' : ℤ, |y - m' * w| < w / 2 → m' = m := by
  intro m' hm'
  rw [abs_lt] at hm hm'
  have h1 : ((m' - m : ℤ) : ℝ) * w < 1 * w := by push_cast; linarith
  have h2 : (-1 : ℝ) * w < ((m' - m : ℤ) : ℝ) * w := by push_cast; linarith
  have h1' := lt_of_mul_lt_mul_right h1 hw.le
  have h2' := lt_of_mul_lt_mul_right h2 hw.le
  have h1'' : (m' - m : ℤ) < 1 := by exact_mod_cast h1'
  have h2'' : (-1 : ℤ) < m' - m := by exact_mod_cast h2'
  omega

/-! ### 4. Geometric tail -/

/-- (Paper: geometric tail) For `B > 1` and `D ≥ 0`,
`Σ_{j=p+1}^{p+N} D B^{-j} ≤ D B^{-p} / (B-1)` for all `N`. -/
theorem geom_tail {B D : ℝ} (hB : 1 < B) (hD : 0 ≤ D) (p N : ℕ) :
    ∑ j ∈ Icc (p + 1) (p + N), D * B ^ (-(j : ℤ)) ≤ D * B ^ (-(p : ℤ)) / (B - 1) := by
  have hB0 : 0 < B := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hexact : ∀ N : ℕ, ∑ j ∈ Icc (p + 1) (p + N), D * B ^ (-(j : ℤ)) =
      D * B ^ (-(p : ℤ)) / (B - 1) * (1 - (B ^ N)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, sum_Icc_succ_top (by omega), ih]
      simp only [zpow_neg, zpow_natCast, pow_succ]
      have : B ^ p ≠ 0 := pow_ne_zero _ hB0.ne'
      have : B ^ n ≠ 0 := pow_ne_zero _ hB0.ne'
      rw [pow_add]
      field_simp
      ring
  rw [hexact N]
  have h1 : 0 ≤ D * B ^ (-(p : ℤ)) / (B - 1) := by
    have : 0 < B ^ (-(p : ℤ)) := zpow_pos hB0 _
    have : 0 < B - 1 := by linarith
    positivity
  have h2 : 0 ≤ (B ^ N)⁻¹ := by positivity
  nlinarith

/-- (Paper: geometric tail, consequence) If `B - 1 > 16 n D`, `D ≥ 0`, `w > 0` and
`t = D w / (B-1)`, then `2 n t < w / 8`. -/
theorem geom_tail_small {B D w : ℝ} (n : ℕ) (hD : 0 ≤ D) (hw : 0 < w)
    (hB : 16 * n * D < B - 1) :
    2 * n * (D * w / (B - 1)) < w / 8 := by
  have hpos : 0 < B - 1 := lt_of_le_of_lt (by positivity) hB
  have : 2 * (n : ℝ) * (D * w / (B - 1)) = (2 * n * D) * w / (B - 1) := by ring
  rw [this, div_lt_iff₀ hpos]
  nlinarith

/-! ### 5. Balance recurrence -/

theorem sum_pow_four (m : ℕ) : ∑ j ∈ Icc 1 m, (4 : ℝ) ^ j = (4 ^ (m + 1) - 4) / 3 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    ring

/-- (Paper: balance recurrence) If `A 0 = 0` and `A (m+1) ≤ 4 (A m + η)` with `η ≥ 0`, then
`A m ≤ η Σ_{j=1}^m 4^j ≤ 4^{m+1} η / 3`. -/
theorem balance_recurrence (A : ℕ → ℝ) (η : ℝ) (hη : 0 ≤ η) (h0 : A 0 = 0)
    (hstep : ∀ m, A (m + 1) ≤ 4 * (A m + η)) (m : ℕ) :
    A m ≤ η * ∑ j ∈ Icc 1 m, (4 : ℝ) ^ j ∧ η * ∑ j ∈ Icc 1 m, (4 : ℝ) ^ j ≤ 4 ^ (m + 1) * η / 3 := by
  rw [sum_pow_four]
  constructor
  · induction m with
    | zero => simp [h0]
    | succ n ih =>
      have := hstep n
      calc A (n + 1) ≤ 4 * (A n + η) := this
        _ ≤ 4 * (η * ((4 ^ (n + 1) - 4) / 3) + η) := by linarith
        _ = η * ((4 ^ (n + 1 + 1) - 4) / 3) := by ring
  · have : (0 : ℝ) ≤ 4 ^ (m + 1) := by positivity
    nlinarith

/-- Strict form of `balance_recurrence` when `η > 0`: `A m < 4^{m+1} η / 3`. -/
theorem balance_recurrence_lt (A : ℕ → ℝ) (η : ℝ) (hη : 0 < η) (h0 : A 0 = 0)
    (hstep : ∀ m, A (m + 1) ≤ 4 * (A m + η)) (m : ℕ) :
    A m < 4 ^ (m + 1) * η / 3 := by
  obtain ⟨h1, h2⟩ := balance_recurrence A η hη.le h0 hstep m
  rw [sum_pow_four] at h1
  have : (0 : ℝ) < η := hη
  nlinarith

/-! ### 6. Digit contradiction -/

/-- (Paper: final digit step, rounding part) If `y` is within `w/4` of `s * w` then every
integer `m` with `|y - m w| < w/2` equals `s`; i.e. the nearest multiple of `w` to `y` is `s w`. -/
theorem nearest_multiple_eq {w y : ℝ} (hw : 0 < w) (s : ℤ) (hy : |y - s * w| < w / 4)
    (m : ℤ) (hm : |y - m * w| < w / 2) : m = s :=
  round_unique hw s (lt_trans hy (by linarith)) m hm

/-- (Paper: final digit contradiction) Let `w > 0`, `S = s w` with `s % B ∈ {c, 2c}`, and `y`
within `w/4` of `S`. Then some integer `m` with `|y - m w| < w/2` has `m % B ∈ {c, 2c}`
(namely `m = s`, the unique such integer); so a hypothesis saying that no such `m` has
`m % B ∈ {c, 2c}` is contradictory. -/
theorem digit_contradiction {w y : ℝ} (hw : 0 < w) (B : ℕ) (s c : ℤ)
    (hs : s % (B : ℤ) = c ∨ s % (B : ℤ) = 2 * c) (hy : |y - s * w| < w / 4)
    (hno : ∀ m : ℤ, |y - m * w| < w / 2 → m % (B : ℤ) ≠ c ∧ m % (B : ℤ) ≠ 2 * c) : False := by
  have hm : |y - s * w| < w / 2 := lt_trans hy (by linarith)
  obtain ⟨h1, h2⟩ := hno s hm
  rcases hs with h | h
  · exact h1 h
  · exact h2 h

/-! ### 7. Cell split bounds -/

/-- (Paper: "Realizing the transcript", cell split) A cell of length `d > 0` has balance `β`
with `|β| ≤ A d`, `A < 1/4`. For `0 < η < 1/5` and an interval of length `ℓ` with
`(1-η) s ≤ ℓ ≤ (1+η) s`, `0 < s ≤ (1+A) d / 2`: `ℓ < 3d/4`, the remainder `d - ℓ > d/4`, and if
the remainder's balance `β'` satisfies `|β'| ≤ A d + η d` then `|β'| / (d - ℓ) ≤ 4 (A + η)`. -/
theorem cell_split_bounds {d β A η s ℓ β' : ℝ} (hd : 0 < d) (hβ : |β| ≤ A * d) (hA : A < 1 / 4)
    (hη0 : 0 < η) (hη : η < 1 / 5) (hs0 : 0 < s) (hs : s ≤ (1 + A) * d / 2)
    (hℓ1 : (1 - η) * s ≤ ℓ) (hℓ2 : ℓ ≤ (1 + η) * s) (hβ' : |β'| ≤ A * d + η * d) :
    ℓ < 3 * d / 4 ∧ d / 4 < d - ℓ ∧ |β'| / (d - ℓ) ≤ 4 * (A + η) := by
  have hA0 : 0 ≤ A := by
    have := abs_nonneg β
    by_contra h
    push Not at h
    nlinarith
  have h1 : ℓ < 3 * d / 4 := by
    have e1 : (1 + η) * s ≤ (1 + η) * ((1 + A) * d / 2) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : (1 + η) * ((1 + A) * d / 2) < 3 * d / 4 := by
      have : (1 + η) * (1 + A) < 3 / 2 := by nlinarith
      nlinarith
    linarith
  have h2 : d / 4 < d - ℓ := by linarith
  refine ⟨h1, h2, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have : 4 * (A + η) * (d - ℓ) ≥ 4 * (A + η) * (d / 4) :=
    mul_le_mul_of_nonneg_left h2.le (by linarith)
  nlinarith

end CakeCutting.LowerBoundDet

-- SUMMARY:
-- least_queried_aux: averaging by induction; some r-subset S of E (card n ≥ r) has n*Σ_S q ≤ r*Σ_E q.
-- least_queried: if r ≤ c ≤ card E, some r-subset S has c*Σ_S q ≤ r*Σ_E q.
-- five_least_queried: card E ≥ 5k, Σ_E q ≤ k^2, k ≥ 1 gives a 5-subset with Σ_S q ≤ k.
-- digit_choice: D=2M+1, a set P of integers with card ≤ M misses some odd c ≤ D together with 2c.
-- round_unique: for w>0 the multiple m*w within w/2 of y is unique.
-- geom_tail: Σ_{j=p+1}^{p+N} D B^{-j} ≤ D B^{-p}/(B-1) for B>1, D≥0.
-- geom_tail_small: B-1 > 16 n D implies 2 n (D w/(B-1)) < w/8 for w>0.
-- sum_pow_four: Σ_{j=1}^m 4^j = (4^{m+1}-4)/3.
-- balance_recurrence: A 0 = 0, A(m+1) ≤ 4(A m + η), η ≥ 0 gives A m ≤ η Σ 4^j ≤ 4^{m+1} η/3.
-- balance_recurrence_lt: strict version A m < 4^{m+1} η/3 for η > 0.
-- nearest_multiple_eq: |y - s w| < w/4 implies s is the only integer m with |y - m w| < w/2.
-- digit_contradiction: s mod B ∈ {c,2c}, |y - s w| < w/4, and no nearby m has m mod B ∈ {c,2c} is False.
-- cell_split_bounds: ℓ < 3d/4, d - ℓ > d/4, and |β'|/(d-ℓ) ≤ 4(A+η).
