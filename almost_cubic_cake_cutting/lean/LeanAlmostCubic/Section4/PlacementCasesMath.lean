import Mathlib

/-!
# Section 4.5: choosing and testing the placement

This file formalizes the algebra of Section 4.5 of `near_cubic.tex` (lines 712–803,
PDF pp. 12–13): the identical, comparable and fine stock cases, and the bounds for the
stage.

All parameters are powers of `N⁻¹`, where `N = 1000 k`. To keep the large literal
exponents away from the elaborator and the kernel, every proof first rewrites them into
`xp k n = N⁻¹ ^ n`, an irreducible definition, and then works with the exponent rules
`xp_add`, `xp_anti`, `mul_xp_le` and `kpow_mul_xp_le`.

Facts established in other sections enter as hypotheses:
* the alignment of Section 4.3, i.e., a positive `v_i(E_{ij}) - g_{ij}` yields a witness of
  discrepancy at least `(v_i(E_{ij}) - g_{ij}) / (8N)`, so `D_i` is at least this;
* the credit bound of Section 1, i.e., the least supporting credits are at most `k` times the
  shortfall bound, and they support the maximum-weight matching;
* the nominal marking, i.e., a marked edge has `v_r(E_{ij}) ≥ H`;
* the parent moves of Section 4.4, which change each comparison by at most `10 e b_m`.
-/

namespace LeanAlmostCubic.Section4.Cases

open Finset

/-! ## Parameters -/

/-- The number of slots, `N = 1000 k`. -/
def N_slots (k : ℕ) : ℕ := 1000 * k

/-- The entry shortfall `τ_k = (1000 k)⁻¹²`. -/
noncomputable def tau (k : ℕ) : ℝ := ((1000 * (k : ℝ)))⁻¹ ^ 12

/-- The stock scale `q = N⁻³⁰⁰⁰`. -/
noncomputable def q_stock (k : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ 3000

/-- The near-pair threshold `η₀ = q N⁻¹⁶⁰`. -/
noncomputable def eta0_stock (k : ℕ) : ℝ := q_stock k * ((N_slots k : ℝ))⁻¹ ^ 160

/-- The fine-case mark bonus `a = q / N⁵⁰`. -/
noncomputable def a_fine (k : ℕ) : ℝ := q_stock k / ((N_slots k : ℝ)) ^ 50

/-- The fine-case financing threshold `t = a / N⁶`. -/
noncomputable def t_fine (k : ℕ) : ℝ := a_fine k / ((N_slots k : ℝ)) ^ 6

/-- The powers `N⁻ⁿ`, kept irreducible so that large exponents are never unfolded. -/
noncomputable irreducible_def xp (k n : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ n

/-! ## Exponent rules for `xp` -/

section Toolkit

variable {k : ℕ}

theorem N_cast (k : ℕ) : (N_slots k : ℝ) = 1000 * (k : ℝ) := by
  unfold N_slots; push_cast; ring

theorem k_eq_N (k : ℕ) : (k : ℝ) = (N_slots k : ℝ) / 1000 := by
  rw [N_cast]; ring

theorem N_pos (hk : 1 ≤ k) : 0 < (N_slots k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [N_cast]; linarith

theorem N_ge (hk : 2 ≤ k) : 2000 ≤ (N_slots k : ℝ) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [N_cast]; linarith

theorem k_pos (hk : 1 ≤ k) : 0 < (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem k_le_N (k : ℕ) : (k : ℝ) ≤ (N_slots k : ℝ) := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [N_cast]; linarith

theorem xp_zero (k : ℕ) : xp k 0 = 1 := by
  rw [xp_def, pow_zero]

theorem xp_one (k : ℕ) : xp k 1 = (N_slots k : ℝ)⁻¹ := by
  rw [xp_def, pow_one]

theorem xp_add (k m n : ℕ) : xp k (m + n) = xp k m * xp k n := by
  rw [xp_def, xp_def, xp_def, pow_add]

theorem xp_pos (hk : 1 ≤ k) (n : ℕ) : 0 < xp k n := by
  rw [xp_def]; exact pow_pos (inv_pos.mpr (N_pos hk)) n

theorem xp_le_one (hk : 1 ≤ k) (n : ℕ) : xp k n ≤ 1 := by
  rw [xp_def]
  have h1 : (1 : ℝ) ≤ (N_slots k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [N_cast]; linarith
  exact pow_le_one₀ (inv_nonneg.mpr (N_pos hk).le) (inv_le_one_of_one_le₀ h1)

theorem xp_anti (hk : 1 ≤ k) {m n : ℕ} (h : m ≤ n) : xp k n ≤ xp k m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [xp_add]
  have := xp_le_one hk d
  have := xp_pos hk m
  nlinarith

theorem xp_one_le (hk : 2 ≤ k) : xp k 1 ≤ 1 / 2000 := by
  rw [xp_one, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (N_ge hk)

/-- `N · N⁻⁽ⁿ⁺¹⁾ = N⁻ⁿ`. -/
theorem N_mul_xp_succ (hk : 1 ≤ k) (n : ℕ) : (N_slots k : ℝ) * xp k (n + 1) = xp k n := by
  rw [xp_add, xp_one, mul_left_comm, mul_inv_cancel₀ (N_pos hk).ne', mul_one]

/-- `N⁻⁽ⁿ⁺ᵐ⁾ · Nᵐ = N⁻ⁿ`. -/
theorem xp_mul_Npow (hk : 1 ≤ k) (n m : ℕ) : xp k (n + m) * (N_slots k : ℝ) ^ m = xp k n := by
  rw [xp_add, mul_assoc, xp_def k m, ← mul_pow, inv_mul_cancel₀ (N_pos hk).ne', one_pow,
    mul_one]

/-- `N⁻ⁿ / Nᵐ = N⁻⁽ⁿ⁺ᵐ⁾`. -/
theorem xp_div_Npow (k n m : ℕ) : xp k n / (N_slots k : ℝ) ^ m = xp k (n + m) := by
  rw [div_eq_mul_inv, ← inv_pow, ← xp_def, ← xp_add]

/-- `Nᵐ · N⁻⁽ⁿ⁺ᵐ⁾ = N⁻ⁿ`. -/
theorem Npow_mul_xp (hk : 1 ≤ k) (n m : ℕ) : (N_slots k : ℝ) ^ m * xp k (n + m) = xp k n := by
  rw [mul_comm, xp_mul_Npow hk]

/-- A constant at most `2000` is absorbed by one power of `N⁻¹`. -/
theorem mul_xp_le (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2000) {m n : ℕ} (h : m < n) :
    c * xp k n ≤ xp k m := by
  have h1 : xp k n ≤ xp k m * xp k 1 := by rw [← xp_add]; exact xp_anti (by omega) h
  have h2 := xp_one_le hk
  have h3 := xp_pos (by omega : 1 ≤ k) m
  have h4 := xp_pos (by omega : 1 ≤ k) 1
  have h5 : c * xp k 1 ≤ 1 := by nlinarith
  calc c * xp k n ≤ c * (xp k m * xp k 1) := mul_le_mul_of_nonneg_left h1 hc0
    _ = xp k m * (c * xp k 1) := by ring
    _ ≤ xp k m * 1 := mul_le_mul_of_nonneg_left h5 h3.le
    _ = xp k m := mul_one _

/-- A strict version of `xp_anti`. -/
theorem xp_lt (hk : 2 ≤ k) {m n : ℕ} (h : m < n) : xp k n < xp k m := by
  have := mul_xp_le hk (c := 2) (by norm_num) (by norm_num) h
  have := xp_pos (by omega : 1 ≤ k) n
  linarith

/-- `kʲ · N⁻⁽ⁿ⁺ʲ⁾ = N⁻ⁿ / 1000ʲ`. -/
theorem kpow_mul_xp (hk : 1 ≤ k) (j n : ℕ) :
    (k : ℝ) ^ j * xp k (n + j) = xp k n / 1000 ^ j := by
  rw [k_eq_N, div_pow, div_mul_eq_mul_div, Npow_mul_xp hk]

/-- A factor `kʲ` is absorbed by `j` powers of `N⁻¹`. -/
theorem kpow_mul_xp_le (hk : 1 ≤ k) (j n : ℕ) : (k : ℝ) ^ j * xp k (n + j) ≤ xp k n := by
  rw [kpow_mul_xp hk]
  exact div_le_self (xp_pos hk n).le (one_le_pow₀ (by norm_num))

theorem tau_eq (k : ℕ) : tau k = xp k 12 := by
  unfold tau; rw [xp_def, N_cast]

theorem q_stock_eq (k : ℕ) : q_stock k = xp k 3000 := by
  unfold q_stock; rw [xp_def]

theorem eta0_stock_eq (k : ℕ) : eta0_stock k = xp k 3160 := by
  unfold eta0_stock; rw [q_stock_eq, ← xp_def, ← xp_add]

theorem a_fine_eq (k : ℕ) : a_fine k = xp k 3050 := by
  unfold a_fine; rw [q_stock_eq, xp_div_Npow]

theorem t_fine_eq (k : ℕ) : t_fine k = xp k 3056 := by
  unfold t_fine; rw [a_fine_eq, xp_div_Npow]

/- Literal powers such as `N⁻¹ ^ 3000` must never be unfolded by the elaborator. -/
attribute [irreducible] tau q_stock eta0_stock a_fine t_fine

end Toolkit

/-! ## The financing conditions of Section 4.4 -/

/-- The parameter inequalities of Section 4.4:
`0 < t ≤ N⁻¹²⁰⁰`, `e ≤ t N⁻¹⁶` and `0 ≤ σ ≤ N⁻⁵¹⁰`. -/
def FinanceParams (k : ℕ) (t e σ : ℝ) : Prop :=
  0 < t ∧ t ≤ ((N_slots k : ℝ))⁻¹ ^ 1200 ∧ e ≤ t * ((N_slots k : ℝ))⁻¹ ^ 16 ∧
    0 ≤ σ ∧ σ ≤ ((N_slots k : ℝ))⁻¹ ^ 510

/-- The hypotheses under which Section 4.4 finances a single exchange: some row has
`D_i > t b_i`, and the tested matching has shortfall at most `16 N D_i + σ b_i` in every
row. -/
def FinanceReady {ι : Type*} (k : ℕ) (t σ : ℝ) (b D sf : ι → ℝ) : Prop :=
  (∃ i, t * b i < D i) ∧ ∀ i, sf i ≤ 16 * (N_slots k : ℝ) * D i + σ * b i

/-- Aligning a worst edge `ij` of a row with shortfall `sf = -g_{ij} > 0`. Since
`v_i(E_{ij}) ≥ 0`, the left side `v_i(E_{ij}) - g_{ij}` of the alignment inequality is at
least `sf`, so the recorded witness has discrepancy `D ≥ sf / (8N)`. -/
theorem align_worst_edge {N sf g vE D : ℝ} (hN : 0 < N) (hsf : sf = -g) (hpos : 0 < sf)
    (hvE : 0 ≤ vE) (hwit : 0 < vE - g → (vE - g) / (8 * N) ≤ D) :
    sf ≤ vE - g ∧ sf / (8 * N) ≤ D ∧ sf ≤ 8 * N * D := by
  have h1 : sf ≤ vE - g := by linarith
  have h2 : sf / (8 * N) ≤ D :=
    le_trans (div_le_div_of_nonneg_right h1 (by positivity)) (hwit (by linarith))
  refine ⟨h1, h2, ?_⟩
  rwa [div_le_iff₀ (by positivity), mul_comm] at h2

/-! ## Identical stock (lines 721–726) -/

section Identical

variable {k : ℕ}

/-- The identical-case threshold `t = N⁻¹⁵⁰⁰`. -/
noncomputable def t_identical (k : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ 1500

theorem t_identical_eq (k : ℕ) : t_identical k = xp k 1500 := by
  unfold t_identical; rw [xp_def]

attribute [irreducible] t_identical

/-- With `t = N⁻¹⁵⁰⁰`, `e = 0` and `σ = 0`, the inequalities of Section 4.4 hold. -/
theorem identical_params (hk : 2 ≤ k) : FinanceParams k (t_identical k) 0 0 := by
  unfold FinanceParams
  simp only [← xp_def, t_identical_eq]
  have h1 := xp_pos (by omega : 1 ≤ k) 1500
  have h2 := xp_pos (by omega : 1 ≤ k) 16
  refine ⟨h1, xp_anti (by omega) (by norm_num), by positivity, le_rfl, (xp_pos (by omega) _).le⟩

/-- A failing row in the identical case: the bank is empty (`b_i = 0`) and the shortfall
`sf = -g_{ij*}` is positive. Aligning the worst edge gives a witness with
`D_i ≥ sf / (8N) > 0 = t b_i`, and `sf ≤ 8 N D_i ≤ 16 N D_i + σ b_i` with `σ = 0`. -/
theorem identical_row (hk : 2 ≤ k) {sf g vE D b : ℝ} (hb : b = 0) (hsf : sf = -g)
    (hpos : 0 < sf) (hvE : 0 ≤ vE)
    (hwit : 0 < vE - g → (vE - g) / (8 * (N_slots k : ℝ)) ≤ D) :
    0 < sf ∧ sf ≤ vE - g ∧ sf / (8 * (N_slots k : ℝ)) ≤ D ∧ 0 < D ∧ t_identical k * b < D ∧
      sf ≤ 8 * (N_slots k : ℝ) * D ∧ sf ≤ 16 * (N_slots k : ℝ) * D + 0 * b := by
  have hN := N_pos (by omega : 1 ≤ k)
  obtain ⟨h1, h2, h3⟩ := align_worst_edge hN hsf hpos hvE hwit
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h2
  refine ⟨hpos, h1, h2, hD, by rw [hb, mul_zero]; exact hD, h3, ?_⟩
  nlinarith

/-- The identical case. If some row has a positive shortfall, aligning a worst edge in
each failing row lets us finance with `t = N⁻¹⁵⁰⁰`, `b_i = 0`, `e = 0` and `σ = 0`. -/
theorem identical_stock_finance (hk : 2 ≤ k) {ι : Type*} (b sf g vE D : ι → ℝ)
    (hb : ∀ i, b i = 0) (hD : ∀ i, 0 ≤ D i)
    (hrow : ∀ i, 0 < sf i → sf i = -g i ∧ 0 ≤ vE i ∧
      (0 < vE i - g i → (vE i - g i) / (8 * (N_slots k : ℝ)) ≤ D i))
    (hfail : ∃ i, 0 < sf i) :
    FinanceParams k (t_identical k) 0 0 ∧ FinanceReady k (t_identical k) 0 b D sf := by
  have hN := N_pos (by omega : 1 ≤ k)
  refine ⟨identical_params hk, ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hfail
    obtain ⟨h1, h2, h3⟩ := hrow i hi
    obtain ⟨-, -, -, -, h5, -, -⟩ := identical_row hk (hb i) h1 hi h2 h3
    exact ⟨i, h5⟩
  · by_cases hi : 0 < sf i
    · obtain ⟨h1, h2, h3⟩ := hrow i hi
      obtain ⟨-, -, -, -, -, -, h7⟩ := identical_row hk (hb i) h1 hi h2 h3
      exact h7
    · have := hD i
      nlinarith

end Identical

/-! ## Comparable stock (lines 727–738) -/

section Comparable

variable {k : ℕ}

/-- The comparable-case threshold `t = N²⁵ q`. -/
noncomputable def t_comparable (k : ℕ) : ℝ := (N_slots k : ℝ) ^ 25 * q_stock k

/-- The comparable-case shortfall allowance `σ = N⁻⁵²⁰`. -/
noncomputable def sigma_comparable (k : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ 520

theorem t_comparable_eq (hk : 1 ≤ k) : t_comparable k = xp k 2975 := by
  unfold t_comparable; rw [q_stock_eq]; exact Npow_mul_xp hk 2975 25

theorem sigma_comparable_eq (k : ℕ) : sigma_comparable k = xp k 520 := by
  unfold sigma_comparable; rw [xp_def]

attribute [irreducible] t_comparable sigma_comparable

/-- With `e = 2q`, `t = N²⁵ q = N⁻²⁹⁷⁵` and `σ = N⁻⁵²⁰`, the inequalities of Section 4.4
hold. In particular `e = 2q ≤ N⁹ q = t N⁻¹⁶`. -/
theorem comparable_params (hk : 2 ≤ k) :
    FinanceParams k (t_comparable k) (2 * q_stock k) (sigma_comparable k) := by
  unfold FinanceParams
  simp only [← xp_def, t_comparable_eq (by omega : 1 ≤ k), sigma_comparable_eq, q_stock_eq]
  refine ⟨xp_pos (by omega) _, xp_anti (by omega) (by norm_num), ?_, (xp_pos (by omega) _).le,
    xp_anti (by omega) (by norm_num)⟩
  rw [← xp_add]
  exact mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)

/-- A row whose shortfall exceeds `N⁻⁵²⁰ b_i`. Aligning a worst edge gives
`D_i ≥ sf / (8N) > (N⁻⁵²¹ / 8) b_i ≥ t b_i`, since `t = N⁻²⁹⁷⁵`. -/
theorem comparable_row (hk : 2 ≤ k) {sf g vE D b : ℝ} (hb : 0 ≤ b)
    (hfail : sigma_comparable k * b < sf) (hsf : sf = -g) (hvE : 0 ≤ vE)
    (hwit : 0 < vE - g → (vE - g) / (8 * (N_slots k : ℝ)) ≤ D) :
    sf / (8 * (N_slots k : ℝ)) ≤ D ∧ ((N_slots k : ℝ))⁻¹ ^ 521 / 8 * b < D ∧
      t_comparable k * b ≤ ((N_slots k : ℝ))⁻¹ ^ 521 / 8 * b ∧ t_comparable k * b < D ∧
      sf ≤ 8 * (N_slots k : ℝ) * D := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  rw [sigma_comparable_eq] at hfail
  rw [← xp_def, t_comparable_eq hk1]
  have hσ : 0 ≤ xp k 520 * b := mul_nonneg (xp_pos hk1 _).le hb
  obtain ⟨-, h2, h3⟩ := align_worst_edge hN hsf (by linarith) hvE hwit
  have e1 : xp k 520 = (N_slots k : ℝ) * xp k 521 := (N_mul_xp_succ hk1 520).symm
  have h4 : xp k 521 / 8 * b < D := by
    calc xp k 521 / 8 * b = xp k 520 * b / (8 * (N_slots k : ℝ)) := by
          rw [e1]; field_simp
      _ < sf / (8 * (N_slots k : ℝ)) := div_lt_div_of_pos_right hfail (by positivity)
      _ ≤ D := h2
  have h5 : xp k 2975 * b ≤ xp k 521 / 8 * b := by
    refine mul_le_mul_of_nonneg_right ?_ hb
    have := mul_xp_le hk (c := 8) (by norm_num) (by norm_num) (by norm_num : 521 < 2975)
    linarith
  exact ⟨h2, h4, h5, lt_of_le_of_lt h5 h4, h3⟩

/-- The comparable case with a failing row. Aligning a worst edge in each row with shortfall
above `N⁻⁵²⁰ b_i` lets us finance with `t = N²⁵ q`, `e = 2q` and `σ = N⁻⁵²⁰`. Every row has
shortfall at most `max (8 N D_i) (σ b_i) ≤ 16 N D_i + σ b_i`. -/
theorem comparable_stock_finance (hk : 2 ≤ k) {ι : Type*} (b sf g vE D : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hD : ∀ i, 0 ≤ D i)
    (hrow : ∀ i, sigma_comparable k * b i < sf i → sf i = -g i ∧ 0 ≤ vE i ∧
      (0 < vE i - g i → (vE i - g i) / (8 * (N_slots k : ℝ)) ≤ D i))
    (hfail : ∃ i, sigma_comparable k * b i < sf i) :
    FinanceParams k (t_comparable k) (2 * q_stock k) (sigma_comparable k) ∧
      FinanceReady k (t_comparable k) (sigma_comparable k) b D sf ∧
      ∀ i, sf i ≤ max (8 * (N_slots k : ℝ) * D i) (sigma_comparable k * b i) := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  have hmax : ∀ i, sf i ≤ max (8 * (N_slots k : ℝ) * D i) (sigma_comparable k * b i) := by
    intro i
    by_cases hi : sigma_comparable k * b i < sf i
    · obtain ⟨h1, h2, h3⟩ := hrow i hi
      obtain ⟨-, -, -, -, h⟩ := comparable_row hk (hb i) hi h1 h2 h3
      exact le_max_of_le_left h
    · exact le_max_of_le_right (not_lt.mp hi)
  refine ⟨comparable_params hk, ⟨?_, fun i => le_trans (hmax i) (max_le ?_ ?_)⟩, hmax⟩
  · obtain ⟨i, hi⟩ := hfail
    obtain ⟨h1, h2, h3⟩ := hrow i hi
    obtain ⟨-, -, -, h, -⟩ := comparable_row hk (hb i) hi h1 h2 h3
    exact ⟨i, h⟩
  · have := hD i
    have : 0 ≤ sigma_comparable k * b i := by
      rw [sigma_comparable_eq]; exact mul_nonneg (xp_pos hk1 _).le (hb i)
    nlinarith
  · have := hD i
    nlinarith

/-- Each slot attains the cap `F` in some row, i.e., has cost `c_{is} = 0` there. Hence the
cost difference of any two slots has both weak signs. -/
theorem both_signs_of_caps {ι : Type*} (c c' : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hc'0 : ∀ i, 0 ≤ c' i) (hc : ∃ i, c i = 0) (hc' : ∃ i, c' i = 0) :
    (∃ i, c i - c' i ≤ 0) ∧ (∃ i, 0 ≤ c i - c' i) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨i', hi'⟩ := hc'
  exact ⟨⟨i, by linarith [hc'0 i]⟩, ⟨i', by linarith [hc0 i']⟩⟩

/-- Both weak signs survive positive row scaling. -/
theorem signs_of_scaling {ι : Type*} (z b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (hneg : ∃ i, z i ≤ 0) (hpos : ∃ i, 0 ≤ z i) :
    (∃ i, z i / b i ≤ 0) ∧ (∃ i, 0 ≤ z i / b i) := by
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨i', hi'⟩ := hpos
  refine ⟨⟨i, (div_le_iff₀ (hb i)).mpr (by rw [zero_mul]; exact hi)⟩,
    ⟨i', div_nonneg hi' (hb i').le⟩⟩

/-- A vector with both weak signs has range at least the absolute value of any entry. -/
theorem range_ge_abs {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ)
    (hneg : ∃ i, z i ≤ 0) (hpos : ∃ i, 0 ≤ z i) (i : ι) :
    |z i| ≤ univ.sup' univ_nonempty z - univ.inf' univ_nonempty z := by
  obtain ⟨a, ha⟩ := hneg
  obtain ⟨c, hc⟩ := hpos
  have h1 := Finset.le_sup' z (mem_univ i)
  have h2 := Finset.le_sup' z (mem_univ c)
  have h3 := Finset.inf'_le z (mem_univ i)
  have h4 := Finset.inf'_le z (mem_univ a)
  rw [abs_le]
  constructor <;> linarith

/-- A near foreground pair (lines 729–733). Its cost difference `z` has both weak signs and
`|z_i| ≥ η₀ b_i` in some row `i`. Dividing each row by `b_i > 0`, its range in `B` units is
at least `η₀`. -/
theorem comparable_pair_range {ι : Type*} [Fintype ι] [Nonempty ι] (z b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hneg : ∃ i, z i ≤ 0) (hpos : ∃ i, 0 ≤ z i) (i₀ : ι)
    (hi₀ : eta0_stock k * b i₀ ≤ |z i₀|) :
    eta0_stock k ≤ univ.sup' univ_nonempty (fun i => z i / b i) -
      univ.inf' univ_nonempty (fun i => z i / b i) := by
  obtain ⟨h1, h2⟩ := signs_of_scaling z b hb hneg hpos
  have h3 := range_ge_abs (fun i => z i / b i) h1 h2 i₀
  have h4 : eta0_stock k ≤ |z i₀ / b i₀| := by
    rw [abs_div, abs_of_pos (hb i₀), le_div_iff₀ (hb i₀)]; exact hi₀
  exact le_trans h4 h3

/-- Near stock: a slot whose mark lies at or before the cutoff has `|c_{is} - m_i| ≤ q b_i`,
so two near slots differ by at most `2 q b_i` in row `i`. -/
theorem near_slots_close {c c' m q b : ℝ} (h : |c - m| ≤ q * b) (h' : |c' - m| ≤ q * b) :
    |c - c'| ≤ 2 * q * b := by
  have := abs_sub_le c m c'
  rw [abs_sub_comm m c'] at this
  linarith

/-- Rearranging the two foreground layers while the payments stay fixed. A label holds a
fixed part `P` and two foreground slots, and each slot is replaced by one within `2 q b`
of it. So the label's value changes by at most `4 q b`. -/
theorem label_change {P s₁ s₂ s₁' s₂' q b : ℝ} (h₁ : |s₁' - s₁| ≤ 2 * q * b)
    (h₂ : |s₂' - s₂| ≤ 2 * q * b) : |(P + s₁' + s₂') - (P + s₁ + s₂)| ≤ 4 * q * b := by
  have e : (P + s₁' + s₂') - (P + s₁ + s₂) = (s₁' - s₁) + (s₂' - s₂) := by ring
  rw [e]
  have := abs_add_le (s₁' - s₁) (s₂' - s₂)
  linarith

/-- Hence any comparison between two labels changes by at most `8 q b`, i.e., by at most
`8q` in `B` units. -/
theorem comparison_change {V V' W W' q b : ℝ} (hb : 0 < b) (hV : |V' - V| ≤ 4 * q * b)
    (hW : |W' - W| ≤ 4 * q * b) :
    |(V' - W') - (V - W)| ≤ 8 * q * b ∧ |(V' - W') / b - (V - W) / b| ≤ 8 * q := by
  have e : (V' - W') - (V - W) = (V' - V) - (W' - W) := by ring
  have h1 : |(V' - W') - (V - W)| ≤ 8 * q * b := by
    rw [e]; have := abs_sub (V' - V) (W' - W); linarith
  refine ⟨h1, ?_⟩
  rw [← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  exact h1

/-- After rearranging the foreground, the entry-paid matching `M` has shortfall at most
`N⁻⁵²⁰ + 8q` in `B` units, since it had shortfall at most `N⁻⁵²⁰ b_i` before. -/
theorem comparable_rearranged_shortfall {ι κ : Type*} (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (T T' : ι → κ → ℝ) (M : ι → κ) (hchg : ∀ i j, |T' i j - T i j| ≤ 4 * q_stock k * b i)
    (hsf : ∀ i j, T i j - T i (M i) ≤ sigma_comparable k * b i) (i : ι) (j : κ) :
    (T' i j - T' i (M i)) / b i ≤ sigma_comparable k + 8 * q_stock k := by
  obtain ⟨h1, -⟩ := comparison_change (hb i) (hchg i j) (hchg i (M i))
  have h2 := hsf i j
  rw [div_le_iff₀ (hb i)]
  have := (abs_le.mp h1).2
  linarith

/-- Summing the credit bound `p_j ≤ k E` over the `k` labels gives total credits at most
`k² E`. -/
theorem credits_sum_le {κ : Type*} [Fintype κ] (hcard : Fintype.card κ = k) (p : κ → ℝ)
    {E : ℝ} (hp : ∀ j, p j ≤ k * E) : ∑ j, p j ≤ (k : ℝ) ^ 2 * E := by
  calc ∑ j, p j ≤ ∑ _j : κ, (k : ℝ) * E := Finset.sum_le_sum fun j _ => hp j
    _ = (k : ℝ) ^ 2 * E := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring

/-- The total supporting credits `k² (N⁻⁵²⁰ + 8q)` are below `1/4`. -/
theorem comparable_credits_lt (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 * (sigma_comparable k + 8 * q_stock k) < 1 / 4 := by
  have hk1 : 1 ≤ k := by omega
  rw [sigma_comparable_eq, q_stock_eq]
  have h1 : (k : ℝ) ^ 2 * xp k 520 ≤ xp k 518 := kpow_mul_xp_le hk1 2 518
  have h2 : (k : ℝ) ^ 2 * xp k 3000 ≤ xp k 2998 := kpow_mul_xp_le hk1 2 2998
  have h3 : xp k 518 ≤ xp k 1 := xp_anti hk1 (by norm_num)
  have h4 : 8 * xp k 2998 ≤ xp k 1 := mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  have h5 := xp_one_le hk
  nlinarith

/-- The slack payment `h = η₀ / (128 k³)` of the comparable case satisfies `0 < h ≤ 1`. -/
theorem comparable_h (hk : 2 ≤ k) :
    0 < eta0_stock k / (128 * (k : ℝ) ^ 3) ∧ eta0_stock k / (128 * (k : ℝ) ^ 3) ≤ 1 := by
  have hk1 : 1 ≤ k := by omega
  have hkpos := k_pos hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [eta0_stock_eq]
  have h1 := xp_pos hk1 3160
  have h2 := xp_le_one hk1 3160
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1'
  linarith

/-- The comparable case without a failing row (lines 731–738). After any rearrangement of
the foreground, a maximum-weight matching whose least credits are at most `k` times the
shortfall bound `N⁻⁵²⁰ + 8q` needs total credits below `1/4`. -/
theorem comparable_no_failing_row (hk : 2 ≤ k) {ι κ : Type*} [Fintype κ]
    (hcard : Fintype.card κ = k) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (T T' : ι → κ → ℝ) (M : ι → κ) (hchg : ∀ i j, |T' i j - T i j| ≤ 4 * q_stock k * b i)
    (hsf : ∀ i j, T i j - T i (M i) ≤ sigma_comparable k * b i) (p : κ → ℝ)
    (hp : ∀ j, p j ≤ k * (sigma_comparable k + 8 * q_stock k)) :
    (∀ i j, (T' i j - T' i (M i)) / b i ≤ sigma_comparable k + 8 * q_stock k) ∧
      ∑ j, p j ≤ (k : ℝ) ^ 2 * (sigma_comparable k + 8 * q_stock k) ∧ ∑ j, p j < 1 / 4 ∧
      0 < eta0_stock k / (128 * (k : ℝ) ^ 3) ∧ eta0_stock k / (128 * (k : ℝ) ^ 3) ≤ 1 := by
  have h1 := credits_sum_le hcard p hp
  exact ⟨comparable_rearranged_shortfall b hb T T' M hchg hsf, h1,
    lt_of_le_of_lt h1 (comparable_credits_lt hk), comparable_h hk⟩

end Comparable

/-! ## Fine stock (lines 739–788) -/

section Fine

variable {k : ℕ}

/-- With `t = a / N⁶ = N⁻³⁰⁵⁶`, `e = η₀ = N⁻³¹⁶⁰` and `σ = 2a`, the inequalities of
Section 4.4 hold. In particular `e = N⁻³¹⁶⁰ ≤ N⁻³⁰⁷² = t N⁻¹⁶`. -/
theorem fine_params (hk : 2 ≤ k) :
    FinanceParams k (t_fine k) (eta0_stock k) (2 * a_fine k) := by
  have hk1 : 1 ≤ k := by omega
  unfold FinanceParams
  simp only [← xp_def, t_fine_eq, eta0_stock_eq, a_fine_eq]
  have h1 := xp_pos hk1 3050
  refine ⟨xp_pos hk1 _, xp_anti hk1 (by norm_num), ?_, by positivity,
    mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)⟩
  rw [← xp_add]
  exact xp_anti hk1 (by norm_num)

theorem a_fine_pos (hk : 1 ≤ k) : 0 < a_fine k := by
  rw [a_fine_eq]; exact xp_pos hk _

/-- `a / (c Nʲ) = N⁻⁽³⁰⁵⁰⁺ʲ⁾ / c`. -/
theorem a_fine_div (k : ℕ) (c : ℝ) (j : ℕ) :
    a_fine k / (c * (N_slots k : ℝ) ^ j) = xp k (3050 + j) / c := by
  rw [div_mul_eq_div_div_swap, a_fine_eq, xp_div_Npow]

/-- A row with shortfall above `a b_i / N⁴` when some buyer is null on `B`
(lines 741–744). Aligning a worst edge gives `D_i ≥ sf / (8N) > (a / (8 N⁵)) b_i ≥ t b_i`. -/
theorem fine_null_row (hk : 2 ≤ k) {sf g vE D b : ℝ} (hb : 0 ≤ b)
    (hfail : a_fine k * b / (N_slots k : ℝ) ^ 4 < sf) (hsf : sf = -g) (hvE : 0 ≤ vE)
    (hwit : 0 < vE - g → (vE - g) / (8 * (N_slots k : ℝ)) ≤ D) :
    sf / (8 * (N_slots k : ℝ)) ≤ D ∧ a_fine k / (8 * (N_slots k : ℝ) ^ 5) * b < D ∧
      t_fine k * b ≤ a_fine k / (8 * (N_slots k : ℝ) ^ 5) * b ∧ t_fine k * b < D ∧
      sf ≤ 8 * (N_slots k : ℝ) * D := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  have ha := a_fine_pos hk1
  have h0 : 0 ≤ a_fine k * b / (N_slots k : ℝ) ^ 4 := by positivity
  obtain ⟨-, h2, h3⟩ := align_worst_edge hN hsf (by linarith) hvE hwit
  have h4 : a_fine k / (8 * (N_slots k : ℝ) ^ 5) * b < D := by
    calc a_fine k / (8 * (N_slots k : ℝ) ^ 5) * b
        = a_fine k * b / (N_slots k : ℝ) ^ 4 / (8 * (N_slots k : ℝ)) := by
          field_simp
      _ < sf / (8 * (N_slots k : ℝ)) := div_lt_div_of_pos_right hfail (by positivity)
      _ ≤ D := h2
  have h5 : t_fine k * b ≤ a_fine k / (8 * (N_slots k : ℝ) ^ 5) * b := by
    refine mul_le_mul_of_nonneg_right ?_ hb
    rw [a_fine_div, t_fine_eq]
    have := mul_xp_le hk (c := 8) (by norm_num) (by norm_num) (by norm_num : 3050 + 5 < 3056)
    linarith
  exact ⟨h2, h4, h5, lt_of_le_of_lt h5 h4, h3⟩

/-- The fine case with a buyer null on `B`. Aligning a worst edge in each row with shortfall
above `a b_i / N⁴` lets us finance with `t = a / N⁶`, `e = η₀` and `σ = 2a`. -/
theorem fine_null_stock_finance (hk : 2 ≤ k) {ι : Type*} (b sf g vE D : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hD : ∀ i, 0 ≤ D i)
    (hrow : ∀ i, a_fine k * b i / (N_slots k : ℝ) ^ 4 < sf i → sf i = -g i ∧ 0 ≤ vE i ∧
      (0 < vE i - g i → (vE i - g i) / (8 * (N_slots k : ℝ)) ≤ D i))
    (hfail : ∃ i, a_fine k * b i / (N_slots k : ℝ) ^ 4 < sf i) :
    FinanceParams k (t_fine k) (eta0_stock k) (2 * a_fine k) ∧
      FinanceReady k (t_fine k) (2 * a_fine k) b D sf := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  have ha := a_fine_pos hk1
  refine ⟨fine_params hk, ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hfail
    obtain ⟨h1, h2, h3⟩ := hrow i hi
    obtain ⟨-, -, -, h, -⟩ := fine_null_row hk (hb i) hi h1 h2 h3
    exact ⟨i, h⟩
  · have hDi := hD i
    have hbi := hb i
    by_cases hi : a_fine k * b i / (N_slots k : ℝ) ^ 4 < sf i
    · obtain ⟨h1, h2, h3⟩ := hrow i hi
      obtain ⟨-, -, -, -, h⟩ := fine_null_row hk (hb i) hi h1 h2 h3
      nlinarith
    · have h1 : a_fine k * b i / (N_slots k : ℝ) ^ 4 ≤ a_fine k * b i :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith [N_ge hk]))
      nlinarith

/-- The template-interval test (lines 746–753). A far pair has a row `i` where the template
interval `I` between its two marks is worth `v_i(I) ≥ q b_i`. If the reference length of `I`
is below `q b_r / N⁶`, we align `I` with a spare prefix `S` of the same reference length.
Either the discrepancy is at least `q b_i / 2 > t b_i`, giving a witness, or `S` is worth at
least `q b_i / 2` to `i` and less than `q b_r / N⁶` to `r`. -/
theorem fine_template_interval_test (hk : 2 ≤ k) {vI vS vrI vrS bi br D : ℝ} (hbi : 0 < bi)
    (hbr : 0 < br) (hvI : q_stock k * bi ≤ vI)
    (hvrI : vrI < q_stock k * br / (N_slots k : ℝ) ^ 6) (hS : vrS = vrI)
    (hD : |vI - vS| ≤ D) :
    (q_stock k * bi / 2 ≤ |vI - vS| ∧ q_stock k * bi / 2 ≤ D ∧ t_fine k * bi < D) ∨
      (q_stock k * bi / 2 ≤ vS ∧ vrS < q_stock k * br / (N_slots k : ℝ) ^ 6 ∧
        q_stock k / 2 ≤ vS / bi ∧ vrS / br < q_stock k / (N_slots k : ℝ) ^ 6) := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  by_cases h : q_stock k * bi / 2 ≤ |vI - vS|
  · left
    have htq : t_fine k < q_stock k / 2 := by
      rw [t_fine_eq, q_stock_eq]
      have := mul_xp_le hk (c := 4) (by norm_num) (by norm_num) (by norm_num : 3000 < 3056)
      have := xp_pos hk1 3000
      linarith
    have : t_fine k * bi < q_stock k * bi / 2 := by nlinarith
    exact ⟨h, le_trans h hD, by linarith⟩
  · right
    have h1 := (abs_lt.mp (not_le.mp h)).2
    refine ⟨by linarith, by rw [hS]; exact hvrI, ?_, ?_⟩
    · rw [le_div_iff₀ hbi]; linarith
    · rw [div_lt_iff₀ hbr, hS]
      calc vrI < q_stock k * br / (N_slots k : ℝ) ^ 6 := hvrI
        _ = q_stock k / (N_slots k : ℝ) ^ 6 * br := by ring

/-- The nominal differences of a far pair keep both weak signs, since each row's template map
`t_i` is nondecreasing on the requested targets. -/
theorem nominal_signs {ι : Type*} (tm : ι → ℝ → ℝ) (S : ι → Set ℝ)
    (htm : ∀ i, MonotoneOn (tm i) (S i)) (c c' : ι → ℝ) (hc : ∀ i, c i ∈ S i)
    (hc' : ∀ i, c' i ∈ S i) (hneg : ∃ i, c i - c' i ≤ 0) (hpos : ∃ i, 0 ≤ c i - c' i) :
    (∃ i, tm i (c i) - tm i (c' i) ≤ 0) ∧ (∃ i, 0 ≤ tm i (c i) - tm i (c' i)) := by
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨i', hi'⟩ := hpos
  exact ⟨⟨i, sub_nonpos.mpr (htm i (hc i) (hc' i) (by linarith))⟩,
    ⟨i', sub_nonneg.mpr (htm i' (hc' i') (hc i') (by linarith))⟩⟩

/-- If a far pair passes the nominal test, i.e., its witnessing row has nominal difference at
least `g = q b_r / N⁶`, then its nominal difference vector has range at least `g`. -/
theorem fine_nominal_range {ι : Type*} [Fintype ι] [Nonempty ι] (tm : ι → ℝ → ℝ)
    (S : ι → Set ℝ) (htm : ∀ i, MonotoneOn (tm i) (S i)) (c c' : ι → ℝ)
    (hc : ∀ i, c i ∈ S i) (hc' : ∀ i, c' i ∈ S i) (hneg : ∃ i, c i - c' i ≤ 0)
    (hpos : ∃ i, 0 ≤ c i - c' i) (i₀ : ι) {g : ℝ}
    (hpass : g ≤ |tm i₀ (c i₀) - tm i₀ (c' i₀)|) :
    g ≤ univ.sup' univ_nonempty (fun i => tm i (c i) - tm i (c' i)) -
      univ.inf' univ_nonempty (fun i => tm i (c i) - tm i (c' i)) := by
  obtain ⟨h1, h2⟩ := nominal_signs tm S htm c c' hc hc' hneg hpos
  exact le_trans hpass (range_ge_abs (fun i => tm i (c i) - tm i (c' i)) h1 h2 i₀)

/-- The parameters of Proposition 2 on the nominal table (lines 754–757): the range
`g = q b_r / N⁶` and the marking threshold `H = q b_r / N²⁰ = g / N¹⁴ ≤ g / (128 k³)`. -/
theorem fine_nominal_params (hk : 2 ≤ k) {br : ℝ} (hbr : 0 < br) :
    0 < q_stock k * br / (N_slots k : ℝ) ^ 6 ∧ 0 < q_stock k * br / (N_slots k : ℝ) ^ 20 ∧
      q_stock k * br / (N_slots k : ℝ) ^ 20 =
        q_stock k * br / (N_slots k : ℝ) ^ 6 / (N_slots k : ℝ) ^ 14 ∧
      q_stock k * br / (N_slots k : ℝ) ^ 20 ≤
        q_stock k * br / (N_slots k : ℝ) ^ 6 / (128 * (k : ℝ) ^ 3) := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  have hN1 : (1 : ℝ) ≤ (N_slots k : ℝ) := by linarith [N_ge hk]
  have hq : 0 < q_stock k := by rw [q_stock_eq]; exact xp_pos hk1 _
  have e : q_stock k * br / (N_slots k : ℝ) ^ 20 =
      q_stock k * br / (N_slots k : ℝ) ^ 6 / (N_slots k : ℝ) ^ 14 := by
    rw [div_div, ← pow_add]
  refine ⟨by positivity, by positivity, e, ?_⟩
  rw [e]
  refine div_le_div_of_nonneg_left (by positivity) (by have := k_pos hk1; positivity) ?_
  have h1 : (k : ℝ) ^ 3 ≤ (N_slots k : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (k_le_N k) 3
  have h2 : (N_slots k : ℝ) ^ 4 ≤ (N_slots k : ℝ) ^ 14 := pow_le_pow_right₀ hN1 (by norm_num)
  have h3 : (128 : ℝ) ≤ (N_slots k : ℝ) := by linarith [N_ge hk]
  have h4 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have h5 : (N_slots k : ℝ) ^ 4 = (N_slots k : ℝ) * (N_slots k : ℝ) ^ 3 := by ring
  nlinarith

/-! ### The row test (lines 759–771) -/

/-- The row test `r_i = max_{ij open} (a b_i 1_{ij marked} - g_{ij})`. -/
noncomputable def rowTest {κ : Type*} (J : Finset κ) (hJ : J.Nonempty) (a b : ℝ)
    (marked : κ → Prop) [DecidablePred marked] (g : κ → ℝ) : ℝ :=
  J.sup' hJ fun j => a * b * (if marked j then 1 else 0) - g j

/-- The actual shortfall `max_{ij open} (-g_{ij})` of a row at the tested matching. -/
noncomputable def rowShortfall {κ : Type*} (J : Finset κ) (hJ : J.Nonempty) (g : κ → ℝ) : ℝ :=
  J.sup' hJ fun j => -g j

/-- The matched edge is unmarked and has `g_{iM(i)} = 0`, so it gives zero and `r_i ≥ 0`.
Since the bonus `a b_i 1_{ij marked}` is nonnegative, `r_i` bounds the actual shortfall. -/
theorem rowTest_basic {κ : Type*} (J : Finset κ) (hJ : J.Nonempty) {a b : ℝ}
    (marked : κ → Prop) [DecidablePred marked] (g : κ → ℝ) {M : κ} (hM : M ∈ J)
    (hMm : ¬ marked M) (hgM : g M = 0) (hab : 0 ≤ a * b) :
    0 ≤ rowTest J hJ a b marked g ∧ rowShortfall J hJ g ≤ rowTest J hJ a b marked g := by
  unfold rowTest rowShortfall
  constructor
  · have := Finset.le_sup' (fun j => a * b * (if marked j then 1 else 0) - g j) hM
    simp only [hMm, hgM, ite_false, mul_zero, sub_zero] at this
    exact this
  · refine Finset.sup'_le _ _ fun j hj => le_trans ?_ (Finset.le_sup' _ hj)
    split_ifs <;> linarith

/-- The tested edge attains `r_i`. -/
theorem rowTest_attained {κ : Type*} (J : Finset κ) (hJ : J.Nonempty) (a b : ℝ)
    (marked : κ → Prop) [DecidablePred marked] (g : κ → ℝ) :
    ∃ j ∈ J, rowTest J hJ a b marked g = a * b * (if marked j then 1 else 0) - g j := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' hJ
    (fun j => a * b * (if marked j then 1 else 0) - g j)
  exact ⟨j, hj, h⟩

/-- Cases 1 and 2 of the row test (lines 762–765). The tested edge `ij` attains `r_i > 0`.
If it is unmarked, or has `g_{ij} < -a b_i`, then `v_i(E_{ij}) - g_{ij} ≥ -g_{ij} ≥ r_i / 2`.
If it is marked with `v_i(E_{ij}) ≥ a b_i`, then `v_i(E_{ij}) - g_{ij} ≥ r_i`. -/
theorem row_test_gap {a b r g vE : ℝ} {m : Prop} [Decidable m]
    (hr : r = a * b * (if m then 1 else 0) - g) (hrpos : 0 < r) (hvE : 0 ≤ vE)
    (hcase : ¬ m ∨ g < -(a * b) ∨ a * b ≤ vE) : r / 2 ≤ vE - g := by
  split_ifs at hr with hm
  · rcases hcase with h | h | h
    · exact absurd hm h
    · linarith
    · linarith
  · linarith

/-- The row test in a row with `b_i > 0` (lines 759–771). Write `r = r_i`, `sf` for the actual
shortfall and `H = q b_r / N²⁰` for the marking threshold, so every marked edge has
`v_r(E_{ij}) ≥ H`.
* `0 ≤ r` and `sf ≤ r`.
* If `r > a b_i / N⁴`, then either (Cases 1 and 2) the alignment gives
  `D_i ≥ r / (16N) > (a / (16 N⁵)) b_i > t b_i` and `sf ≤ r ≤ 16 N D_i`, or (Case 3) the
  tested edge is marked, `g_{ij} ≥ -a b_i`, `v_i(E_{ij}) < a b_i`, `v_r(E_{ij}) ≥ H`, and
  `sf ≤ r ≤ 2 a b_i`. In Case 3, `E_{ij}` is a retained spare part.
* If `r ≤ a b_i / N⁴`, then `sf ≤ a b_i / N⁴`. -/
theorem fine_row_test (hk : 2 ≤ k) {κ : Type*} (J : Finset κ) (hJ : J.Nonempty) {b br D : ℝ}
    (marked : κ → Prop) [DecidablePred marked] (g vE vrE : κ → ℝ) {M : κ}
    (hb : 0 < b) (hbr : 0 < br) (hM : M ∈ J) (hMm : ¬ marked M) (hgM : g M = 0)
    (hvE : ∀ j ∈ J, 0 ≤ vE j)
    (hwit : ∀ j ∈ J, 0 < vE j - g j → (vE j - g j) / (8 * (N_slots k : ℝ)) ≤ D)
    (hmark : ∀ j ∈ J, marked j → q_stock k * br / (N_slots k : ℝ) ^ 20 ≤ vrE j) :
    0 ≤ rowTest J hJ (a_fine k) b marked g ∧
      rowShortfall J hJ g ≤ rowTest J hJ (a_fine k) b marked g ∧
      (a_fine k * b / (N_slots k : ℝ) ^ 4 < rowTest J hJ (a_fine k) b marked g →
        (rowTest J hJ (a_fine k) b marked g / (16 * (N_slots k : ℝ)) ≤ D ∧
          a_fine k / (16 * (N_slots k : ℝ) ^ 5) * b < D ∧ t_fine k * b < D ∧
          rowShortfall J hJ g ≤ 16 * (N_slots k : ℝ) * D) ∨
        (∃ j ∈ J, marked j ∧ -(a_fine k * b) ≤ g j ∧ vE j < a_fine k * b ∧
          q_stock k * br / (N_slots k : ℝ) ^ 20 ≤ vrE j ∧
          vE j / b < a_fine k ∧ q_stock k / (N_slots k : ℝ) ^ 20 ≤ vrE j / br ∧
          rowTest J hJ (a_fine k) b marked g ≤ 2 * a_fine k * b ∧
          rowShortfall J hJ g ≤ 2 * a_fine k * b)) ∧
      (rowTest J hJ (a_fine k) b marked g ≤ a_fine k * b / (N_slots k : ℝ) ^ 4 →
        rowShortfall J hJ g ≤ a_fine k * b / (N_slots k : ℝ) ^ 4) := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  have ha := a_fine_pos hk1
  have hab : 0 ≤ a_fine k * b := by positivity
  obtain ⟨hr0, hsf⟩ := rowTest_basic J hJ marked g hM hMm hgM hab
  set r := rowTest J hJ (a_fine k) b marked g with hr_def
  set sf := rowShortfall J hJ g
  refine ⟨hr0, hsf, fun hfail => ?_, fun hpass => le_trans hsf hpass⟩
  have hfail0 : 0 ≤ a_fine k * b / (N_slots k : ℝ) ^ 4 := by positivity
  obtain ⟨j, hj, hrj⟩ := rowTest_attained J hJ (a_fine k) b marked g
  rw [← hr_def] at hrj
  by_cases h3 : marked j ∧ -(a_fine k * b) ≤ g j ∧ vE j < a_fine k * b
  · -- Case 3: a retained spare part.
    right
    obtain ⟨hm, hg, hv⟩ := h3
    have hr2 : r ≤ 2 * a_fine k * b := by
      simp only [hm, ite_true, mul_one] at hrj; linarith
    have hvr := hmark j hj hm
    refine ⟨j, hj, hm, hg, hv, hvr, ?_, ?_, hr2, le_trans hsf hr2⟩
    · rw [div_lt_iff₀ hb]; linarith
    · rw [le_div_iff₀ hbr]
      calc q_stock k / (N_slots k : ℝ) ^ 20 * br = q_stock k * br / (N_slots k : ℝ) ^ 20 := by
            ring
        _ ≤ vrE j := hvr
  · -- Cases 1 and 2: a witness.
    left
    have hcase : ¬ marked j ∨ g j < -(a_fine k * b) ∨ a_fine k * b ≤ vE j := by
      by_cases hm : marked j
      · by_cases hg : -(a_fine k * b) ≤ g j
        · exact Or.inr (Or.inr (not_lt.mp fun hv => h3 ⟨hm, hg, hv⟩))
        · exact Or.inr (Or.inl (not_le.mp hg))
      · exact Or.inl hm
    have hgap := row_test_gap hrj (by linarith) (hvE j hj) hcase
    have hD : r / (16 * (N_slots k : ℝ)) ≤ D := by
      calc r / (16 * (N_slots k : ℝ)) = r / 2 / (8 * (N_slots k : ℝ)) := by
            field_simp; ring
        _ ≤ (vE j - g j) / (8 * (N_slots k : ℝ)) :=
            div_le_div_of_nonneg_right hgap (by positivity)
        _ ≤ D := hwit j hj (by linarith)
    have h4 : a_fine k / (16 * (N_slots k : ℝ) ^ 5) * b < D := by
      calc a_fine k / (16 * (N_slots k : ℝ) ^ 5) * b
          = a_fine k * b / (N_slots k : ℝ) ^ 4 / (16 * (N_slots k : ℝ)) := by
            field_simp
        _ < r / (16 * (N_slots k : ℝ)) := div_lt_div_of_pos_right hfail (by positivity)
        _ ≤ D := hD
    have h5 : t_fine k * b < a_fine k / (16 * (N_slots k : ℝ) ^ 5) * b := by
      refine mul_lt_mul_of_pos_right ?_ hb
      rw [a_fine_div, t_fine_eq]
      have := mul_xp_le hk (c := 32) (by norm_num) (by norm_num) (by norm_num : 3050 + 5 < 3056)
      have := xp_pos hk1 (3050 + 5)
      linarith
    have h6 : r ≤ 16 * (N_slots k : ℝ) * D := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hD
    exact ⟨hD, h4, lt_trans h5 h4, le_trans hsf h6⟩

/-- "We have shortfalls at most `16 N D_i + 2 a b_i` throughout", and a row without a
witness of `D_i > t b_i` has shortfall at most `2 a b_i`. -/
theorem fine_row_shortfall (hk : 2 ≤ k) {κ : Type*} (J : Finset κ) (hJ : J.Nonempty)
    {b br D : ℝ} (marked : κ → Prop) [DecidablePred marked] (g vE vrE : κ → ℝ) {M : κ}
    (hb : 0 < b) (hbr : 0 < br) (hD0 : 0 ≤ D) (hM : M ∈ J) (hMm : ¬ marked M) (hgM : g M = 0)
    (hvE : ∀ j ∈ J, 0 ≤ vE j)
    (hwit : ∀ j ∈ J, 0 < vE j - g j → (vE j - g j) / (8 * (N_slots k : ℝ)) ≤ D)
    (hmark : ∀ j ∈ J, marked j → q_stock k * br / (N_slots k : ℝ) ^ 20 ≤ vrE j) :
    rowShortfall J hJ g ≤ 16 * (N_slots k : ℝ) * D + 2 * a_fine k * b ∧
      (t_fine k * b < D ∨ rowShortfall J hJ g ≤ 2 * a_fine k * b) := by
  have hk1 : 1 ≤ k := by omega
  have hN := N_pos hk1
  have ha := a_fine_pos hk1
  have hND : 0 ≤ 16 * (N_slots k : ℝ) * D := by positivity
  obtain ⟨-, hsf, hfail, hpass⟩ :=
    fine_row_test hk J hJ marked g vE vrE hb hbr hM hMm hgM hvE hwit hmark
  by_cases h : a_fine k * b / (N_slots k : ℝ) ^ 4 < rowTest J hJ (a_fine k) b marked g
  · rcases hfail h with ⟨-, -, ht, h1⟩ | ⟨j, -, -, -, -, -, -, -, -, h1⟩
    · exact ⟨by nlinarith, Or.inl ht⟩
    · exact ⟨by linarith, Or.inr h1⟩
  · have h1 := hpass (not_lt.mp h)
    have h2 : a_fine k * b / (N_slots k : ℝ) ^ 4 ≤ 2 * a_fine k * b := by
      have : a_fine k * b / (N_slots k : ℝ) ^ 4 ≤ a_fine k * b :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith [N_ge hk]))
      nlinarith
    exact ⟨by linarith, Or.inr (le_trans h1 h2)⟩

/-- A witness triggers financing (line 771): if some row has `D_i > t b_i`, then the tested
matching qualifies for Section 4.4 with `t = a / N⁶`, `e = η₀` and `σ = 2a`. -/
theorem fine_witness_finance (hk : 2 ≤ k) {ι : Type*} (b D sf : ι → ℝ)
    (hsf : ∀ i, sf i ≤ 16 * (N_slots k : ℝ) * D i + 2 * a_fine k * b i)
    (hfail : ∃ i, t_fine k * b i < D i) :
    FinanceParams k (t_fine k) (eta0_stock k) (2 * a_fine k) ∧
      FinanceReady k (t_fine k) (2 * a_fine k) b D sf :=
  ⟨fine_params hk, hfail, hsf⟩

/-! ### A retained spare part (lines 773–780) -/

/-- The proportion of a part `P` in the enlarged bank `B ∪ P` in row `m`. -/
noncomputable def cropProp {ι : Type*} (v b : ι → ℝ) (m : ι) : ℝ := v m / (b m + v m)

/-- A value ratio `w = v / b` to `B` gives proportion `w / (1 + w)`. -/
theorem cropProp_eq {ι : Type*} (v b : ι → ℝ) (m : ι) (hb : 0 < b m) (hv : 0 ≤ v m) :
    cropProp v b m = (v m / b m) / (1 + v m / b m) := by
  unfold cropProp
  have : b m + v m ≠ 0 := by linarith
  field_simp

theorem prop_le_self {w : ℝ} (hw : 0 ≤ w) : w / (1 + w) ≤ w := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem prop_lt_half {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) : w / (1 + w) < 1 / 2 := by
  rw [div_lt_iff₀ (by linarith)]; linarith

theorem prop_ge {w w₀ : ℝ} (hw₀ : 0 ≤ w₀) (hw₀1 : w₀ ≤ 1) (hw : w₀ ≤ w) :
    w₀ / 2 ≤ w / (1 + w) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith

/-- A spare part retained by the template-interval test: in `B` units it is worth at least
`q / 2` to `i` and less than `q / N⁶` to `r`. -/
def SpareA (k : ℕ) (wi wr : ℝ) : Prop :=
  q_stock k / 2 ≤ wi ∧ wr < q_stock k / (N_slots k : ℝ) ^ 6

/-- A spare part retained by the row test: in `B` units it is worth at least `q / N²⁰` to `r`
and less than `a = q / N⁵⁰` to `i`. -/
def SpareB (k : ℕ) (wi wr : ℝ) : Prop :=
  q_stock k / (N_slots k : ℝ) ^ 20 ≤ wr ∧ wi < a_fine k

theorem q_div_four_N20 (k : ℕ) :
    q_stock k / (4 * (N_slots k : ℝ) ^ 20) = xp k 3020 / 4 := by
  rw [div_mul_eq_div_div_swap, q_stock_eq, xp_div_Npow]

/-- For either kind of retained spare part, one row has proportion below `1/2` and another
row has proportion larger by at least `q / (4 N²⁰)`. -/
theorem spare_props (hk : 2 ≤ k) {wi wr : ℝ} (hwi : 0 ≤ wi) (hwr : 0 ≤ wr)
    (h : SpareA k wi wr ∨ SpareB k wi wr) :
    ∃ lo hi : ℝ, ((lo = wi ∧ hi = wr) ∨ (lo = wr ∧ hi = wi)) ∧ lo / (1 + lo) < 1 / 2 ∧
      q_stock k / (4 * (N_slots k : ℝ) ^ 20) ≤ hi / (1 + hi) - lo / (1 + lo) := by
  have hk1 : 1 ≤ k := by omega
  rw [q_div_four_N20]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- Ratios at least `q / 2` versus below `q / N⁶`.
    rw [q_stock_eq] at h1 h2
    rw [xp_div_Npow] at h2
    have e1 : xp k (3000 + 6) ≤ xp k 1 := xp_anti hk1 (by norm_num)
    have e2 := xp_one_le hk
    have e3 : xp k 3000 / 2 ≤ 1 := by linarith [xp_le_one hk1 3000]
    have e4 : 2000 * xp k (3000 + 6) ≤ xp k 3000 :=
      mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
    have e5 : 2000 * xp k 3020 ≤ xp k 3000 :=
      mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
    have hlo := prop_le_self hwr
    have hhi := prop_ge (by linarith [xp_pos hk1 3000]) e3 h1
    refine ⟨wr, wi, Or.inr ⟨rfl, rfl⟩, prop_lt_half hwr (by linarith), ?_⟩
    linarith
  · -- Ratios at least `q / N²⁰` versus below `a`.
    rw [q_stock_eq, xp_div_Npow] at h1
    rw [a_fine_eq] at h2
    have e1 : xp k (3000 + 20) ≤ 1 := xp_le_one hk1 _
    have e2 : 4 * xp k 3050 ≤ xp k (3000 + 20) :=
      mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
    have e3 := xp_le_one hk1 3050
    have hlo := prop_le_self hwi
    have hhi := prop_ge (xp_pos hk1 _).le e1 h1
    refine ⟨wi, wr, Or.inl ⟨rfl, rfl⟩, prop_lt_half hwi (by linarith), ?_⟩
    have : xp k 3020 = xp k (3000 + 20) := rfl
    linarith

/-- The one-crop split on a retained spare part `P` (lines 775–779). In the enlarged bank
`B ∪ P`, the proportions `x_m` of `P` have minimum below `1/2`, so the one-crop credit
`min x` leaves unspent rate `s = 1 - min x > 1/2`, and they have range at least
`q / (4 N²⁰)`. -/
theorem spare_one_crop (hk : 2 ≤ k) {ι : Type*} [Fintype ι] [Nonempty ι] (v b : ι → ℝ)
    (hb : ∀ m, 0 < b m) (hv : ∀ m, 0 ≤ v m) (i r : ι)
    (hspare : SpareA k (v i / b i) (v r / b r) ∨ SpareB k (v i / b i) (v r / b r)) :
    univ.inf' univ_nonempty (cropProp v b) < 1 / 2 ∧
      1 / 2 < 1 - univ.inf' univ_nonempty (cropProp v b) ∧
      q_stock k / (4 * (N_slots k : ℝ) ^ 20) ≤
        univ.sup' univ_nonempty (cropProp v b) - univ.inf' univ_nonempty (cropProp v b) := by
  obtain ⟨lo, hi, hlh, hlo, hrange⟩ :=
    spare_props hk (div_nonneg (hv i) (hb i).le) (div_nonneg (hv r) (hb r).le) hspare
  have hi' := cropProp_eq v b i (hb i) (hv i)
  have hr' := cropProp_eq v b r (hb r) (hv r)
  have s1 := Finset.le_sup' (cropProp v b) (mem_univ i)
  have s2 := Finset.le_sup' (cropProp v b) (mem_univ r)
  have s3 := Finset.inf'_le (cropProp v b) (mem_univ i)
  have s4 := Finset.inf'_le (cropProp v b) (mem_univ r)
  rcases hlh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← hi'] at hlo hrange; rw [← hr'] at hrange
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [← hr'] at hlo hrange; rw [← hi'] at hrange
    exact ⟨by linarith, by linarith, by linarith⟩

/-- In `B` units the shortfalls are at most `2a`, and moving the spare parent changes each
comparison by at most `10 e b_m` with `e = η₀`. In the units of the enlarged bank, worth
`b'_m ≥ b_m` in row `m`, the shortfall is at most `2a + 10 η₀`. -/
theorem spare_shortfall_units (hk : 1 ≤ k) {sf b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b')
    (hsf : sf ≤ (2 * a_fine k + 10 * eta0_stock k) * b) :
    sf / b' ≤ 2 * a_fine k + 10 * eta0_stock k := by
  have h0 : 0 ≤ 2 * a_fine k + 10 * eta0_stock k := by
    rw [a_fine_eq, eta0_stock_eq]; have := xp_pos hk 3050; have := xp_pos hk 3160; positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The remaining error `2a + 10 η₀` is below `τ_k q / (8000 k² N²⁰)`. -/
theorem spare_error_lt (hk : 2 ≤ k) :
    2 * a_fine k + 10 * eta0_stock k <
      tau k * q_stock k / (8000 * (k : ℝ) ^ 2 * (N_slots k : ℝ) ^ 20) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos := k_pos hk1
  have e : tau k * q_stock k / (8000 * (k : ℝ) ^ 2 * (N_slots k : ℝ) ^ 20) =
      xp k 3032 / (8000 * (k : ℝ) ^ 2) := by
    rw [tau_eq, q_stock_eq, ← xp_add, mul_comm (8000 * (k : ℝ) ^ 2), ← div_div, xp_div_Npow]
  rw [e, a_fine_eq, eta0_stock_eq, lt_div_iff₀ (by positivity)]
  have h1 : (k : ℝ) ^ 2 * xp k 3050 ≤ xp k 3048 := kpow_mul_xp_le hk1 2 3048
  have h2 : (k : ℝ) ^ 2 * xp k 3160 ≤ xp k 3158 := kpow_mul_xp_le hk1 2 3158
  have h3 : xp k 3158 ≤ xp k 3048 := xp_anti hk1 (by norm_num)
  have h4 : 2000 * xp k 3048 ≤ xp k 3033 := mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  have h5 : 2000 * xp k 3033 ≤ xp k 3032 := mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  have h6 := xp_pos hk1 3032
  nlinarith

/-- The threshold `τ_k q / (8000 k² N²⁰)` is `τ_k β` for the smallest split we accept,
`β = s d / (1000 k²)` with `s = 1/2` and `d = q / (4 N²⁰)`. -/
theorem spare_target_eq (hk : 1 ≤ k) :
    tau k * ((1 / 2) * (q_stock k / (4 * (N_slots k : ℝ) ^ 20)) / (1000 * (k : ℝ) ^ 2)) =
      tau k * q_stock k / (8000 * (k : ℝ) ^ 2 * (N_slots k : ℝ) ^ 20) := by
  have := k_pos hk
  have := N_pos hk
  field_simp
  ring

/-- The measured split on a retained spare part (lines 775–779). The one-crop credit leaves
`s > 1/2`, the range is `d ≥ q / (4 N²⁰)`, and the remaining error `2a + 10 η₀` in the
enlarged bank's units is below `τ_k β` for `β = s d / (1000 k²)`. -/
theorem fine_spare_split (hk : 2 ≤ k) {ι : Type*} [Fintype ι] [Nonempty ι] (v b : ι → ℝ)
    (hb : ∀ m, 0 < b m) (hv : ∀ m, 0 ≤ v m) (i r : ι)
    (hspare : SpareA k (v i / b i) (v r / b r) ∨ SpareB k (v i / b i) (v r / b r))
    (sf : ι → ℝ) (hsf : ∀ m, sf m ≤ (2 * a_fine k + 10 * eta0_stock k) * b m) (m : ι) :
    sf m / (b m + v m) <
      tau k * ((1 - univ.inf' univ_nonempty (cropProp v b)) *
        (univ.sup' univ_nonempty (cropProp v b) - univ.inf' univ_nonempty (cropProp v b)) /
        (1000 * (k : ℝ) ^ 2)) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨-, hs, hd⟩ := spare_one_crop hk v b hb hv i r hspare
  set s := 1 - univ.inf' univ_nonempty (cropProp v b)
  set d := univ.sup' univ_nonempty (cropProp v b) - univ.inf' univ_nonempty (cropProp v b)
  have h1 := spare_shortfall_units (b' := b m + v m) hk1 (hb m) (by linarith [hv m]) (hsf m)
  have h2 := spare_error_lt hk
  rw [← spare_target_eq hk1] at h2
  have hq : 0 ≤ q_stock k / (4 * (N_slots k : ℝ) ^ 20) := by
    rw [q_div_four_N20]; have := xp_pos hk1 3020; positivity
  have htau : 0 < tau k := by rw [tau_eq]; exact xp_pos hk1 _
  have hkk : 0 < 1000 * (k : ℝ) ^ 2 := by have := k_pos hk1; positivity
  have h3 : (1 / 2) * (q_stock k / (4 * (N_slots k : ℝ) ^ 20)) ≤ s * d :=
    mul_le_mul hs.le hd hq (by linarith)
  have h4 : tau k * ((1 / 2) * (q_stock k / (4 * (N_slots k : ℝ) ^ 20)) /
      (1000 * (k : ℝ) ^ 2)) ≤ tau k * (s * d / (1000 * (k : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hkk.le) htau.le
  linarith

/-! ### The nominal placement succeeded (lines 781–788) -/

/-- A marked edge in a row that passed the test has `a b_i - g_{ij} ≤ r_i ≤ a b_i / N⁴`, so
its true gap in `B` units is at least `a - a / N⁴`. -/
theorem fine_marked_gap (k : ℕ) {b g r : ℝ} (hb : 0 < b) (hr : a_fine k * b - g ≤ r)
    (hpass : r ≤ a_fine k * b / (N_slots k : ℝ) ^ 4) :
    a_fine k - a_fine k / (N_slots k : ℝ) ^ 4 ≤ g / b := by
  rw [le_div_iff₀ hb]
  have e : a_fine k * b / (N_slots k : ℝ) ^ 4 = a_fine k / (N_slots k : ℝ) ^ 4 * b := by ring
  nlinarith

/-- The nominal placement succeeded. Let `T` be the actual paid table, so `T i j / b_i` is
its value in `B` units, and let every marked edge have true gap at least `a - a / N⁴` in
`B` units. Take a maximum-weight actual matching `M'` whose least credits `p` satisfy
`0 ≤ p_j ≤ k a / N⁴`. Then the total credit is at most `k² a / N⁴ < 1/4`, the supported
utility of each row is at least the value of its previous label, and every original mark
still has supported slack at least `a - (k + 1) a / N⁴ > a / 2`. -/
theorem fine_nominal_succeeded (hk : 2 ≤ k) {ι κ : Type*} [Fintype κ]
    (hcard : Fintype.card κ = k) (T : ι → κ → ℝ) (b : ι → ℝ) (M M' : ι → κ) (p : κ → ℝ)
    (marked : ι → κ → Prop) (hp0 : ∀ j, 0 ≤ p j)
    (hpk : ∀ j, p j ≤ k * (a_fine k / (N_slots k : ℝ) ^ 4))
    (hsupp : ∀ i j, T i j / b i + p j ≤ T i (M' i) / b i + p (M' i))
    (hgap : ∀ i j, marked i j →
      a_fine k - a_fine k / (N_slots k : ℝ) ^ 4 ≤ (T i (M i) - T i j) / b i) :
    ∑ j, p j ≤ (k : ℝ) ^ 2 * (a_fine k / (N_slots k : ℝ) ^ 4) ∧ ∑ j, p j < 1 / 4 ∧
      (∀ i, T i (M i) / b i ≤ T i (M' i) / b i + p (M' i)) ∧
      ∀ i j, marked i j →
        a_fine k - (k + 1) * (a_fine k / (N_slots k : ℝ) ^ 4) ≤
          (T i (M' i) / b i + p (M' i)) - (T i j / b i + p j) ∧
        a_fine k / 2 < (T i (M' i) / b i + p (M' i)) - (T i j / b i + p j) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos := k_pos hk1
  have e : a_fine k / (N_slots k : ℝ) ^ 4 = xp k 3054 := by rw [a_fine_eq, xp_div_Npow]
  have hsum := credits_sum_le hcard p hpk
  have hlt : (k : ℝ) ^ 2 * (a_fine k / (N_slots k : ℝ) ^ 4) < 1 / 4 := by
    rw [e]
    have h1 : (k : ℝ) ^ 2 * xp k 3054 ≤ xp k 3052 := kpow_mul_xp_le hk1 2 3052
    have h2 : xp k 3052 ≤ xp k 1 := xp_anti hk1 (by norm_num)
    have h3 := xp_one_le hk
    linarith
  have hrow : ∀ i, T i (M i) / b i ≤ T i (M' i) / b i + p (M' i) := fun i => by
    have := hsupp i (M i); have := hp0 (M i); linarith
  have hhalf : (k + 1) * (a_fine k / (N_slots k : ℝ) ^ 4) < a_fine k / 2 := by
    rw [e, a_fine_eq]
    have h1 : (k : ℝ) ^ 1 * xp k (3053 + 1) ≤ xp k 3053 := kpow_mul_xp_le hk1 1 3053
    rw [pow_one] at h1
    have h1' : (k : ℝ) * xp k 3054 ≤ xp k 3053 := h1
    have h2 : xp k 3054 ≤ xp k 3053 := xp_anti hk1 (by norm_num)
    have h3 : 8 * xp k 3053 ≤ xp k 3050 := mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
    have h4 := xp_pos hk1 3050
    nlinarith
  refine ⟨hsum, lt_of_le_of_lt hsum hlt, hrow, fun i j hm => ?_⟩
  have h1 := hgap i j hm
  have h2 := hpk j
  have h3 := hrow i
  rw [sub_div] at h1
  have h4 : a_fine k - (k + 1) * (a_fine k / (N_slots k : ℝ) ^ 4) ≤
      (T i (M' i) / b i + p (M' i)) - (T i j / b i + p j) := by
    nlinarith
  exact ⟨h4, by linarith⟩

/-- The final slack payment `h = a / 2` of the fine case satisfies `0 < h ≤ 1`. -/
theorem fine_h (hk : 1 ≤ k) : 0 < a_fine k / 2 ∧ a_fine k / 2 ≤ 1 := by
  rw [a_fine_eq]
  have := xp_pos hk 3050
  have := xp_le_one hk 3050
  constructor <;> linarith

end Fine

/-! ## Bounds for the stage (lines 789–803) -/

section StageBounds

variable {k : ℕ}

/-- The constants behind the bounds: `η₀ = N⁻³¹⁶⁰`, `t = a / N⁶ = N⁻³⁰⁵⁶` and `k = N / 1000`. -/
theorem stage_constants (k : ℕ) :
    eta0_stock k = ((N_slots k : ℝ))⁻¹ ^ 3160 ∧ t_fine k = ((N_slots k : ℝ))⁻¹ ^ 3056 ∧
      (k : ℝ) = (N_slots k : ℝ) / 1000 := by
  rw [eta0_stock_eq, t_fine_eq, xp_def, xp_def]
  exact ⟨rfl, rfl, k_eq_N k⟩

/-- The slack payments of the stage: `h = (t / 2) / (128 k³)` in Section 4.4 for
`t ∈ {N⁻¹⁵⁰⁰, N²⁵ q, a / N⁶}`, `h = η₀ / (128 k³)` in the comparable case and `h = a / 2`
in the fine case. -/
def SlackPayment (k : ℕ) (h : ℝ) : Prop :=
  h = t_identical k / 2 / (128 * (k : ℝ) ^ 3) ∨ h = t_comparable k / 2 / (128 * (k : ℝ) ^ 3) ∨
    h = t_fine k / 2 / (128 * (k : ℝ) ^ 3) ∨ h = eta0_stock k / (128 * (k : ℝ) ^ 3) ∨
    h = a_fine k / 2

/-- Dividing by `128 k³` costs at most three powers of `N⁻¹`. -/
theorem slack_div_bounds (hk : 2 ≤ k) {g : ℝ} (hg : xp k 3160 ≤ g) (hg1 : g ≤ 1) :
    xp k 3163 ≤ g / (128 * (k : ℝ) ^ 3) ∧ g / (128 * (k : ℝ) ^ 3) ≤ 1 := by
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1'
  have hpos : 0 < 128 * (k : ℝ) ^ 3 := by positivity
  constructor
  · rw [le_div_iff₀ hpos]
    have e : (k : ℝ) ^ 3 * xp k (3160 + 3) = xp k 3160 / 1000 ^ 3 := kpow_mul_xp hk1 3 3160
    have := xp_pos hk1 3160
    have e' : xp k 3163 = xp k (3160 + 3) := rfl
    rw [e']
    nlinarith
  · rw [div_le_one hpos]; linarith

/-- Every slack payment satisfies `N⁻³¹⁶³ ≤ h ≤ 1`. -/
theorem slack_payment_bounds (hk : 2 ≤ k) {h : ℝ} (hh : SlackPayment k h) :
    ((N_slots k : ℝ))⁻¹ ^ 3163 ≤ h ∧ h ≤ 1 := by
  have hk1 : 1 ≤ k := by omega
  rw [← xp_def]
  -- The three thresholds of Section 4.4 are `N⁻ⁿ` with `n ≤ 3056`.
  have half : ∀ n : ℕ, n < 3160 → xp k 3160 ≤ xp k n / 2 ∧ xp k n / 2 ≤ 1 := fun n hn => by
    have := mul_xp_le hk (c := 2) (by norm_num) (by norm_num) hn
    have := xp_le_one hk1 n
    have := xp_pos hk1 n
    constructor <;> linarith
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · rw [t_identical_eq]
    obtain ⟨h1, h2⟩ := half 1500 (by norm_num)
    exact slack_div_bounds hk h1 h2
  · rw [t_comparable_eq hk1]
    obtain ⟨h1, h2⟩ := half 2975 (by norm_num)
    exact slack_div_bounds hk h1 h2
  · rw [t_fine_eq]
    obtain ⟨h1, h2⟩ := half 3056 (by norm_num)
    exact slack_div_bounds hk h1 h2
  · rw [eta0_stock_eq]
    exact slack_div_bounds hk le_rfl (xp_le_one hk1 _)
  · rw [a_fine_eq]
    have := mul_xp_le hk (c := 2) (by norm_num) (by norm_num) (by norm_num : 3050 < 3163)
    have := xp_le_one hk1 3050
    constructor <;> linarith

/-- A failed grant test gives `d > τ_k h / 200 ≥ N⁻³¹⁷⁶`. -/
theorem failed_grant_bound (hk : 2 ≤ k) {h d : ℝ} (hh : SlackPayment k h)
    (hd : tau k * h / 200 < d) :
    ((N_slots k : ℝ))⁻¹ ^ 3176 ≤ tau k * h / 200 ∧ ((N_slots k : ℝ))⁻¹ ^ 3176 < d := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨h1, -⟩ := slack_payment_bounds hk hh
  rw [← xp_def] at h1 ⊢
  have h2 : xp k 3175 ≤ tau k * h := by
    rw [tau_eq, show (3175 : ℕ) = 12 + 3163 by norm_num, xp_add]
    exact mul_le_mul_of_nonneg_left h1 (xp_pos hk1 _).le
  have h3 : 200 * xp k 3176 ≤ xp k 3175 := mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  have h4 : xp k 3176 ≤ tau k * h / 200 := by rw [le_div_iff₀ (by norm_num)]; linarith
  exact ⟨h4, lt_of_le_of_lt h4 hd⟩

/-- A measured split has `β = s d / (1000 k²)`. If `s ≥ N⁻ᵐ` and `d ≥ N⁻ⁿ`, then
`β ≥ N⁻⁽ᵐ⁺ⁿ⁺³⁾`. -/
theorem measured_beta_ge (hk : 2 ≤ k) {s d : ℝ} {m n : ℕ} (hs : xp k m ≤ s) (hd : xp k n ≤ d) :
    xp k (m + n + 3) ≤ s * d / (1000 * (k : ℝ) ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos := k_pos hk1
  have hsd : xp k (m + n) ≤ s * d := by
    rw [xp_add]
    exact mul_le_mul hs hd (xp_pos hk1 n).le (le_trans (xp_pos hk1 m).le hs)
  rw [le_div_iff₀ (by positivity), show m + n + 3 = (m + n + 1) + 2 by omega]
  have h1 : (k : ℝ) ^ 2 * xp k ((m + n + 1) + 2) ≤ xp k (m + n + 1) :=
    kpow_mul_xp_le hk1 2 (m + n + 1)
  have h2 : 1000 * xp k (m + n + 1) ≤ xp k (m + n) :=
    mul_xp_le hk (by norm_num) (by norm_num) (by omega)
  nlinarith

/-- The ordinary divisions produced in Section 4:
* the non-elementary sink, `β = N⁻⁵`;
* separating the null buyers, `β = s / 2` with `s ≥ 1/2` or `s ≥ N⁻¹⁰⁰`;
* measured splits `β = s d / (1000 k²)`: on `U` with `s ≥ 3/4`, `d ≥ N⁻⁵⁰⁰¹`; after a failed
  grant test with `s ≥ 3/4`, `d ≥ N⁻³¹⁷⁶`; after one crop with `s, d ≥ N⁻¹⁰⁰`; after two crops
  with `s, d ≥ N⁻²⁰`; and on a retained spare part with `s ≥ 1/2`, `d ≥ q / (4 N²⁰)`. -/
inductive OrdinaryDivision (k : ℕ) : ℝ → Prop
  | sink : OrdinaryDivision k (((N_slots k : ℝ))⁻¹ ^ 5)
  | nullHalf {s : ℝ} (hs : 1 / 2 ≤ s) : OrdinaryDivision k (s / 2)
  | nullSmall {s : ℝ} (hs : ((N_slots k : ℝ))⁻¹ ^ 100 ≤ s) : OrdinaryDivision k (s / 2)
  | measuredU {s d : ℝ} (hs : 3 / 4 ≤ s) (hd : ((N_slots k : ℝ))⁻¹ ^ 5001 ≤ d) :
      OrdinaryDivision k (s * d / (1000 * (k : ℝ) ^ 2))
  | failedGrant {s d : ℝ} (hs : 3 / 4 ≤ s) (hd : ((N_slots k : ℝ))⁻¹ ^ 3176 ≤ d) :
      OrdinaryDivision k (s * d / (1000 * (k : ℝ) ^ 2))
  | oneCrop {s d : ℝ} (hs : ((N_slots k : ℝ))⁻¹ ^ 100 ≤ s)
      (hd : ((N_slots k : ℝ))⁻¹ ^ 100 ≤ d) : OrdinaryDivision k (s * d / (1000 * (k : ℝ) ^ 2))
  | twoCrops {s d : ℝ} (hs : ((N_slots k : ℝ))⁻¹ ^ 20 ≤ s)
      (hd : ((N_slots k : ℝ))⁻¹ ^ 20 ≤ d) : OrdinaryDivision k (s * d / (1000 * (k : ℝ) ^ 2))
  | spare {s d : ℝ} (hs : 1 / 2 ≤ s) (hd : q_stock k / (4 * (N_slots k : ℝ) ^ 20) ≤ d) :
      OrdinaryDivision k (s * d / (1000 * (k : ℝ) ^ 2))

/-- A measured split on `U` uses a slot cost above `F N⁻⁵⁰⁰⁰ = N⁻⁵⁰⁰¹`, where `F = 1 / N`. -/
theorem slot_cost_threshold (k : ℕ) :
    1 / (N_slots k : ℝ) * ((N_slots k : ℝ))⁻¹ ^ 5000 = ((N_slots k : ℝ))⁻¹ ^ 5001 := by
  rw [← xp_def, ← xp_def, one_div, ← xp_one, ← xp_add]

/-- In the crop and spare tests, the unspent rate and the range used for a split are at
least `N⁻³⁰²¹`. -/
theorem crop_spare_rates_ge (hk : 2 ≤ k) :
    ((N_slots k : ℝ))⁻¹ ^ 3021 ≤ ((N_slots k : ℝ))⁻¹ ^ 100 ∧
      ((N_slots k : ℝ))⁻¹ ^ 3021 ≤ ((N_slots k : ℝ))⁻¹ ^ 20 ∧
      ((N_slots k : ℝ))⁻¹ ^ 3021 ≤ 1 / 2 ∧
      ((N_slots k : ℝ))⁻¹ ^ 3021 ≤ q_stock k / (4 * (N_slots k : ℝ) ^ 20) := by
  have hk1 : 1 ≤ k := by omega
  simp only [← xp_def]
  rw [q_div_four_N20]
  have h1 : xp k 3021 ≤ xp k 1 := xp_anti hk1 (by norm_num)
  have h2 := xp_one_le hk
  have h3 : 4 * xp k 3021 ≤ xp k 3020 := mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  exact ⟨xp_anti hk1 (by norm_num), xp_anti hk1 (by norm_num), by linarith, by linarith⟩

/-- Every ordinary division of Section 4 has `β ≥ N⁻⁵¹⁰⁰`. -/
theorem ordinary_division_beta (hk : 2 ≤ k) {β : ℝ} (h : OrdinaryDivision k β) :
    ((N_slots k : ℝ))⁻¹ ^ 5100 ≤ β := by
  have hk1 : 1 ≤ k := by omega
  have hx1 := xp_one_le hk
  have hhalf : xp k 1 ≤ 1 / 2 := by linarith
  have h3q : xp k 1 ≤ 3 / 4 := by linarith
  have hx := xp_pos hk1 5100
  have hfin : ∀ n : ℕ, n ≤ 5100 → ∀ {β : ℝ}, xp k n ≤ β → xp k 5100 ≤ β :=
    fun n hn β hβ => le_trans (xp_anti hk1 hn) hβ
  rw [← xp_def]
  cases h with
  | sink => rw [← xp_def]; exact xp_anti hk1 (by norm_num)
  | nullHalf hs =>
    have : xp k 5100 ≤ 1 / 4 := by linarith [xp_anti hk1 (by norm_num : 1 ≤ 5100)]
    linarith
  | nullSmall hs =>
    rw [← xp_def] at hs
    have := mul_xp_le hk (c := 2) (by norm_num) (by norm_num) (by norm_num : 100 < 5100)
    linarith
  | measuredU hs hd =>
    rw [← xp_def] at hd
    exact hfin _ (by norm_num) (measured_beta_ge hk (m := 1) (n := 5001) (by linarith) hd)
  | failedGrant hs hd =>
    rw [← xp_def] at hd
    exact hfin _ (by norm_num) (measured_beta_ge hk (m := 1) (n := 3176) (by linarith) hd)
  | oneCrop hs hd =>
    rw [← xp_def] at hs hd
    exact hfin _ (by norm_num) (measured_beta_ge hk (m := 100) (n := 100) hs hd)
  | twoCrops hs hd =>
    rw [← xp_def] at hs hd
    exact hfin _ (by norm_num) (measured_beta_ge hk (m := 20) (n := 20) hs hd)
  | spare hs hd =>
    have hd' : xp k 3021 ≤ _ := le_trans ((xp_def k 3021).le.trans
      (crop_spare_rates_ge hk).2.2.2) hd
    exact hfin _ (by norm_num) (measured_beta_ge hk (m := 1) (n := 3021) (by linarith) hd')

theorem inv_pow_le_inv_pow {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (n : ℕ) :
    c⁻¹ ^ n ≤ a⁻¹ ^ n :=
  pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le ha hac).le) (inv_anti₀ ha hac) n

/-- Hence every ordinary division has `β ≥ P⁻⁵¹⁰⁰` for `P = L (k + 2)` with `L ≥ 1000`. -/
theorem ordinary_division_beta_P (hk : 2 ≤ k) {β L : ℝ} (hL : 1000 ≤ L)
    (h : OrdinaryDivision k β) : (L * ((k : ℝ) + 2))⁻¹ ^ 5100 ≤ β := by
  have hk1 : 1 ≤ k := by omega
  have hNP : (N_slots k : ℝ) ≤ L * ((k : ℝ) + 2) := by
    rw [N_cast]; have := k_pos hk1; nlinarith
  exact le_trans (inv_pow_le_inv_pow (N_pos hk1) hNP 5100) (ordinary_division_beta hk h)

end StageBounds

end LeanAlmostCubic.Section4.Cases
