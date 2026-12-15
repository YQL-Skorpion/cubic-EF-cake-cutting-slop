import LeanCubic.UpperBound.GraphDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scale Schedule, Uniform Precision Powers, Nested-Trial Query Accounting, and $O(n^3)$ Charging

This module formalizes the analytical, combinatorial, and summation backbone of the $O(n^3)$ upper
bound in *Optimal Query Complexity of Exact Envy-Free Cake Cutting*:

1. **Section 3.2(a) Scale Schedule & Population Cutoff $K_0$** (PDF pp. 8–10, lines 344–377 &
   457–471): branching parameter `b_branch = 128`, level count `H_levels`, scale divisor `T_scale`,
   incidence budget `A_budget`, heavy-degree cutoff `d_heavy`, stock supply `m_stock`, and the
   explicit population cutoff `K_0_cutoff` establishing all seven scale, parent-waiting, stock, and
   trial-tree call bounds simultaneously.
2. **Appendix H & Lemma 3.4.1 (`res:3.4.1`) Nested-Trial Query Accounting** (PDF pp. 17 & 65–68,
   lines 819–834 & 3148–3316): joint block count `B_star`, subpolynomial $K^{o(1)}$ and $A_H$
   absorption bounds, the Section H.2 Older Audience Degree Bound across frozen entrance graphs,
   Lemma 3.4.1 (`B_0 (j + 2)^r A_{j-1}` local query cost), and the polynomial upper bound
   `P_list ≤ (1000 * k)^{C_P}` on signed-list coefficients and logical atoms.
3. **Section 3.4(b) Geometric Trial-Tree Weights `w_charge` & Appendix G.2 / G.4 Uniform Precision
   Powers** (PDF pp. 17 & 62–65, lines 835–857, 2972–2995, & 3076–3147): `w_charge` absorbing all
   discarded layouts, child-splitting identity `w_j / 128^3 = w_{j+1}`, weighted geometric level
   sums, and the complete 17-quantity uniform precision schedule `x = N^{-L}` satisfying every
   inequality of Sections F.4, F.5, G.2, G.3, and G.4 simultaneously across all depths.
4. **Section 3.5 Phase, Sparse-Bottom, and Division-Tree $O(n^3)$ Summations** (PDF pp. 18–20,
   lines 884–996): sparse-bottom $\Delta < m_H$ exponential edge-decay step bound and $w_{H+1}$
   absorption into $O(K^3)$, per-buyer and $n$-buyer geometric phase-halving sums, and the cubic
   potential telescoping `u^3 - ∑_l u_l^3 ≥ u^2 s` proving the $3 n^3$ global division-tree bound.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

/-! ## Elementary Logarithm and Exponential Helpers -/

section ElementaryBounds

/-- Elementary bound `exp(1/2) ≤ 2` from `1 - 1/2 ≤ exp(-1/2)`. -/
private lemma exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (- ((1 : ℝ) / 2)) := by
    have := Real.add_one_le_exp (- ((1 : ℝ) / 2))
    linarith
  rw [Real.exp_neg] at h1
  have hexp : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have h2 : (1 : ℝ) / 2 * Real.exp ((1 : ℝ) / 2) ≤ 1 := by
    calc (1 : ℝ) / 2 * Real.exp ((1 : ℝ) / 2)
        ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ * Real.exp ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 hexp.le
      _ = 1 := inv_mul_cancel₀ hexp.ne'
  linarith

/-- Elementary bound `exp 1 < 4` from `1 - 1/3 ≤ exp(-1/3)` cubed (`27/8 < 4`). -/
private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (2 : ℝ) / 3 ≤ Real.exp (- ((1 : ℝ) / 3)) := by
    have := Real.add_one_le_exp (- ((1 : ℝ) / 3))
    linarith
  rw [Real.exp_neg] at h1
  have hexp : 0 < Real.exp ((1 : ℝ) / 3) := Real.exp_pos _
  have h2 : Real.exp ((1 : ℝ) / 3) ≤ 3 / 2 := by
    have hm : (2 : ℝ) / 3 * Real.exp ((1 : ℝ) / 3) ≤ 1 := by
      calc (2 : ℝ) / 3 * Real.exp ((1 : ℝ) / 3)
          ≤ (Real.exp ((1 : ℝ) / 3))⁻¹ * Real.exp ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h1 hexp.le
        _ = 1 := inv_mul_cancel₀ hexp.ne'
    linarith
  have hcube : Real.exp 1 = (Real.exp ((1 : ℝ) / 3)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hcube]
  calc (Real.exp ((1 : ℝ) / 3)) ^ 3
      ≤ ((3 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hexp.le h2 3
    _ < 4 := by norm_num

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) exp_one_lt_four

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith [one_lt_log_four]

private lemma one_lt_log_128 : (1 : ℝ) < Real.log 128 := by
  calc (1 : ℝ) < Real.log 4 := one_lt_log_four
    _ ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)

private lemma log_128_pos : (0 : ℝ) < Real.log 128 :=
  lt_trans zero_lt_one one_lt_log_128

/-- For every `y > 0` and `α > 0`, `Real.log y ≤ y ^ α / α`. -/
lemma log_le_rpow_div {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ y ^ α / α := by
  have hrp : 0 < y ^ α := Real.rpow_pos_of_pos hy α
  have h1 : Real.log (y ^ α) ≤ y ^ α - 1 := Real.log_le_sub_one_of_pos hrp
  rw [Real.log_rpow hy α] at h1
  rw [le_div_iff₀' hα]
  linarith

/-- Uniform polynomial-vs-exponential bound: for every `r m : ℕ`,
`((m + 1 : ℕ) : ℝ) ^ r ≤ 2 * (2 * (r + 1 : ℝ)) ^ r * (2 : ℝ) ^ m`. -/
lemma nat_succ_pow_le_mul_two_pow (r m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ r ≤ 2 * (2 * ((r : ℝ) + 1)) ^ r * (2 : ℝ) ^ m := by
  cases r with
  | zero =>
      simp only [pow_zero]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  | succ r' =>
      set R : ℝ := (Nat.succ r' : ℝ)
      have hR_pos : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos r')
      set v : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * R)
      have hv_le : v ≤ Real.exp v := by
        have := Real.add_one_le_exp v
        linarith
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (2 * R) * Real.exp v := by
        have h2R : 0 < 2 * R := by positivity
        exact (div_le_iff₀' h2R).mp hv_le
      have hpow : ((m + 1 : ℕ) : ℝ) ^ (r' + 1) ≤
          (2 * R) ^ (r' + 1) * (Real.exp v) ^ (r' + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le (r' + 1)
      have hexp_eq : (Real.exp v) ^ (r' + 1) =
          Real.exp ((1 : ℝ) / 2) * (Real.exp ((1 : ℝ) / 2)) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hR_ne : R ≠ 0 := hR_pos.ne'
        have hcast : ((r' + 1 : ℕ) : ℝ) = R := rfl
        rw [hcast]
        dsimp [v]
        push_cast
        field_simp [hR_ne]
        ring
      rw [hexp_eq] at hpow
      have hbase : (2 * R) ^ (r' + 1) ≤ (2 * ((Nat.succ r' : ℝ) + 1)) ^ (r' + 1) :=
        pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith) (r' + 1)
      have hexp_m : (Real.exp ((1 : ℝ) / 2)) ^ m ≤ (2 : ℝ) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two m
      have hexp_1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := exp_half_le_two
      calc ((m + 1 : ℕ) : ℝ) ^ (r' + 1)
          ≤ (2 * R) ^ (r' + 1) * (Real.exp ((1 : ℝ) / 2) * (Real.exp ((1 : ℝ) / 2)) ^ m) := hpow
        _ ≤ (2 * ((Nat.succ r' : ℝ) + 1)) ^ (r' + 1) * (2 * (2 : ℝ) ^ m) := by
            refine mul_le_mul hbase ?_ (by positivity) (by positivity)
            exact mul_le_mul hexp_1 hexp_m (by positivity) (by norm_num)
        _ = 2 * (2 * ((Nat.succ r' : ℝ) + 1)) ^ (r' + 1) * (2 : ℝ) ^ m := by ring

lemma add_two_le_two_mul_two_pow (m : ℕ) : m + 2 ≤ 2 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h1 : 1 ≤ 2 * 2 ^ m := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      calc m + 1 + 2 = (m + 2) + 1 := by omega
        _ ≤ 2 * 2 ^ m + 2 * 2 ^ m := Nat.add_le_add ih h1
        _ = 2 * 2 ^ (m + 1) := by ring

end ElementaryBounds

/-! ## Part 1: Section 3.2(a) Scale Schedule & Population Cutoff `K_0` -/

/-- Branching parameter `b = 128` (Section 3.2(a), p. 8, line 350). -/
def b_branch : ℕ := 128

@[simp]
lemma b_branch_eq : b_branch = 128 := rfl

/-- Number of dense levels `H = max {1, ⌈log_128 log(2K)⌉}` above the population cutoff
(Section 3.2(a), p. 8, line 352). -/
noncomputable def H_levels (K : ℕ) : ℕ :=
  max 1 ⌈Real.log (Real.log (2 * (K : ℝ))) / Real.log 128⌉₊

/-- Cutoff-aware dense-level count setting `H = 0` below `K_0` (Section 3.2(a), p. 8, line 376). -/
noncomputable def H_levels_cutoff (K_0 K : ℕ) : ℕ :=
  if K < K_0 then 0 else H_levels K

@[simp]
lemma H_levels_cutoff_of_lt {K_0 K : ℕ} (h : K < K_0) :
    H_levels_cutoff K_0 K = 0 := by
  simp [H_levels_cutoff, h]

@[simp]
lemma H_levels_cutoff_of_le {K_0 K : ℕ} (h : K_0 ≤ K) :
    H_levels_cutoff K_0 K = H_levels K := by
  simp [H_levels_cutoff, not_lt.mpr h]

lemma one_le_H_levels (K : ℕ) : 1 ≤ H_levels K :=
  le_max_left 1 _

lemma H_levels_pos (K : ℕ) : 0 < H_levels K :=
  one_le_H_levels K

/-- Scale divisor `T_j = 128^{5j}` (Section 3.2(a), p. 8, line 352). -/
def T_scale (j : ℕ) : ℕ := 128 ^ (5 * j)

@[simp]
lemma T_scale_zero : T_scale 0 = 1 := by simp [T_scale]

lemma T_scale_pos (j : ℕ) : 0 < T_scale j := by
  unfold T_scale
  positivity

lemma one_le_T_scale (j : ℕ) : 1 ≤ T_scale j :=
  T_scale_pos j

lemma T_scale_succ (j : ℕ) : T_scale (j + 1) = 128 ^ 5 * T_scale j := by
  unfold T_scale
  rw [Nat.mul_add, pow_add, mul_comm]

lemma T_scale_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : T_scale j₁ ≤ T_scale j₂ :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 5 h)

/-- Incidence budget `A_j = K^2 / T_j` (Section 3.2(a), p. 8, line 353). -/
noncomputable def A_budget (K j : ℕ) : ℝ :=
  (K : ℝ) ^ 2 / (T_scale j : ℝ)

@[simp]
lemma A_budget_zero (K : ℕ) : A_budget K 0 = (K : ℝ) ^ 2 := by
  simp [A_budget]

lemma A_budget_nonneg (K j : ℕ) : 0 ≤ A_budget K j := by
  unfold A_budget
  positivity

lemma A_budget_pos {K : ℕ} (hK : 1 ≤ K) (j : ℕ) : 0 < A_budget K j := by
  unfold A_budget
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT' : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr (T_scale_pos j)
  positivity

lemma A_budget_succ (K j : ℕ) : A_budget K (j + 1) = A_budget K j / (128 : ℝ) ^ 5 := by
  unfold A_budget
  rw [T_scale_succ]
  push_cast
  ring

lemma A_budget_pred_eq {K j : ℕ} (hj : 1 ≤ j) :
    A_budget K (j - 1) = (128 : ℝ) ^ 5 * A_budget K j := by
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have := A_budget_succ K (j - 1)
  rw [hsub] at this
  linarith

lemma A_budget_anti {K j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : A_budget K j₂ ≤ A_budget K j₁ := by
  unfold A_budget
  have hT1 : (0 : ℝ) < (T_scale j₁ : ℝ) := Nat.cast_pos.mpr (T_scale_pos j₁)
  have hTle : (T_scale j₁ : ℝ) ≤ (T_scale j₂ : ℝ) := Nat.cast_le.mpr (T_scale_mono h)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hT1 hTle

/-- Heavy-title degree cutoff `d_j = ⌊K / T_j⌋` (Section 3.2(a), p. 8, line 353). -/
def d_heavy (K j : ℕ) : ℕ := K / T_scale j

@[simp]
lemma d_heavy_zero (K : ℕ) : d_heavy K 0 = K := by
  simp [d_heavy]

lemma d_heavy_anti {K j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : d_heavy K j₂ ≤ d_heavy K j₁ :=
  Nat.div_le_div_left (T_scale_mono h) (T_scale_pos j₁)

lemma d_heavy_cast_le (K j : ℕ) : (d_heavy K j : ℝ) ≤ (K : ℝ) / (T_scale j : ℝ) := by
  unfold d_heavy
  have hT : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr (T_scale_pos j)
  rw [le_div_iff₀ hT]
  exact_mod_cast Nat.div_mul_le_self K (T_scale j)

lemma sub_one_lt_d_heavy_cast (K j : ℕ) :
    (K : ℝ) / (T_scale j : ℝ) - 1 < (d_heavy K j : ℝ) := by
  unfold d_heavy
  have hT_pos : 0 < T_scale j := T_scale_pos j
  have hT : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr hT_pos
  have hlt : K < (K / T_scale j + 1) * T_scale j := by
    have hmod := Nat.div_add_mod K (T_scale j)
    have hrem := Nat.mod_lt K hT_pos
    nlinarith
  have hlt_r : (K : ℝ) < ((K / T_scale j : ℕ) + 1 : ℝ) * (T_scale j : ℝ) := by
    exact_mod_cast hlt
  have hdiv : (K : ℝ) / (T_scale j : ℝ) < ((K / T_scale j : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hT).mpr hlt_r
  linarith

/-- Stock size `m_j = ⌈K / T_j⌉ = (K + T_j - 1) / T_j` (Section 3.2(a), p. 8, line 353). -/
def m_stock (K j : ℕ) : ℕ := (K + T_scale j - 1) / T_scale j

@[simp]
lemma m_stock_zero (K : ℕ) : m_stock K 0 = K := by
  simp [m_stock]

lemma le_m_stock_mul_T_scale (K j : ℕ) : K ≤ m_stock K j * T_scale j := by
  unfold m_stock
  have hT : 1 ≤ T_scale j := one_le_T_scale j
  have hdiv := Nat.div_add_mod (K + T_scale j - 1) (T_scale j)
  have hmod : (K + T_scale j - 1) % T_scale j < T_scale j := Nat.mod_lt _ (T_scale_pos j)
  have hKT : K + T_scale j - 1 + 1 = K + T_scale j := by omega
  have hcomm : T_scale j * ((K + T_scale j - 1) / T_scale j) =
      ((K + T_scale j - 1) / T_scale j) * T_scale j := mul_comm _ _
  omega

lemma div_le_m_stock_cast (K j : ℕ) :
    (K : ℝ) / (T_scale j : ℝ) ≤ (m_stock K j : ℝ) := by
  have hT : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr (T_scale_pos j)
  rw [div_le_iff₀ hT]
  exact_mod_cast le_m_stock_mul_T_scale K j

lemma m_stock_le_d_heavy_succ (K j : ℕ) : m_stock K j ≤ d_heavy K j + 1 := by
  unfold m_stock d_heavy
  have hT : 0 < T_scale j := T_scale_pos j
  have h1 : K + T_scale j - 1 < (K / T_scale j + 2) * T_scale j := by
    have hdiv := Nat.div_add_mod K (T_scale j)
    have hmod := Nat.mod_lt K hT
    have hsub : K + T_scale j - 1 ≤ K + T_scale j := Nat.sub_le _ _
    have hexpand : (K / T_scale j + 2) * T_scale j =
        T_scale j * (K / T_scale j) + 2 * T_scale j := by ring
    omega
  have hlt : (K + T_scale j - 1) / T_scale j < K / T_scale j + 2 :=
    (Nat.div_lt_iff_lt_mul hT).mpr h1
  omega

/-- For `K ≥ 2`, `H_levels K = ⌈log(log(2K)) / log 128⌉₊`. -/
lemma H_levels_eq_ceil {K : ℕ} (hK : 2 ≤ K) :
    H_levels K = ⌈Real.log (Real.log (2 * (K : ℝ))) / Real.log 128⌉₊ := by
  unfold H_levels
  apply max_eq_right
  have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  have hlog2K : 1 < Real.log (2 * (K : ℝ)) :=
    lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K)
  have hloglog : 0 < Real.log (Real.log (2 * (K : ℝ))) :=
    Real.log_pos hlog2K
  have hdiv : 0 < Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 :=
    div_pos hloglog log_128_pos
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv).ne'

/-- Upper bound `H_levels K ≤ 1 + log(log(2K)) / log 128 + 1` for every `K ≥ 1`
(Section 3.2(a), p. 8, line 368). -/
lemma H_levels_cast_le {K : ℕ} (hK : 1 ≤ K) :
    (H_levels K : ℝ) ≤ 1 + Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 + 1 := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · have hlog2_le_one : Real.log (2 : ℝ) ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) h2e
    have hll_nonpos : Real.log (Real.log (2 * ((1 : ℕ) : ℝ))) / Real.log 128 ≤ 0 := by
      simp only [Nat.cast_one, mul_one]
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (Real.log_pos (by norm_num)).le hlog2_le_one) log_128_pos.le
    have hceil0 : ⌈Real.log (Real.log (2 * ((1 : ℕ) : ℝ))) / Real.log 128⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr hll_nonpos
    have hH1 : H_levels 1 = 1 := by
      unfold H_levels
      rw [hceil0]
      rfl
    rw [hH1]
    simp only [Nat.cast_one, mul_one]
    have h_gt : - Real.log 128 < Real.log (Real.log 2) := by
      have h1 : - Real.log 2 < Real.log (Real.log 2) := by
        have hinv : - Real.log 2 = Real.log ((1 : ℝ) / 2) := by
          rw [one_div, Real.log_inv]
        rw [hinv]
        exact Real.log_lt_log (by norm_num) half_lt_log_two
      have h2' : Real.log (2 : ℝ) < Real.log 128 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    have hdiv_gt : - (1 : ℝ) < Real.log (Real.log 2) / Real.log 128 :=
      (lt_div_iff₀ log_128_pos).mpr (by linarith)
    linarith
  · have hK2' : 2 ≤ K := hK2
    rw [H_levels_eq_ceil hK2']
    have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2'
      linarith
    have hlog2K : 1 < Real.log (2 * (K : ℝ)) :=
      lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K)
    have hdiv_nonneg : 0 ≤ Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 :=
      div_nonneg (Real.log_pos hlog2K).le log_128_pos.le
    have hlt := Nat.ceil_lt_add_one hdiv_nonneg
    linarith

/-- Tighter bound `(H_levels K : ℝ) ≤ log(log(2K)) / log 128 + 1` for `K ≥ 2`. -/
lemma H_levels_cast_le_of_two_le {K : ℕ} (hK : 2 ≤ K) :
    (H_levels K : ℝ) ≤ Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 + 1 := by
  rw [H_levels_eq_ceil hK]
  have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  have hlog2K : 1 < Real.log (2 * (K : ℝ)) :=
    lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K)
  have hdiv_nonneg : 0 ≤ Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 :=
    div_nonneg (Real.log_pos hlog2K).le log_128_pos.le
  exact (Nat.ceil_lt_add_one hdiv_nonneg).le

/-- Lower bound `(128 : ℝ) ^ (H_levels K) ≥ log(2K)` for all `K ≥ 1`. -/
lemma log_two_mul_le_pow_H_levels {K : ℕ} (hK : 1 ≤ K) :
    Real.log (2 * (K : ℝ)) ≤ (128 : ℝ) ^ (H_levels K) := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp only [Nat.cast_one, mul_one]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (H_levels 1) :=
      one_le_pow₀ (by norm_num)
    exact le_trans hlog2 hpow
  · have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2
      linarith
    have hlog_pos : 0 < Real.log (2 * (K : ℝ)) :=
      lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K))
    have hceil : Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 ≤ (H_levels K : ℝ) := by
      unfold H_levels
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have hmul : Real.log (Real.log (2 * (K : ℝ))) ≤ (H_levels K : ℝ) * Real.log 128 :=
      (div_le_iff₀ log_128_pos).mp hceil
    calc Real.log (2 * (K : ℝ))
        = Real.exp (Real.log (Real.log (2 * (K : ℝ)))) := (Real.exp_log hlog_pos).symm
      _ ≤ Real.exp ((H_levels K : ℝ) * Real.log 128) := Real.exp_le_exp.mpr hmul
      _ = (Real.exp (Real.log 128)) ^ (H_levels K) := by
          rw [Real.exp_nat_mul]
      _ = (128 : ℝ) ^ (H_levels K) := by rw [Real.exp_log (by norm_num)]

/-- Upper bound `(128 : ℝ) ^ (H_levels K) ≤ 128 * log(2K)` for `K ≥ 2`. -/
lemma pow_H_levels_le_mul_log {K : ℕ} (hK : 2 ≤ K) :
    (128 : ℝ) ^ (H_levels K) ≤ 128 * Real.log (2 * (K : ℝ)) := by
  have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  have hlog_pos : 0 < Real.log (2 * (K : ℝ)) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K))
  have hH := H_levels_cast_le_of_two_le hK
  have hmul : (H_levels K : ℝ) * Real.log 128 ≤
      Real.log (Real.log (2 * (K : ℝ))) + Real.log 128 := by
    have h1 := mul_le_mul_of_nonneg_right hH log_128_pos.le
    rw [add_mul, div_mul_cancel₀ _ log_128_pos.ne', one_mul] at h1
    exact h1
  calc (128 : ℝ) ^ (H_levels K)
      = (Real.exp (Real.log 128)) ^ (H_levels K) := by rw [Real.exp_log (by norm_num)]
    _ = Real.exp ((H_levels K : ℝ) * Real.log 128) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log (Real.log (2 * (K : ℝ))) + Real.log 128) := Real.exp_le_exp.mpr hmul
    _ = 128 * Real.log (2 * (K : ℝ)) := by
        rw [Real.exp_add, Real.exp_log hlog_pos, Real.exp_log (by norm_num), mul_comm]

/-- Scale bound `T_scale (H_levels K) ≤ 128^5 * (log(2K))^5` for `K ≥ 2`
(Section 3.2(a), p. 8, line 368). -/
lemma T_scale_H_levels_le {K : ℕ} (hK : 2 ≤ K) :
    (T_scale (H_levels K) : ℝ) ≤ (128 : ℝ) ^ 5 * (Real.log (2 * (K : ℝ))) ^ 5 := by
  have hpow : (T_scale (H_levels K) : ℝ) = ((128 : ℝ) ^ (H_levels K)) ^ 5 := by
    unfold T_scale
    push_cast
    rw [mul_comm, pow_mul]
  rw [hpow]
  calc ((128 : ℝ) ^ (H_levels K)) ^ 5
      ≤ (128 * Real.log (2 * (K : ℝ))) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (pow_H_levels_le_mul_log hK) 5
    _ = (128 : ℝ) ^ 5 * (Real.log (2 * (K : ℝ))) ^ 5 := mul_pow _ _ 5

/-- "Why the parent can wait" (Section 3.2(a), p. 10, line 461): for every `K ≥ 1` and every dense
level `1 ≤ j ≤ H_levels K`, `500 * A_{j-1} - A_H > 500 * A_j`. -/
lemma parent_can_wait_ineq {K j : ℕ} (hK : 1 ≤ K) (hj1 : 1 ≤ j) (hjH : j ≤ H_levels K) :
    500 * A_budget K (j - 1) - A_budget K (H_levels K) > 500 * A_budget K j := by
  have hpred := A_budget_pred_eq (K := K) hj1
  have hanti : A_budget K (H_levels K) ≤ A_budget K j := A_budget_anti hjH
  have hpos : 0 < A_budget K j := A_budget_pos hK j
  rw [hpred]
  nlinarith [show (1 : ℝ) < (128 : ℝ) ^ 5 by norm_num]

/-- Step 3 pair-supply bound (Section 3.2(a), p. 9, line 404): for every `K, k, j` with
`K / 2 < k` and `1 ≤ j`, `128^5 * d_j / 2 ≤ min(k, m_{j-1})`. -/
lemma step3_pair_supply_bound {K k j : ℕ} (hk : K / 2 < k) (hj : 1 ≤ j) :
    (128 : ℝ) ^ 5 * (d_heavy K j : ℝ) / 2 ≤ ((min k (m_stock K (j - 1)) : ℕ) : ℝ) := by
  have hT_rel : T_scale j = 128 ^ 5 * T_scale (j - 1) := by
    have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
    conv_lhs => rw [← hsub, T_scale_succ]
  have hd_le : 128 ^ 5 * d_heavy K j * T_scale (j - 1) ≤ K := by
    unfold d_heavy
    have hmul : 128 ^ 5 * (K / T_scale j) * T_scale (j - 1) = (K / T_scale j) * T_scale j := by
      rw [hT_rel]; ring
    rw [hmul]
    exact Nat.div_mul_le_self K (T_scale j)
  have hT_pos : (0 : ℝ) < (T_scale (j - 1) : ℝ) := Nat.cast_pos.mpr (T_scale_pos _)
  have hT_one : (1 : ℝ) ≤ (T_scale (j - 1) : ℝ) := Nat.one_le_cast.mpr (one_le_T_scale _)
  have hd_div : (128 : ℝ) ^ 5 * (d_heavy K j : ℝ) ≤ (K : ℝ) / (T_scale (j - 1) : ℝ) := by
    rw [le_div_iff₀ hT_pos]
    exact_mod_cast hd_le
  have h_le_m : (128 : ℝ) ^ 5 * (d_heavy K j : ℝ) / 2 ≤ (m_stock K (j - 1) : ℝ) := by
    have hm := div_le_m_stock_cast K (j - 1)
    have hpos_div : 0 ≤ (K : ℝ) / (T_scale (j - 1) : ℝ) := by positivity
    linarith
  have h_le_k : (128 : ℝ) ^ 5 * (d_heavy K j : ℝ) / 2 ≤ (k : ℝ) := by
    have hk2 : K < 2 * k := by omega
    have hk2' : (K : ℝ) / 2 < (k : ℝ) := by
      have hk2_r : (K : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hdiv_le_K : (K : ℝ) / (T_scale (j - 1) : ℝ) ≤ (K : ℝ) :=
      div_le_self (Nat.cast_nonneg K) hT_one
    linarith
  rw [Nat.cast_min]
  exact le_min h_le_k h_le_m

/-- Explicit population cutoff `K_0(C_*)` for Section 3.2(a) (lines 368–376 & 457–471). -/
noncomputable def K_0_cutoff (C_star : ℝ) : ℕ :=
  max (25600 ^ 50) ((⌈2 * C_star⌉₊ + 2) ^ 10)

lemma two_le_K_0_cutoff (C_star : ℝ) : 2 ≤ K_0_cutoff C_star := by
  unfold K_0_cutoff
  exact le_trans (by norm_num : 2 ≤ 25600 ^ 50) (le_max_left _ _)

/-- Core scale bound above `25600 ^ 50`: `128 * log(2K) ≤ (1/2) * K^{1/25}`. -/
lemma mul_log_two_mul_le_rpow {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    128 * Real.log (2 * (K : ℝ)) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hK)
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have hlog := log_le_rpow_div h2K_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 50)
  have h2rpow : (2 * (K : ℝ)) ^ ((1 : ℝ) / 50) ≤ 2 * (K : ℝ) ^ ((1 : ℝ) / 50) := by
    rw [Real.mul_rpow (by norm_num) hK_pos.le]
    have h2le : (2 : ℝ) ^ ((1 : ℝ) / 50) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2le
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hK_pos.le _)
  have hlog2 : 128 * Real.log (2 * (K : ℝ)) ≤ 12800 * (K : ℝ) ^ ((1 : ℝ) / 50) := by
    calc 128 * Real.log (2 * (K : ℝ))
        ≤ 128 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50) / ((1 : ℝ) / 50)) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = 6400 * (2 * (K : ℝ)) ^ ((1 : ℝ) / 50) := by ring
      _ ≤ 6400 * (2 * (K : ℝ) ^ ((1 : ℝ) / 50)) :=
          mul_le_mul_of_nonneg_left h2rpow (by norm_num)
      _ = 12800 * (K : ℝ) ^ ((1 : ℝ) / 50) := by ring
  have hK_base : ((25600 : ℝ) ^ (50 : ℕ)) ≤ (K : ℝ) := by exact_mod_cast hK
  have h25600 : (25600 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 50) := by
    have h1 := Real.rpow_le_rpow (by positivity) hK_base (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 50)
    rw [← Real.rpow_natCast (25600 : ℝ) 50, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25600)] at h1
    norm_num at h1
    exact h1
  have hsplit : (K : ℝ) ^ ((1 : ℝ) / 25) =
      (K : ℝ) ^ ((1 : ℝ) / 50) * (K : ℝ) ^ ((1 : ℝ) / 50) := by
    rw [← Real.rpow_add hK_pos]
    norm_num
  rw [hsplit]
  have hrp_nn : 0 ≤ (K : ℝ) ^ ((1 : ℝ) / 50) := Real.rpow_nonneg hK_pos.le _
  nlinarith

/-- Above `25600 ^ 50`, `T_scale (H_levels K) ≤ (1/2) * K^{1/5}`. -/
lemma T_scale_H_levels_le_half_rpow {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    (T_scale (H_levels K) : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 5) := by
  have hK2 : 2 ≤ K := le_trans (by norm_num : 2 ≤ 25600 ^ 50) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hK2)
  have hTH := T_scale_H_levels_le hK2
  have hml := mul_log_two_mul_le_rpow hK
  have h2K_pos : 0 < Real.log (2 * (K : ℝ)) := by
    have : (4 : ℝ) ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2
      linarith
    exact lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) this))
  calc (T_scale (H_levels K) : ℝ)
      ≤ (128 : ℝ) ^ 5 * (Real.log (2 * (K : ℝ))) ^ 5 := hTH
    _ = (128 * Real.log (2 * (K : ℝ))) ^ 5 := (mul_pow _ _ 5).symm
    _ ≤ ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hml 5
    _ = (1 / 32 : ℝ) * ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ (5 : ℕ) := by rw [mul_pow]; norm_num
    _ = (1 / 32 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast ((K : ℝ) ^ ((1 : ℝ) / 25)) 5, ← Real.rpow_mul hK_pos.le]
        norm_num
    _ ≤ (1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 5) := by
        have := Real.rpow_nonneg hK_pos.le ((1 : ℝ) / 5)
        linarith

/-- Above `25600 ^ 50`, `d_H ≥ K^{4/5}` (Section 3.2(a), p. 8, line 371). -/
lemma rpow_four_fifths_le_d_heavy_H {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K (H_levels K) : ℝ) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hTH_pos : (0 : ℝ) < (T_scale (H_levels K) : ℝ) := Nat.cast_pos.mpr (T_scale_pos _)
  have hTH := T_scale_H_levels_le_half_rpow hK
  have hsplit : (K : ℝ) = (K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hK_pos]
    norm_num
  have hmul : 2 * (K : ℝ) ^ ((4 : ℝ) / 5) * (T_scale (H_levels K) : ℝ) ≤ (K : ℝ) := by
    calc 2 * (K : ℝ) ^ ((4 : ℝ) / 5) * (T_scale (H_levels K) : ℝ)
        ≤ 2 * (K : ℝ) ^ ((4 : ℝ) / 5) * ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hTH (by positivity)
      _ = (K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 5) := by ring
      _ = (K : ℝ) := hsplit.symm
  have hdiv : 2 * (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (K : ℝ) / (T_scale (H_levels K) : ℝ) :=
    (le_div_iff₀ hTH_pos).mpr hmul
  have hone : (1 : ℝ) ≤ (K : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.one_le_rpow hK1 (by norm_num)
  have hsub := sub_one_lt_d_heavy_cast K (H_levels K)
  linarith

/-- Above `25600 ^ 50`, the trial-tree call count `(1 + 2 * 128^3)^{H + 1}` is at most `K / 2`
(Section 3.2(a), p. 10, lines 468–469). -/
lemma trial_tree_calls_le_half_K {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    ((1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1)) ≤ (K : ℝ) / 2 := by
  have hK2 : 2 ≤ K := le_trans (by norm_num : 2 ≤ 25600 ^ 50) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hK2)
  have hbase : (1 + 2 * 128 ^ 3 : ℝ) ≤ (128 : ℝ) ^ 4 := by norm_num
  have h1 : (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) ≤
      (128 : ℝ) ^ 4 * ((128 : ℝ) ^ (H_levels K)) ^ 4 := by
    calc (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1)
        ≤ ((128 : ℝ) ^ 4) ^ (H_levels K + 1) :=
          pow_le_pow_left₀ (by norm_num) hbase _
      _ = (128 : ℝ) ^ 4 * ((128 : ℝ) ^ (H_levels K)) ^ 4 := by
          rw [pow_succ, mul_comm ((128 : ℝ) ^ 4), ← pow_mul, ← pow_mul, mul_comm 4]
  have h2 : ((128 : ℝ) ^ (H_levels K)) ^ 4 ≤
      ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 4 := by
    exact pow_le_pow_left₀ (by positivity)
      (le_trans (pow_H_levels_le_mul_log hK2) (mul_log_two_mul_le_rpow hK)) 4
  have h3 : (128 : ℝ) ^ 4 * ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 4 =
      ((128 : ℝ) ^ 4 / 16) * (K : ℝ) ^ ((4 : ℝ) / 25) := by
    rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ ((1 : ℝ) / 25)) 4, ← Real.rpow_mul hK_pos.le]
    norm_num
    ring
  have hK_base : ((25600 : ℝ) ^ (50 : ℕ)) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_21 : 2 * ((128 : ℝ) ^ 4 / 16) ≤ (K : ℝ) ^ ((21 : ℝ) / 25) := by
    have hr := Real.rpow_le_rpow (by positivity) hK_base (by norm_num : (0 : ℝ) ≤ (21 : ℝ) / 25)
    rw [← Real.rpow_natCast (25600 : ℝ) 50, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25600)] at hr
    have hnum : (2 : ℝ) * ((128 : ℝ) ^ 4 / 16) ≤ (25600 : ℝ) ^ ((50 : ℝ) * ((21 : ℝ) / 25)) := by
      have : (50 : ℝ) * ((21 : ℝ) / 25) = ((42 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      norm_num
    exact le_trans hnum hr
  have hsplit : (K : ℝ) = (K : ℝ) ^ ((21 : ℝ) / 25) * (K : ℝ) ^ ((4 : ℝ) / 25) := by
    rw [← Real.rpow_add hK_pos]
    norm_num
  have h4 : ((128 : ℝ) ^ 4 / 16) * (K : ℝ) ^ ((4 : ℝ) / 25) ≤ (K : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_right hK_21 (Real.rpow_nonneg hK_pos.le ((4 : ℝ) / 25))
    rw [← hsplit] at hm
    linarith
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) (h3.symm ▸ h4))

lemma H_levels_succ_lt_of_cutoff {K k : ℕ} (hK : 25600 ^ 50 ≤ K) (hk : K / 2 < k) :
    H_levels K + 1 < k := by
  have hcalls_half := trial_tree_calls_le_half_K hK
  have hnat_lt : H_levels K + 1 ≤ 2 ^ (H_levels K + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_le : (2 : ℝ) ^ (H_levels K + 1) ≤ (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hk_gt : (K : ℝ) / 2 < (k : ℝ) := by
    have h2 : K < 2 * k := by omega
    have h2' : (K : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h2
    linarith
  have hcast_lt : ((H_levels K + 1 : ℕ) : ℝ) < (k : ℝ) := by
    have hnat_r : ((H_levels K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (H_levels K + 1) := by
      exact_mod_cast hnat_lt
    exact lt_of_le_of_lt (le_trans hnat_r (le_trans hpow_le hcalls_half)) hk_gt
  exact_mod_cast hcast_lt

/-- Master Section 3.2(a) population cutoff theorem: for any `C_star > 0`, the explicit cutoff
`K_0 = K_0_cutoff C_star ≥ 2` ensures all seven scale, certificate, parent-waiting, pair-supply,
depth-vs-population, and trial-tree call bounds simultaneously for all `K ≥ K_0`,
`K / 2 < k ≤ K`, and `1 ≤ j ≤ H_levels K` (Section 3.2(a), pp. 8–10, lines 368–376 & 457–471). -/
theorem exists_population_cutoff_scale_bounds (C_star : ℝ) (_hC : 0 < C_star) :
    ∃ K_0 : ℕ, 2 ≤ K_0 ∧
      ∀ ⦃K k j : ℕ⦄, K_0 ≤ K → K / 2 < k → k ≤ K → 1 ≤ j → j ≤ H_levels K →
        (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K (H_levels K) : ℝ) ∧
        (K : ℝ) / (d_heavy K j : ℝ) ≤ (d_heavy K j : ℝ) / 10000 ∧
        C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2) ≤
          (K : ℝ) ^ (- (1 : ℝ) / 2) ∧
        500 * A_budget K (j - 1) - A_budget K (H_levels K) > 500 * A_budget K j ∧
        (128 : ℝ) ^ 5 * (d_heavy K j : ℝ) / 2 ≤ ((min k (m_stock K (j - 1)) : ℕ) : ℝ) ∧
        H_levels K + 1 < k ∧
        (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) ≤ (2 * (K : ℝ)) ^ 2 := by
  refine ⟨K_0_cutoff C_star, two_le_K_0_cutoff C_star, ?_⟩
  intro K k j hK hk1 _hk2 hj1 hjH
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK
  have hK_C : (⌈2 * C_star⌉₊ + 2) ^ 10 ≤ K := le_trans (le_max_right _ _) hK
  have hK1_nat : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK_num
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hdH : (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K (H_levels K) : ℝ) :=
    rpow_four_fifths_le_d_heavy_H hK_num
  have hdj : (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K j : ℝ) :=
    le_trans hdH (Nat.cast_le.mpr (d_heavy_anti hjH))
  have hdj_pos : (0 : ℝ) < (d_heavy K j : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) hdj
  have hdj_sq : (K : ℝ) ^ ((8 : ℝ) / 5) ≤ (d_heavy K j : ℝ) ^ 2 := by
    calc (K : ℝ) ^ ((8 : ℝ) / 5)
        = ((K : ℝ) ^ ((4 : ℝ) / 5)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
      _ ≤ (d_heavy K j : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hdj 2
  have hineq2 : (K : ℝ) / (d_heavy K j : ℝ) ≤ (d_heavy K j : ℝ) / 10000 := by
    have hK35 : (10000 : ℝ) ≤ (K : ℝ) ^ ((3 : ℝ) / 5) := by
      have hbase : ((25600 : ℝ) ^ (50 : ℕ)) ≤ (K : ℝ) := by exact_mod_cast hK_num
      have hr := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)
      rw [← Real.rpow_natCast (25600 : ℝ) 50, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25600)] at hr
      have hnum : (10000 : ℝ) ≤ (25600 : ℝ) ^ ((50 : ℝ) * ((3 : ℝ) / 5)) := by
        have : (50 : ℝ) * ((3 : ℝ) / 5) = ((30 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]; norm_num
      exact le_trans hnum hr
    have h10000K : 10000 * (K : ℝ) ≤ (d_heavy K j : ℝ) ^ 2 := by
      calc 10000 * (K : ℝ)
          ≤ (K : ℝ) ^ ((3 : ℝ) / 5) * (K : ℝ) := mul_le_mul_of_nonneg_right hK35 hK_pos.le
        _ = (K : ℝ) ^ ((3 : ℝ) / 5) * (K : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (K : ℝ) ^ ((8 : ℝ) / 5) := by rw [← Real.rpow_add hK_pos]; norm_num
        _ ≤ (d_heavy K j : ℝ) ^ 2 := hdj_sq
    rw [div_le_div_iff₀ hdj_pos (by norm_num : (0 : ℝ) < 10000)]
    linarith
  have hineq3 : C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2) ≤
      (K : ℝ) ^ (- (1 : ℝ) / 2) := by
    have hK10 : 2 * C_star ≤ (K : ℝ) ^ ((1 : ℝ) / 10) := by
      have hbase : (((⌈2 * C_star⌉₊ + 2 : ℕ) : ℝ) ^ (10 : ℕ)) ≤ (K : ℝ) := by
        exact_mod_cast hK_C
      have hr := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
      rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      have hceil : 2 * C_star ≤ (⌈2 * C_star⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have hterm1 : C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hdecomp : (K : ℝ) ^ ((8 : ℝ) / 5) =
          (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
        symm
        calc (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2)
            = (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Real.rpow_one]
          _ = (K : ℝ) ^ ((8 : ℝ) / 5) := by
                rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
                norm_num
      have hprod : 2 * C_star * (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 2) ≤ (d_heavy K j : ℝ) ^ 2 := by
        calc 2 * C_star * (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 2)
            = (K : ℝ) * (2 * C_star) * (K : ℝ) ^ ((1 : ℝ) / 2) := by ring
          _ ≤ (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK_pos.le _)
              exact mul_le_mul_of_nonneg_left hK10 hK_pos.le
          _ = (K : ℝ) ^ ((8 : ℝ) / 5) := hdecomp.symm
          _ ≤ (d_heavy K j : ℝ) ^ 2 := hdj_sq
      have hrp_pos : 0 < (K : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
      rw [div_le_div_iff₀ (sq_pos_of_pos hdj_pos) hrp_pos]
      linarith
    have hterm2 : 1 / (2 * (K : ℝ) ^ 2) ≤ (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hrp_pos : 0 < (K : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
      have hrp_le_sq : (K : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (1 : ℝ) / 2 ≤ 2)
        simpa using this
      rw [div_le_div_iff₀ (by positivity) hrp_pos]
      linarith
    have hneg : (1 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) = (K : ℝ) ^ (- (1 : ℝ) / 2) := by
      rw [one_div, neg_div, Real.rpow_neg hK_pos.le]
    calc C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2)
        ≤ (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) + (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) :=
          add_le_add hterm1 hterm2
      _ = (1 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ = (K : ℝ) ^ (- (1 : ℝ) / 2) := hneg
  have hcalls_half : (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) ≤ (K : ℝ) / 2 :=
    trial_tree_calls_le_half_K hK_num
  have hcalls_sq : (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) ≤ (2 * (K : ℝ)) ^ 2 := by
    have hK_sq : (K : ℝ) / 2 ≤ (2 * (K : ℝ)) ^ 2 := by nlinarith
    exact le_trans hcalls_half hK_sq
  exact ⟨hdH, hineq2, hineq3, parent_can_wait_ineq hK1_nat hj1 hjH,
    step3_pair_supply_bound hk1 hj1, H_levels_succ_lt_of_cutoff hK_num hk1, hcalls_sq⟩

/-! ## Part 2: Appendix H & Lemma 3.4.1 (`res:3.4.1`, Block Order `B_*`, Older Audiences, Local Cost) -/

/-- Joint block count `B_* = ∏_{a=1}^H (2 + c * ⌊K / max(1, d_a)⌋)` of private/public partitions
across dense levels (Appendix H.1, p. 65, line 3181). -/
noncomputable def B_star (K : ℕ) (c : ℕ) : ℕ :=
  ∏ a ∈ Finset.Icc 1 (H_levels K), (2 + c * (K / max 1 (d_heavy K a)))

lemma one_le_B_star (K c : ℕ) : 1 ≤ B_star K c := by
  unfold B_star
  exact Finset.one_le_prod fun _ _ => by omega

lemma B_star_pos (K c : ℕ) : 0 < B_star K c :=
  one_le_B_star K c

private lemma div_div_le_two_mul {K T : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ K / T) :
    K / (K / T) ≤ 2 * T := by
  have hlt : K < (2 * T) * (K / T) := by
    have hdiv := Nat.div_add_mod K T
    have hmod : K % T < T := Nat.mod_lt K (lt_of_lt_of_le Nat.zero_lt_one hT)
    nlinarith
  have hlt_div : K / (K / T) < 2 * T :=
    (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le Nat.zero_lt_one hd)).mpr hlt
  omega

/-- Above `25600 ^ 50`, `B_star K c ≤ ((2 + 2 * c) * T_scale (H_levels K)) ^ (H_levels K)`. -/
lemma B_star_le_pow {K : ℕ} (c : ℕ) (hK : 25600 ^ 50 ≤ K) :
    B_star K c ≤ ((2 + 2 * c) * T_scale (H_levels K)) ^ (H_levels K) := by
  unfold B_star
  have hdH_r : (1 : ℝ) ≤ (d_heavy K (H_levels K) : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK
      exact_mod_cast this
    exact le_trans (Real.one_le_rpow hK1 (by norm_num)) (rpow_four_fifths_le_d_heavy_H hK)
  have hdH : 1 ≤ d_heavy K (H_levels K) := by exact_mod_cast hdH_r
  have hcard : (Finset.Icc 1 (H_levels K)).card = H_levels K := by simp
  calc ∏ a ∈ Finset.Icc 1 (H_levels K), (2 + c * (K / max 1 (d_heavy K a)))
      ≤ ∏ _a ∈ Finset.Icc 1 (H_levels K), ((2 + 2 * c) * T_scale (H_levels K)) := by
        refine Finset.prod_le_prod fun a ha => ?_
        have haH : a ≤ H_levels K := (Finset.mem_Icc.mp ha).2
        have hda : 1 ≤ d_heavy K a := le_trans hdH (d_heavy_anti haH)
        have hmax : max 1 (d_heavy K a) = d_heavy K a := max_eq_right hda
        rw [hmax]
        have hquot : K / d_heavy K a ≤ 2 * T_scale a :=
          div_div_le_two_mul (one_le_T_scale a) hda
        have hTa : T_scale a ≤ T_scale (H_levels K) := T_scale_mono haH
        have hTH1 : 1 ≤ T_scale (H_levels K) := one_le_T_scale _
        nlinarith
    _ = ((2 + 2 * c) * T_scale (H_levels K)) ^ (H_levels K) := by
        rw [Finset.prod_const, hcard]

/-- Subpolynomial $K^{o(1)}$ bound on `B_* * (H + 1)^r * (1 + log K)^r`: for every fixed `c, r : ℕ`
and every `ε > 0`, there exists an explicit `K_1 ≥ 2` such that for all `K ≥ K_1`,
`B_star K c * (H_levels K + 1)^r * (1 + log K)^r ≤ K^ε` (Appendix H.2, p. 68, line 3304). -/
theorem B_star_poly_le_rpow (c r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_1 : ℕ, 2 ≤ K_1 ∧ ∀ ⦃K : ℕ⦄, K_1 ≤ K →
      (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r * (1 + Real.log (K : ℝ)) ^ r ≤
        (K : ℝ) ^ ε := by
  set M_const : ℝ := ((2 + 2 * c : ℕ) : ℝ) * (128 : ℝ) ^ 5
  have hM_ge_one : (1 : ℝ) ≤ M_const := by
    dsimp [M_const]
    have : (2 : ℝ) ≤ ((2 + 2 * c : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 + 2 * c)
    nlinarith
  set C_tot : ℝ :=
    5 * (Real.log M_const + 20) + (r : ℝ) * (Real.log 6 + 4) + (r : ℝ) * (Real.log 2 + 4) + 1
  have hC_pos : 0 < C_tot := by
    have hlogM : 0 ≤ Real.log M_const := Real.log_nonneg hM_ge_one
    have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [C_tot]
    positivity
  set K_1 : ℕ := max (25600 ^ 50) ⌈Real.exp ((2 * C_tot / ε) ^ 2)⌉₊
  refine ⟨K_1, le_trans (by norm_num : 2 ≤ 25600 ^ 50) (le_max_left _ _), ?_⟩
  intro K hK
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK
  have hK_exp : Real.exp ((2 * C_tot / ε) ^ 2) ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hK))
  have hK2 : 2 ≤ K := le_trans (by norm_num : 2 ≤ 25600 ^ 50) hK_num
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hK2)
  set u : ℝ := Real.log (2 * (K : ℝ))
  have hu_gt_one : 1 < u := by
    dsimp [u]
    have : (4 : ℝ) ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2
      linarith
    exact lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) this)
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt_one
  have hlogu_le : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
    have h := log_le_rpow_div hu_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    linarith
  have hu14_ge_one : 1 ≤ u ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hu_gt_one.le (by norm_num)
  have hu14_le_12 : u ^ ((1 : ℝ) / 4) ≤ u ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hu_gt_one.le (by norm_num)
  have hH_le : (H_levels K : ℝ) ≤ 5 * u ^ ((1 : ℝ) / 4) := by
    have h1 := H_levels_cast_le_of_two_le hK2
    have hdiv_le : Real.log u / Real.log 128 ≤ Real.log u :=
      div_le_self (Real.log_pos hu_gt_one).le one_lt_log_128.le
    dsimp [u] at hdiv_le hlogu_le hu14_ge_one ⊢
    linarith
  have hlogB : Real.log (B_star K c : ℝ) ≤ 5 * (Real.log M_const + 20) * u ^ ((1 : ℝ) / 2) := by
    have hB_pow : (B_star K c : ℝ) ≤ (M_const * u ^ (5 : ℕ)) ^ (H_levels K) := by
      have hB1 : (B_star K c : ℝ) ≤
          (((2 + 2 * c : ℕ) : ℝ) * (T_scale (H_levels K) : ℝ)) ^ (H_levels K) := by
        exact_mod_cast B_star_le_pow c hK_num
      have hB2 : ((2 + 2 * c : ℕ) : ℝ) * (T_scale (H_levels K) : ℝ) ≤ M_const * u ^ (5 : ℕ) := by
        dsimp [M_const, u]
        have hTH := T_scale_H_levels_le hK2
        calc ((2 + 2 * c : ℕ) : ℝ) * (T_scale (H_levels K) : ℝ)
            ≤ ((2 + 2 * c : ℕ) : ℝ) * ((128 : ℝ) ^ 5 * (Real.log (2 * (K : ℝ))) ^ 5) :=
              mul_le_mul_of_nonneg_left hTH (Nat.cast_nonneg _)
          _ = ((2 + 2 * c : ℕ) : ℝ) * (128 : ℝ) ^ 5 * (Real.log (2 * (K : ℝ))) ^ 5 := by ring
      exact le_trans hB1 (pow_le_pow_left₀ (by positivity) hB2 _)
    have hB_pos : (0 : ℝ) < (B_star K c : ℝ) := Nat.cast_pos.mpr (B_star_pos K c)
    have hlog_step : Real.log (B_star K c : ℝ) ≤
        (H_levels K : ℝ) * (Real.log M_const + 5 * Real.log u) := by
      calc Real.log (B_star K c : ℝ)
          ≤ Real.log ((M_const * u ^ (5 : ℕ)) ^ (H_levels K)) :=
            Real.log_le_log hB_pos hB_pow
        _ = (H_levels K : ℝ) * Real.log (M_const * u ^ (5 : ℕ)) := Real.log_pow _ _
        _ = (H_levels K : ℝ) * (Real.log M_const + 5 * Real.log u) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hfac2 : Real.log M_const + 5 * Real.log u ≤
        (Real.log M_const + 20) * u ^ ((1 : ℝ) / 4) := by
      have hlogM_nn : 0 ≤ Real.log M_const := Real.log_nonneg hM_ge_one
      nlinarith
    have hprod_u : u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) = u ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    calc Real.log (B_star K c : ℝ)
        ≤ (H_levels K : ℝ) * (Real.log M_const + 5 * Real.log u) := hlog_step
      _ ≤ (5 * u ^ ((1 : ℝ) / 4)) * ((Real.log M_const + 20) * u ^ ((1 : ℝ) / 4)) := by
          refine mul_le_mul hH_le hfac2 ?_ (by positivity)
          have : 0 ≤ Real.log M_const := Real.log_nonneg hM_ge_one
          have : 0 ≤ Real.log u := (Real.log_pos hu_gt_one).le
          positivity
      _ = 5 * (Real.log M_const + 20) * (u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4)) := by ring
      _ = 5 * (Real.log M_const + 20) * u ^ ((1 : ℝ) / 2) := by rw [hprod_u]
  have hlogH : Real.log (((H_levels K + 1 : ℕ) : ℝ) ^ r) ≤
      (r : ℝ) * (Real.log 6 + 4) * u ^ ((1 : ℝ) / 2) := by
    rw [Real.log_pow]
    have hH1_le : ((H_levels K + 1 : ℕ) : ℝ) ≤ 6 * u := by
      have hu14_le_u : u ^ ((1 : ℝ) / 4) ≤ u := by
        simpa using Real.rpow_le_rpow_of_exponent_le hu_gt_one.le (by norm_num : (1 : ℝ) / 4 ≤ 1)
      push_cast
      linarith
    have hlogH1 : Real.log ((H_levels K + 1 : ℕ) : ℝ) ≤ (Real.log 6 + 4) * u ^ ((1 : ℝ) / 2) := by
      calc Real.log ((H_levels K + 1 : ℕ) : ℝ)
          ≤ Real.log (6 * u) := Real.log_le_log (by positivity) hH1_le
        _ = Real.log 6 + Real.log u := Real.log_mul (by norm_num) hu_pos.ne'
        _ ≤ Real.log 6 + 4 * u ^ ((1 : ℝ) / 4) := by linarith
        _ ≤ (Real.log 6 + 4) * u ^ ((1 : ℝ) / 4) := by
            have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
            nlinarith
        _ ≤ (Real.log 6 + 4) * u ^ ((1 : ℝ) / 2) := by
            have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
            exact mul_le_mul_of_nonneg_left hu14_le_12 (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogH1 (Nat.cast_nonneg r)
  have hlogL : Real.log ((1 + Real.log (K : ℝ)) ^ r) ≤
      (r : ℝ) * (Real.log 2 + 4) * u ^ ((1 : ℝ) / 2) := by
    rw [Real.log_pow]
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hK2))
    have h1logK_le : 1 + Real.log (K : ℝ) ≤ 2 * u := by
      have hle : Real.log (K : ℝ) ≤ u :=
        Real.log_le_log hK_pos (by linarith)
      linarith
    have hlog1 : Real.log (1 + Real.log (K : ℝ)) ≤ (Real.log 2 + 4) * u ^ ((1 : ℝ) / 2) := by
      calc Real.log (1 + Real.log (K : ℝ))
          ≤ Real.log (2 * u) := Real.log_le_log (by positivity) h1logK_le
        _ = Real.log 2 + Real.log u := Real.log_mul (by norm_num) hu_pos.ne'
        _ ≤ Real.log 2 + 4 * u ^ ((1 : ℝ) / 4) := by linarith
        _ ≤ (Real.log 2 + 4) * u ^ ((1 : ℝ) / 4) := by
            have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith
        _ ≤ (Real.log 2 + 4) * u ^ ((1 : ℝ) / 2) := by
            have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            exact mul_le_mul_of_nonneg_left hu14_le_12 (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg r)
  have hu_ge_sq : (2 * C_tot / ε) ^ 2 ≤ u := by
    have h2K_exp : Real.exp ((2 * C_tot / ε) ^ 2) ≤ 2 * (K : ℝ) := by linarith
    have := Real.log_le_log (Real.exp_pos _) h2K_exp
    rwa [Real.log_exp] at this
  have hu12_ge : 2 * C_tot / ε ≤ u ^ ((1 : ℝ) / 2) := by
    have hr := Real.rpow_le_rpow (sq_nonneg _) hu_ge_sq (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    have hpos_div : 0 ≤ 2 * C_tot / ε := by positivity
    rw [← Real.rpow_natCast (2 * C_tot / ε) 2, ← Real.rpow_mul hpos_div] at hr
    norm_num at hr
    exact hr
  have hCu_le : C_tot * u ^ ((1 : ℝ) / 2) ≤ (ε / 2) * u := by
    have hsplit_u : u = u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have h1 : C_tot ≤ (ε / 2) * u ^ ((1 : ℝ) / 2) := by
      have hm := (div_le_iff₀ hε).mp hu12_ge
      linarith
    calc C_tot * u ^ ((1 : ℝ) / 2)
        ≤ ((ε / 2) * u ^ ((1 : ℝ) / 2)) * u ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le _)
      _ = (ε / 2) * (u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)) := by ring
      _ = (ε / 2) * u := by rw [← hsplit_u]
  have hu_le_2logK : u ≤ 2 * Real.log (K : ℝ) := by
    have h2K_sq : 2 * (K : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2
      nlinarith
    calc u = Real.log (2 * (K : ℝ)) := rfl
      _ ≤ Real.log ((K : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by positivity) h2K_sq
      _ = 2 * Real.log (K : ℝ) := by rw [Real.log_pow]; norm_num
  set LHS : ℝ :=
    (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r * (1 + Real.log (K : ℝ)) ^ r
  have hLHS_pos : 0 < LHS := by
    dsimp [LHS]
    have hB_pos : (0 : ℝ) < (B_star K c : ℝ) := Nat.cast_pos.mpr (B_star_pos K c)
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hK2))
    positivity
  have hlog_LHS : Real.log LHS ≤ Real.log ((K : ℝ) ^ ε) := by
    have hsum : Real.log LHS =
        Real.log (B_star K c : ℝ) + Real.log (((H_levels K + 1 : ℕ) : ℝ) ^ r) +
          Real.log ((1 + Real.log (K : ℝ)) ^ r) := by
      dsimp [LHS]
      have hB_pos : (0 : ℝ) < (B_star K c : ℝ) := Nat.cast_pos.mpr (B_star_pos K c)
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hK2))
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul hB_pos.ne' (by positivity)]
    rw [hsum, Real.log_rpow hK_pos]
    have hu12_pos : 0 < u ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hu_pos _
    have hadd_le : Real.log (B_star K c : ℝ) + Real.log (((H_levels K + 1 : ℕ) : ℝ) ^ r) +
        Real.log ((1 + Real.log (K : ℝ)) ^ r) ≤ C_tot * u ^ ((1 : ℝ) / 2) := by
      dsimp [C_tot]
      nlinarith
    calc Real.log (B_star K c : ℝ) + Real.log (((H_levels K + 1 : ℕ) : ℝ) ^ r) +
          Real.log ((1 + Real.log (K : ℝ)) ^ r)
        ≤ C_tot * u ^ ((1 : ℝ) / 2) := hadd_le
      _ ≤ (ε / 2) * u := hCu_le
      _ ≤ (ε / 2) * (2 * Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hu_le_2logK (by positivity)
      _ = ε * Real.log (K : ℝ) := by ring
  rw [← Real.exp_log hLHS_pos, ← Real.exp_log (Real.rpow_pos_of_pos hK_pos ε)]
  exact Real.exp_le_exp.mpr hlog_LHS

/-- The block-transition and scalar-search cost `K * B_* * (H + 1)^r * (1 + log K)^r` fits inside
even the smallest incidence budget `A_H = A_budget K (H_levels K)` for all sufficiently large `K`
(Appendix H.2, p. 68, lines 3304–3306). -/
theorem B_star_poly_mul_K_le_A_budget_H (c r : ℕ) :
    ∃ K_1 : ℕ, 2 ≤ K_1 ∧ ∀ ⦃K : ℕ⦄, K_1 ≤ K →
      (K : ℝ) * (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r * (1 + Real.log (K : ℝ)) ^ r ≤
        A_budget K (H_levels K) := by
  obtain ⟨K_sub, hK_sub2, hsub⟩ := B_star_poly_le_rpow c r (by norm_num : (0 : ℝ) < (4 : ℝ) / 5)
  refine ⟨max (25600 ^ 50) K_sub, le_trans hK_sub2 (le_max_right _ _), ?_⟩
  intro K hK
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK
  have hK_s : K_sub ≤ K := le_trans (le_max_right _ _) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num)
    (le_trans hK_sub2 hK_s))
  have hTH : (T_scale (H_levels K) : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 := T_scale_H_levels_le_half_rpow hK_num
    have hrp := Real.rpow_nonneg hK_pos.le ((1 : ℝ) / 5)
    linarith
  have hAH : (K : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 5) ≤ A_budget K (H_levels K) := by
    unfold A_budget
    have hTH_pos : (0 : ℝ) < (T_scale (H_levels K) : ℝ) := Nat.cast_pos.mpr (T_scale_pos _)
    rw [le_div_iff₀ hTH_pos]
    calc (K : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 5) * (T_scale (H_levels K) : ℝ)
        ≤ (K : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hTH (by positivity)
      _ = (K : ℝ) * ((K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 5)) := by ring
      _ = (K : ℝ) * (K : ℝ) := by
          rw [← Real.rpow_add hK_pos]
          norm_num
      _ = (K : ℝ) ^ 2 := (sq (K : ℝ)).symm
  have hB := hsub hK_s
  calc (K : ℝ) * (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r * (1 + Real.log (K : ℝ)) ^ r
      = (K : ℝ) * ((B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r *
          (1 + Real.log (K : ℝ)) ^ r) := by ring
    _ ≤ (K : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 5) := mul_le_mul_of_nonneg_left hB hK_pos.le
    _ ≤ A_budget K (H_levels K) := hAH

/-! ### Section H.2: Older Audience Degree Bound & Lemma 3.4.1 (`res:3.4.1`) -/

section OlderAudiences

variable {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]

/-- One-step audience degree comparison on any title subset `S`: losing `(G₁.edges \ G₂.edges).card`
edges between `G₁` and `G₂` reduces the degree sum on `S` by at most `(G₁.edges \ G₂.edges).card`
(Appendix H.2, p. 67, line 3247). -/
lemma sum_titleDeg_le_add_sdiff_card (G₁ G₂ : BipOpenGraph Buyer Title) (S : Finset Title) :
    ∑ l ∈ S, G₁.titleDeg l ≤ ∑ l ∈ S, G₂.titleDeg l + (G₁.edges \ G₂.edges).card := by
  have hpt : ∀ l ∈ S, G₁.titleDeg l ≤ G₂.titleDeg l + (G₁.readers l \ G₂.readers l).card := by
    intro l _hl
    unfold BipOpenGraph.titleDeg
    have hsub : G₁.readers l ⊆ G₂.readers l ∪ (G₁.readers l \ G₂.readers l) := by
      intro i hi
      by_cases h2 : i ∈ G₂.readers l
      · exact Finset.mem_union_left _ h2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h2⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hsum1 : ∑ l ∈ S, G₁.titleDeg l ≤
      ∑ l ∈ S, G₂.titleDeg l + ∑ l ∈ S, (G₁.readers l \ G₂.readers l).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hsum_sdiff : ∑ l ∈ S, (G₁.readers l \ G₂.readers l).card ≤ (G₁.edges \ G₂.edges).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => (p.snd, p.fst)) ?_ ?_
    · rintro ⟨l, i⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have hsdiff := Finset.mem_sdiff.mp hp'.2
      exact Finset.mem_sdiff.mpr
        ⟨BipOpenGraph.mem_readers.mp hsdiff.1, fun h2 => hsdiff.2 (BipOpenGraph.mem_readers.mpr h2)⟩
    · rintro ⟨l₁, i₁⟩ _ ⟨l₂, i₂⟩ _ heq
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
      rfl
  exact le_trans hsum1 (Nat.add_le_add_left hsum_sdiff _)

/-- Multi-step telescoping degree bound across consecutive frozen entrance graphs `G_a, ..., G_b`
(`a ≤ b`). -/
lemma sum_titleDeg_le_add_sum_sdiff (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ l ∈ S, (G a).titleDeg l ≤
      ∑ l ∈ S, (G b).titleDeg l + ∑ t ∈ Finset.Ico a b, ((G t).edges \ (G (t + 1)).edges).card := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hka ih =>
      rw [Finset.sum_Ico_succ_top hka]
      have hstep := sum_titleDeg_le_add_sdiff_card (G k) (G (k + 1)) S
      omega

/-- **Older Audience Degree Bound (Appendix H.2, p. 67, Eq. on line 3250)**:
If each parent `G_t` (`1 ≤ t < j - 1`) launches its child while having lost at most `A_H` edges
from `G_t`, then for every enclosing depth `1 ≤ a ≤ j - 1` and any set `S` of visible titles:
`∑_{l ∈ S} deg_{G_a}(l) ≤ ∑_{l ∈ S} deg_{G_{j-1}}(l) + (j - 1 - a) * A_H`. -/
theorem older_audience_degree_bound
    (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title) {K j a : ℕ}
    (_ha1 : 1 ≤ a) (haj : a ≤ j - 1)
    (hloss : ∀ t ∈ Finset.Ico a (j - 1),
      (((G t).edges \ (G (t + 1)).edges).card : ℝ) ≤ A_budget K (H_levels K)) :
    (∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
      (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) +
        ((j - 1 - a : ℕ) : ℝ) * A_budget K (H_levels K) := by
  have hnat := sum_titleDeg_le_add_sum_sdiff G S haj
  have hcast : (∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
      (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) +
        ∑ t ∈ Finset.Ico a (j - 1), (((G t).edges \ (G (t + 1)).edges).card : ℝ) := by
    exact_mod_cast hnat
  have hsum_loss :
      ∑ t ∈ Finset.Ico a (j - 1), (((G t).edges \ (G (t + 1)).edges).card : ℝ) ≤
        ((j - 1 - a : ℕ) : ℝ) * A_budget K (H_levels K) := by
    calc ∑ t ∈ Finset.Ico a (j - 1), (((G t).edges \ (G (t + 1)).edges).card : ℝ)
        ≤ ∑ _t ∈ Finset.Ico a (j - 1), A_budget K (H_levels K) :=
          Finset.sum_le_sum hloss
      _ = ((Finset.Ico a (j - 1)).card : ℝ) * A_budget K (H_levels K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((j - 1 - a : ℕ) : ℝ) * A_budget K (H_levels K) := by
          rw [Nat.card_Ico]
  linarith

/-- Discrete `< ⌈A_H⌉₊` variant of `older_audience_degree_bound`. -/
lemma older_audience_degree_bound_of_lt_ceil
    (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title) {K j a : ℕ}
    (ha1 : 1 ≤ a) (haj : a ≤ j - 1)
    (hloss : ∀ t ∈ Finset.Ico 1 (j - 1),
      ((G t).edges \ (G (t + 1)).edges).card < ⌈A_budget K (H_levels K)⌉₊) :
    (∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
      (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) +
        ((j - 1 - a : ℕ) : ℝ) * A_budget K (H_levels K) := by
  refine older_audience_degree_bound G S ha1 haj ?_
  intro t ht
  have ht' : t ∈ Finset.Ico 1 (j - 1) := by
    simp only [Finset.mem_Ico] at ht ⊢
    exact ⟨le_trans ha1 ht.1, ht.2⟩
  exact (Nat.lt_ceil.mp (hloss t ht')).le

/-- Relaxed `≤ ⌈A_H⌉₊` variant of the older-audience degree bound. -/
lemma older_audience_degree_bound_of_le_ceil
    (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title) {K j a : ℕ}
    (_ha1 : 1 ≤ a) (haj : a ≤ j - 1)
    (hloss : ∀ t ∈ Finset.Ico a (j - 1),
      ((G t).edges \ (G (t + 1)).edges).card ≤ ⌈A_budget K (H_levels K)⌉₊) :
    (∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
      (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) +
        ((j - 1 - a : ℕ) : ℝ) * (⌈A_budget K (H_levels K)⌉₊ : ℝ) := by
  have hnat := sum_titleDeg_le_add_sum_sdiff G S haj
  have hsum : ∑ t ∈ Finset.Ico a (j - 1), ((G t).edges \ (G (t + 1)).edges).card ≤
      (j - 1 - a) * ⌈A_budget K (H_levels K)⌉₊ := by
    calc ∑ t ∈ Finset.Ico a (j - 1), ((G t).edges \ (G (t + 1)).edges).card
        ≤ ∑ _t ∈ Finset.Ico a (j - 1), ⌈A_budget K (H_levels K)⌉₊ := Finset.sum_le_sum hloss
      _ = (j - 1 - a) * ⌈A_budget K (H_levels K)⌉₊ := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  exact_mod_cast le_trans hnat (Nat.add_le_add_left hsum _)

/-- **Summed Older Audience Degree Bound (Appendix H.2, p. 67, lines 3250–3257)**:
Summing `∑_{l ∈ S} deg_{G_a}(l)` over all enclosing depths `1 ≤ a ≤ j - 1` (`1 ≤ j ≤ H + 1`)
where `∑_{l ∈ S} deg_{G_{j-1}}(l) ≤ C_pub * A_{j-1}` yields at most
`(C_pub + 1) * (j + 1)^2 * A_{j-1}`. -/
theorem sum_older_audience_degree_bound
    (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title)
    {K j : ℕ} {C_pub : ℝ} (hC_pub : 0 ≤ C_pub)
    (_hj1 : 1 ≤ j) (hjH : j ≤ H_levels K + 1)
    (hpub : (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) ≤ C_pub * A_budget K (j - 1))
    (hloss : ∀ t ∈ Finset.Ico 1 (j - 1),
      (((G t).edges \ (G (t + 1)).edges).card : ℝ) ≤ A_budget K (H_levels K)) :
    (∑ a ∈ Finset.Icc 1 (j - 1), ∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
      (C_pub + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
  have hj_pred : j - 1 ≤ H_levels K := by omega
  have hAH_le : A_budget K (H_levels K) ≤ A_budget K (j - 1) := A_budget_anti hj_pred
  have hA_nn : 0 ≤ A_budget K (j - 1) := A_budget_nonneg K (j - 1)
  have hterm : ∀ a ∈ Finset.Icc 1 (j - 1),
      (∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
        (C_pub + 1) * ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1) := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haj⟩
    have hstep := older_audience_degree_bound G S ha1 haj (fun t ht => by
      refine hloss t ?_
      simp only [Finset.mem_Ico] at ht ⊢
      exact ⟨le_trans ha1 ht.1, ht.2⟩)
    have hsub_le : ((j - 1 - a : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j - 1 - a ≤ j + 1)
    have h1_le : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ j + 1)
    have hmul1 : C_pub * A_budget K (j - 1) ≤
        C_pub * ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_pub h1_le) hA_nn
    have hmul2 : ((j - 1 - a : ℕ) : ℝ) * A_budget K (H_levels K) ≤
        ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1) := by
      calc ((j - 1 - a : ℕ) : ℝ) * A_budget K (H_levels K)
          ≤ ((j - 1 - a : ℕ) : ℝ) * A_budget K (j - 1) :=
            mul_le_mul_of_nonneg_left hAH_le (Nat.cast_nonneg _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1) :=
            mul_le_mul_of_nonneg_right hsub_le hA_nn
    linarith
  have hcard_le : ((Finset.Icc 1 (j - 1)).card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : j - 1 + 1 - 1 ≤ j + 1)
  calc (∑ a ∈ Finset.Icc 1 (j - 1), ∑ l ∈ S, ((G a).titleDeg l : ℝ))
      ≤ ∑ _a ∈ Finset.Icc 1 (j - 1), ((C_pub + 1) * ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 (j - 1)).card : ℝ) *
          ((C_pub + 1) * ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((j + 1 : ℕ) : ℝ) * ((C_pub + 1) * ((j + 1 : ℕ) : ℝ) * A_budget K (j - 1)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (C_pub + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by ring

private lemma sum_two_mul_sub_le_sq (m : ℕ) :
    (∑ a ∈ Finset.Icc 1 m, 2 * (m - a)) ≤ m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      simp only [Nat.sub_self, mul_zero, zero_add]
      have hrew : (∑ x ∈ Finset.Icc 1 m, 2 * (m + 1 - x)) =
          (∑ x ∈ Finset.Icc 1 m, 2 * (m - x)) + ∑ _x ∈ Finset.Icc 1 m, 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxm : x ≤ m := (Finset.mem_Icc.mp hx).2
        omega
      rw [hrew, Finset.sum_const, Nat.card_Icc]
      have hcard : m + 1 - 1 = m := by omega
      rw [hcard, smul_eq_mul]
      nlinarith

/-- Summed Older Audience Degree Bound under the integer ceiling condition
`((G t).edges \ (G (t + 1)).edges).card ≤ ⌈A_budget K (H_levels K)⌉₊` when `1 ≤ A_H`. -/
theorem sum_older_audience_degree_bound_of_le_ceil
    (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title)
    {K j : ℕ} {C_pub : ℝ} (hC_pub : 0 ≤ C_pub)
    (_hj1 : 1 ≤ j) (hjH : j ≤ H_levels K + 1)
    (hAH1 : 1 ≤ A_budget K (H_levels K))
    (hpub : (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) ≤ C_pub * A_budget K (j - 1))
    (hloss : ∀ t ∈ Finset.Ico 1 (j - 1),
      ((G t).edges \ (G (t + 1)).edges).card ≤ ⌈A_budget K (H_levels K)⌉₊) :
    (∑ a ∈ Finset.Icc 1 (j - 1), ∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
      (C_pub + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
  have hj_pred : j - 1 ≤ H_levels K := by omega
  have hAH_le : A_budget K (H_levels K) ≤ A_budget K (j - 1) := A_budget_anti hj_pred
  have hA_nn : 0 ≤ A_budget K (j - 1) := A_budget_nonneg K (j - 1)
  have hceil_le : (⌈A_budget K (H_levels K)⌉₊ : ℝ) ≤ 2 * A_budget K (j - 1) := by
    have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one hAH1)
    linarith
  have hterm : ∀ a ∈ Finset.Icc 1 (j - 1),
      (∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
        C_pub * A_budget K (j - 1) + ((2 * (j - 1 - a) : ℕ) : ℝ) * A_budget K (j - 1) := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haj⟩
    have hstep := older_audience_degree_bound_of_le_ceil G S ha1 haj (fun t ht => by
      refine hloss t ?_
      simp only [Finset.mem_Ico] at ht ⊢
      exact ⟨le_trans ha1 ht.1, ht.2⟩)
    have hmul : ((j - 1 - a : ℕ) : ℝ) * (⌈A_budget K (H_levels K)⌉₊ : ℝ) ≤
        ((2 * (j - 1 - a) : ℕ) : ℝ) * A_budget K (j - 1) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hceil_le (Nat.cast_nonneg (j - 1 - a))
      linarith
    linarith
  have hgauss : (∑ a ∈ Finset.Icc 1 (j - 1), ((2 * (j - 1 - a) : ℕ) : ℝ)) ≤
      ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : (∑ a ∈ Finset.Icc 1 (j - 1), 2 * (j - 1 - a)) ≤ (j + 1) ^ 2 := by
      refine le_trans (sum_two_mul_sub_le_sq (j - 1)) ?_
      have : j - 1 ≤ j + 1 := by omega
      nlinarith
    exact_mod_cast hnat
  have hcard_le : ((Finset.Icc 1 (j - 1)).card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.card_Icc]
    have h1 : j - 1 + 1 - 1 ≤ j + 1 := by omega
    have hnat : j - 1 + 1 - 1 ≤ (j + 1) ^ 2 :=
      le_trans h1 (Nat.le_self_pow (by norm_num) (j + 1))
    exact_mod_cast hnat
  calc (∑ a ∈ Finset.Icc 1 (j - 1), ∑ l ∈ S, ((G a).titleDeg l : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 (j - 1),
          (C_pub * A_budget K (j - 1) + ((2 * (j - 1 - a) : ℕ) : ℝ) * A_budget K (j - 1)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 (j - 1)).card : ℝ) * (C_pub * A_budget K (j - 1)) +
          (∑ a ∈ Finset.Icc 1 (j - 1), ((2 * (j - 1 - a) : ℕ) : ℝ)) * A_budget K (j - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    _ ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * (C_pub * A_budget K (j - 1)) +
          ((j + 1 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        · exact mul_le_mul_of_nonneg_right hgauss hA_nn
    _ = (C_pub + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by ring

/-- Above `25600 ^ 50`, `k * m_{j-1} ≤ 2 * A_{j-1}` for all `k ≤ K` and `1 ≤ j ≤ H + 1`
(Appendix H.1, p. 66, lines 3209 & 3228). -/
lemma k_mul_m_stock_le_two_A_budget {K k j : ℕ}
    (hK : 25600 ^ 50 ≤ K) (hk : k ≤ K) (_hj1 : 1 ≤ j) (hjH : j ≤ H_levels K + 1) :
    (k : ℝ) * (m_stock K (j - 1) : ℝ) ≤ 2 * A_budget K (j - 1) := by
  have hj_pred : j - 1 ≤ H_levels K := by omega
  have hd_ge_one : (1 : ℝ) ≤ (d_heavy K (j - 1) : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK
      exact_mod_cast this
    exact le_trans (Real.one_le_rpow hK1 (by norm_num))
      (le_trans (rpow_four_fifths_le_d_heavy_H hK) (Nat.cast_le.mpr (d_heavy_anti hj_pred)))
  have hm_le : (m_stock K (j - 1) : ℝ) ≤ 2 * ((K : ℝ) / (T_scale (j - 1) : ℝ)) := by
    have h1 : (m_stock K (j - 1) : ℝ) ≤ (d_heavy K (j - 1) : ℝ) + 1 := by
      exact_mod_cast m_stock_le_d_heavy_succ K (j - 1)
    have h2 := d_heavy_cast_le K (j - 1)
    linarith
  have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
  calc (k : ℝ) * (m_stock K (j - 1) : ℝ)
      ≤ (K : ℝ) * (2 * ((K : ℝ) / (T_scale (j - 1) : ℝ))) :=
        mul_le_mul hk_le hm_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = 2 * A_budget K (j - 1) := by unfold A_budget; ring

/-- **Lemma 3.4.1 (`res:3.4.1`, Local query cost, p. 17 & Appendix H, pp. 65–68)**:
Combining:
1. `q_launch ≤ C_launch * A_{j-1}` (direct public/private price and old-offset readings at depth `j`),
2. `q_packets ≤ C_pkt * j * k * m_{j-1}` (quota ends, front packets, and special pieces across
   local and enclosing audiences, Section H.1),
3. `q_ordinary ≤ C_ord * (∑_{l ∈ S} deg_{G_{j-1}}(l) + ∑_{a=1}^{j-1} ∑_{l ∈ S} deg_{G_a}(l))`
   (ordinary grants, shell boundary shifts, recuts, and reserve settlements across visible older
   audiences, Section H.2), and
4. `q_blocks ≤ C_blk * K * B_* * (H + 1)^{r_0} * (1 + log K)^{r_0}` (block transitions and
   scalar-search bisections, Section H.2),
there exist absolute constants `K_1 ≥ 2`, `B_0 > 0`, and `r : ℕ` (`r = 2`) such that for all
`K ≥ K_1`, `K / 2 < k ≤ K`, and `1 ≤ j ≤ H_levels K + 1`, the total query charge attributable to
the level-`j` launch is at most `B_0 * (j + 2)^r * A_budget K (j - 1)`. -/
theorem lemma_3_4_1_local_query_cost
    {C_launch C_pkt C_ord C_pub C_blk : ℝ}
    (hCl : 0 ≤ C_launch) (hCp : 0 ≤ C_pkt) (hCo : 0 ≤ C_ord)
    (hCpub : 0 ≤ C_pub) (hCb : 0 ≤ C_blk) (c r_0 : ℕ) :
    ∃ (K_1 : ℕ) (B_0 : ℝ) (r : ℕ), 2 ≤ K_1 ∧ 0 < B_0 ∧
      ∀ ⦃K k j : ℕ⦄ (G : ℕ → BipOpenGraph Buyer Title) (S : Finset Title)
        {q_launch q_packets q_ordinary q_blocks : ℝ},
        K_1 ≤ K → K / 2 < k → k ≤ K → 1 ≤ j → j ≤ H_levels K + 1 →
        (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) ≤ C_pub * A_budget K (j - 1) →
        (∀ t ∈ Finset.Ico 1 (j - 1),
          (((G t).edges \ (G (t + 1)).edges).card : ℝ) ≤ A_budget K (H_levels K)) →
        q_launch ≤ C_launch * A_budget K (j - 1) →
        q_packets ≤ C_pkt * (j : ℝ) * (k : ℝ) * (m_stock K (j - 1) : ℝ) →
        q_ordinary ≤ C_ord * ((∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) +
          ∑ a ∈ Finset.Icc 1 (j - 1), ∑ l ∈ S, ((G a).titleDeg l : ℝ)) →
        q_blocks ≤ C_blk * (K : ℝ) * (B_star K c : ℝ) *
          ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0 →
        q_launch + q_packets + q_ordinary + q_blocks ≤
          B_0 * ((j + 2 : ℕ) : ℝ) ^ r * A_budget K (j - 1) := by
  obtain ⟨K_blk, hK_blk2, hblk_bound⟩ := B_star_poly_mul_K_le_A_budget_H c r_0
  set B_0 : ℝ := C_launch + 2 * C_pkt + C_ord * (2 * C_pub + 1) + C_blk + 1
  have hB0_pos : 0 < B_0 := by dsimp [B_0]; positivity
  refine ⟨max (25600 ^ 50) K_blk, B_0, 2, le_trans hK_blk2 (le_max_right _ _), hB0_pos, ?_⟩
  intro K k j G S q_launch q_packets q_ordinary q_blocks
    hK _hk1 hk2 hj1 hjH hpub hloss hql hqp hqo hqb
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK
  have hK_b : K_blk ≤ K := le_trans (le_max_right _ _) hK
  have hj_pred : j - 1 ≤ H_levels K := by omega
  have hA_nn : 0 ≤ A_budget K (j - 1) := A_budget_nonneg K (j - 1)
  have hj2_sq_ge_one : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
    nlinarith
  -- (1) Launch term
  have h1 : q_launch ≤ C_launch * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
    calc q_launch ≤ C_launch * A_budget K (j - 1) := hql
      _ = C_launch * 1 * A_budget K (j - 1) := by ring
      _ ≤ C_launch * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hA_nn
          exact mul_le_mul_of_nonneg_left hj2_sq_ge_one hCl
  -- (2) Packet & special-end term
  have h2 : q_packets ≤ (2 * C_pkt) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
    have hkm := k_mul_m_stock_le_two_A_budget hK_num hk2 hj1 hjH
    have hj_le_sq : (j : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 := by
      have : j ≤ (j + 2) ^ 2 := by nlinarith
      exact_mod_cast this
    calc q_packets ≤ C_pkt * (j : ℝ) * ((k : ℝ) * (m_stock K (j - 1) : ℝ)) := by linarith
      _ ≤ C_pkt * (j : ℝ) * (2 * A_budget K (j - 1)) :=
          mul_le_mul_of_nonneg_left hkm (by positivity)
      _ = (2 * C_pkt) * (j : ℝ) * A_budget K (j - 1) := by ring
      _ ≤ (2 * C_pkt) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hA_nn
          exact mul_le_mul_of_nonneg_left hj_le_sq (by positivity)
  -- (3) Ordinary older-audience term
  have h3 : q_ordinary ≤
      (C_ord * (2 * C_pub + 1)) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
    have hsum_old := sum_older_audience_degree_bound G S hCpub hj1 hjH hpub hloss
    have hj1_le_j2 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 2 : ℕ) : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : j + 1 ≤ j + 2)) 2
    have hinside : (∑ l ∈ S, ((G (j - 1)).titleDeg l : ℝ)) +
        (∑ a ∈ Finset.Icc 1 (j - 1), ∑ l ∈ S, ((G a).titleDeg l : ℝ)) ≤
        (2 * C_pub + 1) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
      have hpub_sq : C_pub * A_budget K (j - 1) ≤
          C_pub * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCpub hj2_sq_ge_one) hA_nn
      have hold_sq : (C_pub + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) ≤
          (C_pub + 1) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hA_nn
        exact mul_le_mul_of_nonneg_left hj1_le_j2 (by positivity)
      linarith
    calc q_ordinary
        ≤ C_ord * ((2 * C_pub + 1) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1)) :=
          le_trans hqo (mul_le_mul_of_nonneg_left hinside hCo)
      _ = (C_ord * (2 * C_pub + 1)) * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by ring
  -- (4) Block-transition & scalar-search term
  have h4 : q_blocks ≤ C_blk * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by
    have hAH_le : A_budget K (H_levels K) ≤ A_budget K (j - 1) := A_budget_anti hj_pred
    have hB_AH := hblk_bound hK_b
    calc q_blocks
        ≤ C_blk * ((K : ℝ) * (B_star K c : ℝ) *
            ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0) := by linarith
      _ ≤ C_blk * A_budget K (H_levels K) := mul_le_mul_of_nonneg_left hB_AH hCb
      _ ≤ C_blk * A_budget K (j - 1) := mul_le_mul_of_nonneg_left hAH_le hCb
      _ ≤ C_blk * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCb hj2_sq_ge_one) hA_nn
  have hextra : 0 ≤ 1 * ((j + 2 : ℕ) : ℝ) ^ 2 * A_budget K (j - 1) := by positivity
  dsimp [B_0]
  linarith

end OlderAudiences

/-! ### Polynomial Upper Bound `P_list ≤ (1000 * k)^{C_P}` (Appendix H.2, lines 3309–3315 & G.4) -/

/-- Upper bound `(1 + 2 * 128^3)^{H + 1}` on the total number of trial launches created by a direct
entrance (Section 3.2(a), p. 10, line 469 & Appendix H.2, p. 68, line 3310). -/
noncomputable def numLaunchesBound (K : ℕ) : ℕ :=
  (1 + 2 * 128 ^ 3) ^ (H_levels K + 1)

/-- Combinatorial upper bound on the number of ordinary ends, common-refinement runs, and logical
atoms across an entire trial tree before precision-dependent bisections
(Appendix H.2, p. 68, lines 3309–3315). -/
noncomputable def logicalAtomsBound (C_term c r_0 K k : ℕ) : ℝ :=
  (C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ) *
    (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0

/-- Signed-list discrepancy coefficient `P_list = 1000 * (1 + t + c_E + (b_0 + 1) * s)` from
Lemma F.1 (`eq:F.1`, line 2635) at transfer tolerance `ξ = ν = (1000 * k)^{-2L}`, where
`t, c_E, b_0 ≤ logicalAtomsBound C_term c r_0 K k` and `s = ⌈log_2((1000 * k)^{2L})⌉₊`. -/
noncomputable def signedListCoeff (C_term c r_0 L K k : ℕ) : ℝ :=
  let M := logicalAtomsBound C_term c r_0 K k
  let s := (⌈Real.log ((1000 * (k : ℝ)) ^ (2 * L)) / Real.log 2⌉₊ : ℝ)
  1000 * (1 + 2 * M + (M + 1) * s)

/-- Polynomial bound `logicalAtomsBound ≤ (1000 * k)^{C_P}` with fixed exponent `C_P = 5`
(Appendix H.2, p. 68, lines 3309–3315). -/
theorem exists_C_P_logical_atoms_bound (C_term c r_0 : ℕ) :
    ∃ (C_P K_1 : ℕ), 1 ≤ C_P ∧ 2 ≤ K_1 ∧
      ∀ ⦃K k : ℕ⦄, K_1 ≤ K → K / 2 < k → k ≤ K →
        logicalAtomsBound C_term c r_0 K k ≤ (1000 * (k : ℝ)) ^ C_P := by
  obtain ⟨K_sub, hK_sub2, hsub⟩ := B_star_poly_le_rpow c r_0 (by norm_num : (0 : ℝ) < 1)
  refine ⟨5, max (max (25600 ^ 50) K_sub) (C_term + 2), by norm_num,
    le_trans hK_sub2 (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro K k hK hk1 _hk2
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK_s : K_sub ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK_Ct : C_term + 2 ≤ K := le_trans (le_max_right _ _) hK
  have hk_gt : (K : ℝ) / 2 < (k : ℝ) := by
    have hk2 : K < 2 * k := by omega
    have hk2' : (K : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hlaunches : (numLaunchesBound K : ℝ) ≤ (k : ℝ) := by
    have hcast_eq : (numLaunchesBound K : ℝ) = (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) := by
      unfold numLaunchesBound
      norm_num
    rw [hcast_eq]
    exact le_trans (trial_tree_calls_le_half_K hK_num) hk_gt.le
  have hB : (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0 ≤
      2 * (k : ℝ) := by
    have h1 := hsub hK_s
    rw [Real.rpow_one] at h1
    linarith
  have hCt : (C_term : ℝ) ≤ 2 * (k : ℝ) := by
    have : (C_term : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : C_term ≤ K)
    linarith
  unfold logicalAtomsBound
  calc (C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ) *
        (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0
      = ((C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ)) *
          ((B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0) := by
        ring
    _ ≤ ((2 * (k : ℝ)) * (k : ℝ) ^ 2 * (k : ℝ)) * (2 * (k : ℝ)) := by
        have h1 : (C_term : ℝ) * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hCt (sq_nonneg _)
        have h2 : (C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ) ≤
            (2 * (k : ℝ)) * (k : ℝ) ^ 2 * (k : ℝ) :=
          mul_le_mul h1 hlaunches (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul h2 hB (by positivity) (by positivity)
    _ = 4 * (k : ℝ) ^ 5 := by ring
    _ ≤ (1000 * (k : ℝ)) ^ 5 := by
        rw [mul_pow]
        have : (4 : ℝ) ≤ (1000 : ℝ) ^ 5 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)

/-- Non-circular polynomial bound `P_list ≤ (1000 * k)^{C_P}` (Section G.4, lines 3082–3085 &
Appendix H.2, lines 3309–3315): there exists an absolute exponent `C_P = 6` **independent of the
precision power `L`** such that for every `L : ℕ`, choosing the population cutoff `K_cutoff` after
`C_P` and `L` are fixed absorbs the scalar-search factor `O(L log(1000 k))` into `(1000 * k)^{C_P}`. -/
theorem exists_C_P_signedListCoeff_bound (C_term c r_0 : ℕ) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧
      ∀ L : ℕ, ∃ K_cutoff : ℕ, 2 ≤ K_cutoff ∧
        ∀ ⦃K k : ℕ⦄, K_cutoff ≤ K → K / 2 < k → k ≤ K →
          ∀ ⦃P_list : ℝ⦄, P_list ≤ signedListCoeff C_term c r_0 L K k →
            P_list ≤ (1000 * (k : ℝ)) ^ C_P := by
  obtain ⟨_CP0, K_atom, _, hK_atom2, hatom⟩ := exists_C_P_logical_atoms_bound C_term c r_0
  -- Note `hatom` actually proved `logicalAtomsBound ≤ (1000 * k) ^ C_P0`; let's use `4 * k ^ 5` directly
  obtain ⟨K_sub, hK_sub2, hsub⟩ := B_star_poly_le_rpow c r_0 (by norm_num : (0 : ℝ) < 1)
  refine ⟨6, by norm_num, ?_⟩
  intro L
  set K_cutoff : ℕ := max (max (max (25600 ^ 50) K_sub) (C_term + 2)) ((2 * L + 2) ^ 2)
  refine ⟨K_cutoff, le_trans hK_sub2
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro K k hK hk1 _hk2 P_list hP
  have hK_num : 25600 ^ 50 ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hK)
  have hK_s : K_sub ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hK)
  have hK_Ct : C_term + 2 ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
  have hK_L : (2 * L + 2) ^ 2 ≤ K := le_trans (le_max_right _ _) hK
  have hk_gt : (K : ℝ) / 2 < (k : ℝ) := by
    have hk2 : K < 2 * k := by omega
    have hk2' : (K : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk1_nat : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1_nat
  -- Bound M ≤ 4 * k^5
  have hM_le : logicalAtomsBound C_term c r_0 K k ≤ 4 * (k : ℝ) ^ 5 := by
    have hlaunches : (numLaunchesBound K : ℝ) ≤ (k : ℝ) := by
      have hcast_eq : (numLaunchesBound K : ℝ) = (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) := by
        unfold numLaunchesBound
        norm_num
      rw [hcast_eq]
      exact le_trans (trial_tree_calls_le_half_K hK_num) hk_gt.le
    have hB : (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0 ≤
        2 * (k : ℝ) := by
      have h1 := hsub hK_s
      rw [Real.rpow_one] at h1
      linarith
    have hCt : (C_term : ℝ) ≤ 2 * (k : ℝ) := by
      have : (C_term : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : C_term ≤ K)
      linarith
    unfold logicalAtomsBound
    have h1 : (C_term : ℝ) * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hCt (sq_nonneg _)
    have h2 : (C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ) ≤
        (2 * (k : ℝ)) * (k : ℝ) ^ 2 * (k : ℝ) :=
      mul_le_mul h1 hlaunches (Nat.cast_nonneg _) (by positivity)
    calc (C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ) *
          (B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0
        = ((C_term : ℝ) * (k : ℝ) ^ 2 * (numLaunchesBound K : ℝ)) *
            ((B_star K c : ℝ) * ((H_levels K + 1 : ℕ) : ℝ) ^ r_0 * (1 + Real.log (K : ℝ)) ^ r_0) := by
          ring
      _ ≤ ((2 * (k : ℝ)) * (k : ℝ) ^ 2 * (k : ℝ)) * (2 * (k : ℝ)) :=
          mul_le_mul h2 hB (by positivity) (by positivity)
      _ = 4 * (k : ℝ) ^ 5 := by ring
  -- Bound s = ⌈log((1000 k)^{2L}) / log 2⌉₊ ≤ 5 * (1000 * k)
  set N : ℝ := 1000 * (k : ℝ)
  have hN_ge : (1000 : ℝ) ≤ N := by
    have hk_ge_1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1_nat
    dsimp [N]
    linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN_ge
  have hs_le : (⌈Real.log (N ^ (2 * L)) / Real.log 2⌉₊ : ℝ) ≤ 5 * N := by
    have hdiv_nn : 0 ≤ Real.log (N ^ (2 * L)) / Real.log 2 := by
      rw [Real.log_pow]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
        (Real.log_pos (by norm_num)).le
    have hceil_lt := Nat.ceil_lt_add_one hdiv_nn
    have hlogN : Real.log N ≤ 2 * N ^ ((1 : ℝ) / 2) := by
      have := log_le_rpow_div hN_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      linarith
    have h2L_le : ((2 * L : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2) := by
      have hK_le_2k : (K : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hsq_le_N : (((2 * L + 2 : ℕ) : ℝ) ^ (2 : ℕ)) ≤ N := by
        have h1 : (((2 * L + 2 : ℕ) : ℝ) ^ (2 : ℕ)) ≤ (K : ℝ) := by exact_mod_cast hK_L
        dsimp [N]; linarith
      have hr := Real.rpow_le_rpow (by positivity) hsq_le_N (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      have hL_le : ((2 * L : ℕ) : ℝ) ≤ 2 * (L : ℝ) + 2 := by push_cast; linarith
      exact le_trans hL_le hr
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
    have hquot : Real.log (N ^ (2 * L)) / Real.log 2 ≤ 4 * N := by
      rw [Real.log_pow, div_le_iff₀ (Real.log_pos (by norm_num))]
      have hprod : ((2 * L : ℕ) : ℝ) * Real.log N ≤ 2 * N := by
        have hsplitN : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc ((2 * L : ℕ) : ℝ) * Real.log N
            ≤ N ^ ((1 : ℝ) / 2) * (2 * N ^ ((1 : ℝ) / 2)) :=
              mul_le_mul h2L_le hlogN (Real.log_nonneg (by linarith)) (by positivity)
          _ = 2 * (N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2)) := by ring
          _ = 2 * N := by rw [hsplitN]
      nlinarith
    linarith
  -- Combine into signedListCoeff ≤ N^6
  refine le_trans hP ?_
  unfold signedListCoeff
  dsimp only
  have hM_nn : 0 ≤ logicalAtomsBound C_term c r_0 K k := by
    unfold logicalAtomsBound
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    positivity
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_nat
  have hk5_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk_ge_one
  have hM1 : logicalAtomsBound C_term c r_0 K k + 1 ≤ 5 * (k : ℝ) ^ 5 := by linarith
  calc 1000 * (1 + 2 * logicalAtomsBound C_term c r_0 K k +
        (logicalAtomsBound C_term c r_0 K k + 1) *
          (⌈Real.log ((1000 * (k : ℝ)) ^ (2 * L)) / Real.log 2⌉₊ : ℝ))
      ≤ 1000 * (1 + 2 * (4 * (k : ℝ) ^ 5) + (5 * (k : ℝ) ^ 5) * (5 * N)) := by
        have hmul : (logicalAtomsBound C_term c r_0 K k + 1) *
            (⌈Real.log (N ^ (2 * L)) / Real.log 2⌉₊ : ℝ) ≤ (5 * (k : ℝ) ^ 5) * (5 * N) :=
          mul_le_mul hM1 hs_le (Nat.cast_nonneg _) (by positivity)
        dsimp [N] at hmul ⊢
        linarith
    _ ≤ (1000 * (k : ℝ)) ^ 6 := by
        dsimp [N]
        have hk6 : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 6 := by
          calc (k : ℝ) ^ 5 = (k : ℝ) ^ 5 * 1 := by ring
            _ ≤ (k : ℝ) ^ 5 * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge_one (by positivity)
            _ = (k : ℝ) ^ 6 := by ring
        have h1_le_k6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk_ge_one
        nlinarith

/-! ## Part 3: Section 3.4(b) Trial-Tree Weights `w_charge` & Appendix G.2 / G.4 Precision Table -/

/-- Geometric trial-tree charge weight `w_j = C * K^2 / 128^{3(j-1)}` (`1 ≤ j`,
Section 3.4(b), p. 17, line 840). -/
noncomputable def w_charge (C : ℝ) (K j : ℕ) : ℝ :=
  C * (K : ℝ) ^ 2 / ((128 : ℝ) ^ (3 * (j - 1)))

@[simp]
lemma w_charge_one (C : ℝ) (K : ℕ) : w_charge C K 1 = C * (K : ℝ) ^ 2 := by
  simp [w_charge]

lemma w_charge_nonneg {C : ℝ} (hC : 0 ≤ C) (K j : ℕ) : 0 ≤ w_charge C K j := by
  unfold w_charge
  positivity

/-- Full list child-splitting identity `w_j / 128^3 = w_{j+1}` for all `1 ≤ j`
(Section 3.4(b), p. 17, line 849). -/
lemma w_charge_div_cube (C : ℝ) (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    w_charge C K j / (128 : ℝ) ^ 3 = w_charge C K (j + 1) := by
  unfold w_charge
  have hexp : 3 * (j + 1 - 1) = 3 * (j - 1) + 3 := by omega
  rw [hexp, pow_add, div_div]

/-- Algebraic depth-shift identity `(2 * 128^3)^h * A_{j + h - 1} = A_{j - 1} * (2 / 128^2)^h`
for `1 ≤ j` (Section 3.4(b), p. 17, lines 837–839). -/
lemma discarded_depth_budget_eq (K : ℕ) {j : ℕ} (hj : 1 ≤ j) (h : ℕ) :
    ((2 * (128 : ℝ) ^ 3) ^ h) * A_budget K (j + h - 1) =
      A_budget K (j - 1) * (2 / (128 : ℝ) ^ 2) ^ h := by
  unfold A_budget T_scale
  have hidx : 5 * (j + h - 1) = 5 * (j - 1) + 3 * h + 2 * h := by omega
  rw [hidx]
  push_cast
  rw [pow_add, pow_add, mul_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp

/-- Summability of the discarded-layout depth series `∑_{h ≥ 0} (j + h + 2)^r * (2 / 128^2)^h`. -/
lemma summable_discarded_layout_series (j r : ℕ) :
    Summable (fun h : ℕ => ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h) := by
  set M_j : ℝ := (3 * ((j + 1 : ℕ) : ℝ)) ^ r * (2 * (2 * ((r : ℝ) + 1)) ^ r)
  have hgeom : Summable (fun h : ℕ => M_j * (4 / (128 : ℝ) ^ 2) ^ h) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M_j
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun h => ?_) hgeom
  have h1 : j + h + 2 ≤ 3 * (j + 1) * (h + 1) := by nlinarith
  have h1r : ((j + h + 2 : ℕ) : ℝ) ^ r ≤
      (3 * ((j + 1 : ℕ) : ℝ)) ^ r * ((h + 1 : ℕ) : ℝ) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) r
  have h2r := nat_succ_pow_le_mul_two_pow r h
  calc ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h
      ≤ ((3 * ((j + 1 : ℕ) : ℝ)) ^ r * ((h + 1 : ℕ) : ℝ) ^ r) * (2 / (128 : ℝ) ^ 2) ^ h :=
        mul_le_mul_of_nonneg_right h1r (by positivity)
    _ ≤ ((3 * ((j + 1 : ℕ) : ℝ)) ^ r * (2 * (2 * ((r : ℝ) + 1)) ^ r * (2 : ℝ) ^ h)) *
          (2 / (128 : ℝ) ^ 2) ^ h := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left h2r (by positivity)
    _ = M_j * ((2 : ℝ) ^ h * (2 / (128 : ℝ) ^ 2) ^ h) := by dsimp [M_j]; ring
    _ = M_j * (4 / (128 : ℝ) ^ 2) ^ h := by
        rw [← mul_pow]
        congr 2
        ring

/-- **Section 3.4(b) Discarded-Layout Absorption Bound (p. 17, lines 838–842)**:
For any `B_0 > 0` and `r : ℕ`, there exists an absolute constant `C > 0` such that for all
`K ≥ 1` and `j ≥ 1`,
`B_0 * A_budget K (j - 1) * ∑'_{h : ℕ} (j + h + 2)^r * (2 / 128^2)^h ≤ w_charge C K j`. -/
theorem exists_w_charge_absorbing_discarded_layouts {B_0 : ℝ} (hB0 : 0 < B_0) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃K j : ℕ⦄, 1 ≤ K → 1 ≤ j →
      B_0 * A_budget K (j - 1) *
        (∑' h : ℕ, ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h) ≤
          w_charge C K j := by
  set P_r : ℝ := 2 * (2 * ((r : ℝ) + 1)) ^ r
  have hPr_pos : 0 < P_r := by dsimp [P_r]; positivity
  set C : ℝ := B_0 * (3 : ℝ) ^ r * P_r * P_r * 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro K j _hK hj
  -- Bound the tsum in `h`
  have hgeom_sum : Summable (fun h : ℕ => (4 / (128 : ℝ) ^ 2) ^ h) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_geom : (∑' h : ℕ, (4 / (128 : ℝ) ^ 2) ^ h) ≤ 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hterm_le : ∀ h : ℕ,
      ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h ≤
        ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * (4 / (128 : ℝ) ^ 2) ^ h := by
    intro h
    have h1 : j + h + 2 ≤ 3 * j * (h + 1) := by nlinarith
    have h1r : ((j + h + 2 : ℕ) : ℝ) ^ r ≤ (3 : ℝ) ^ r * (j : ℝ) ^ r * ((h + 1 : ℕ) : ℝ) ^ r := by
      have : (3 * (j : ℝ) * ((h + 1 : ℕ) : ℝ)) ^ r =
          (3 : ℝ) ^ r * (j : ℝ) ^ r * ((h + 1 : ℕ) : ℝ) ^ r := by ring
      rw [← this]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) r
    have h2r : ((h + 1 : ℕ) : ℝ) ^ r ≤ P_r * (2 : ℝ) ^ h := nat_succ_pow_le_mul_two_pow r h
    calc ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h
        ≤ ((3 : ℝ) ^ r * (j : ℝ) ^ r * ((h + 1 : ℕ) : ℝ) ^ r) * (2 / (128 : ℝ) ^ 2) ^ h :=
          mul_le_mul_of_nonneg_right h1r (by positivity)
      _ ≤ ((3 : ℝ) ^ r * (j : ℝ) ^ r * (P_r * (2 : ℝ) ^ h)) * (2 / (128 : ℝ) ^ 2) ^ h := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h2r (by positivity)
      _ = ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * ((2 : ℝ) ^ h * (2 / (128 : ℝ) ^ 2) ^ h) := by ring
      _ = ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * (4 / (128 : ℝ) ^ 2) ^ h := by
          congr 1
          rw [← mul_pow]
          norm_num
  have htsum_le :
      (∑' h : ℕ, ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h) ≤
        ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * 2 := by
    calc (∑' h : ℕ, ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h)
        ≤ ∑' h : ℕ, ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * (4 / (128 : ℝ) ^ 2) ^ h :=
          Summable.tsum_le_tsum hterm_le (summable_discarded_layout_series j r)
            (hgeom_sum.mul_left _)
      _ = ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * ∑' h : ℕ, (4 / (128 : ℝ) ^ 2) ^ h := tsum_mul_left
      _ ≤ ((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * 2 :=
          mul_le_mul_of_nonneg_left htsum_geom (by positivity)
  -- Absorb `j^r` into `128^{2(j-1)}`
  have hj_absorb : (j : ℝ) ^ r ≤ P_r * (128 : ℝ) ^ (2 * (j - 1)) := by
    have hj_eq : ((j : ℕ) : ℝ) = ((j - 1 + 1 : ℕ) : ℝ) := by
      congr 1; omega
    rw [hj_eq]
    calc ((j - 1 + 1 : ℕ) : ℝ) ^ r
        ≤ P_r * (2 : ℝ) ^ (j - 1) := nat_succ_pow_le_mul_two_pow r (j - 1)
      _ ≤ P_r * ((128 : ℝ) ^ 2) ^ (j - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hPr_pos.le
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) (j - 1)
      _ = P_r * (128 : ℝ) ^ (2 * (j - 1)) := by rw [← pow_mul]
  -- Relate `A_budget K (j - 1)` to `w_charge C K j`
  have hA_split : A_budget K (j - 1) =
      ((K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1))) / (128 : ℝ) ^ (2 * (j - 1)) := by
    unfold A_budget T_scale
    push_cast
    rw [div_div, ← pow_add]
    congr 2
    omega
  unfold w_charge
  rw [hA_split]
  have h128_pos : (0 : ℝ) < (128 : ℝ) ^ (2 * (j - 1)) := by positivity
  have hj_div : (j : ℝ) ^ r / (128 : ℝ) ^ (2 * (j - 1)) ≤ P_r :=
    (div_le_iff₀ h128_pos).mpr hj_absorb
  calc B_0 * (((K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1))) / (128 : ℝ) ^ (2 * (j - 1))) *
        (∑' h : ℕ, ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (128 : ℝ) ^ 2) ^ h)
      ≤ B_0 * (((K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1))) / (128 : ℝ) ^ (2 * (j - 1))) *
          (((3 : ℝ) ^ r * (j : ℝ) ^ r * P_r) * 2) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (B_0 * (3 : ℝ) ^ r * ((j : ℝ) ^ r / (128 : ℝ) ^ (2 * (j - 1))) * P_r * 2) *
          ((K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1))) := by ring
    _ ≤ (B_0 * (3 : ℝ) ^ r * P_r * P_r * 2) * ((K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ B_0 * (3 : ℝ) ^ r := by positivity
        have : 0 ≤ P_r * 2 := by positivity
        nlinarith
    _ = C * (K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1)) := by dsimp [C]; ring

/-- Geometric sum of `w_charge C K j` across any `M` levels (`1 ≤ j ≤ M`) is at most `2 * C * K^2`. -/
lemma sum_w_charge_Icc_le {C : ℝ} (hC : 0 ≤ C) (K M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, w_charge C K j) ≤ 2 * C * (K : ℝ) ^ 2 := by
  set q : ℝ := 1 / (128 : ℝ) ^ 3
  have hq_nn : 0 ≤ q := by dsimp [q]; norm_num
  have hq_lt : q < 1 := by dsimp [q]; norm_num
  have hrew : (∑ j ∈ Finset.Icc 1 M, w_charge C K j) =
      C * (K : ℝ) ^ 2 * ∑ m ∈ Finset.range M, q ^ m := by
    have hIco : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold w_charge
    have hsub : 1 + m - 1 = m := by omega
    rw [hsub, pow_mul]
    dsimp [q]
    rw [one_div_pow]
    ring
  rw [hrew, geom_sum_eq hq_lt.ne]
  have hgeom_le : (q ^ M - 1) / (q - 1) ≤ 2 := by
    have h1 : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
      have : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt.ne
      field_simp; ring
    rw [h1]
    have hpow_nn : 0 ≤ q ^ M := pow_nonneg hq_nn M
    have h1q : 0 < 1 - q := by dsimp [q]; norm_num
    rw [div_le_iff₀ h1q]
    have : 1 ≤ 2 * (1 - q) := by dsimp [q]; norm_num
    linarith
  have hCK_nn : 0 ≤ C * (K : ℝ) ^ 2 := by positivity
  calc C * (K : ℝ) ^ 2 * ((q ^ M - 1) / (q - 1))
      ≤ C * (K : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left hgeom_le hCK_nn
    _ = 2 * C * (K : ℝ) ^ 2 := by ring

/-- Level sum `∑_{j=1}^{H+1} w_j ≤ 2 * C * K^2` (Section 3.5, p. 18, line 919). -/
lemma sum_w_charge_le {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 (H_levels K + 1), w_charge C K j) ≤ 2 * C * (K : ℝ) ^ 2 :=
  sum_w_charge_Icc_le hC K (H_levels K + 1)

/-- Weighted geometric sum `∑_{j=1}^M (1 + j) * w_j ≤ 5 * C * K^2`. -/
lemma sum_weighted_w_charge_Icc_le {C : ℝ} (hC : 0 ≤ C) (K M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, ((1 + j : ℕ) : ℝ) * w_charge C K j) ≤ 5 * C * (K : ℝ) ^ 2 := by
  set q : ℝ := 1 / (128 : ℝ) ^ 3
  have h2q_nn : 0 ≤ 2 * q := by dsimp [q]; norm_num
  have h2q_lt : 2 * q < 1 := by dsimp [q]; norm_num
  have hrew : (∑ j ∈ Finset.Icc 1 M, ((1 + j : ℕ) : ℝ) * w_charge C K j) =
      C * (K : ℝ) ^ 2 * ∑ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * q ^ m := by
    have hIco : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold w_charge
    have hsub : 1 + m - 1 = m := by omega
    have hadd : 1 + (1 + m) = m + 2 := by omega
    rw [hsub, hadd, pow_mul]
    dsimp [q]
    rw [one_div_pow]
    ring
  rw [hrew]
  have hsum_le : (∑ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * q ^ m) ≤ 5 := by
    have hpt : ∀ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * q ^ m ≤ 2 * (2 * q) ^ m := by
      intro m _
      have hm2 : ((m + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
        exact_mod_cast add_two_le_two_mul_two_pow m
      calc ((m + 2 : ℕ) : ℝ) * q ^ m
          ≤ (2 * (2 : ℝ) ^ m) * q ^ m := mul_le_mul_of_nonneg_right hm2 (by dsimp [q]; positivity)
        _ = 2 * ((2 : ℝ) ^ m * q ^ m) := by ring
        _ = 2 * (2 * q) ^ m := by rw [← mul_pow]
    calc (∑ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * q ^ m)
        ≤ ∑ m ∈ Finset.range M, 2 * (2 * q) ^ m := Finset.sum_le_sum hpt
      _ = 2 * ∑ m ∈ Finset.range M, (2 * q) ^ m := (Finset.mul_sum _ _ _).symm
      _ = 2 * (((2 * q) ^ M - 1) / (2 * q - 1)) := by rw [geom_sum_eq h2q_lt.ne]
      _ ≤ 5 := by
          have h1 : ((2 * q) ^ M - 1) / (2 * q - 1) = (1 - (2 * q) ^ M) / (1 - 2 * q) := by
            have : 2 * q - 1 ≠ 0 := sub_ne_zero.mpr h2q_lt.ne
            field_simp; ring
          rw [h1]
          have hpow_nn : 0 ≤ (2 * q) ^ M := pow_nonneg h2q_nn M
          have h1q : 0 < 1 - 2 * q := by dsimp [q]; norm_num
          have hdiv_le : (1 - (2 * q) ^ M) / (1 - 2 * q) ≤ 5 / 2 := by
            rw [div_le_iff₀ h1q]
            calc 1 - (2 * q) ^ M ≤ 1 := sub_le_self 1 hpow_nn
              _ ≤ (5 / 2) * (1 - 2 * q) := by dsimp [q]; norm_num
          linarith
  have hCK_nn : 0 ≤ C * (K : ℝ) ^ 2 := by positivity
  calc C * (K : ℝ) ^ 2 * (∑ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * q ^ m)
      ≤ C * (K : ℝ) ^ 2 * 5 := mul_le_mul_of_nonneg_left hsum_le hCK_nn
    _ = 5 * C * (K : ℝ) ^ 2 := by ring

/-- Weighted level sum `∑_{j=1}^{H+1} (1 + j) * w_j ≤ 5 * C * K^2`
(Section 3.5, p. 19, line 933). -/
lemma sum_weighted_w_charge_le {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 (H_levels K + 1), ((1 + j : ℕ) : ℝ) * w_charge C K j) ≤
      5 * C * (K : ℝ) ^ 2 :=
  sum_weighted_w_charge_Icc_le hC K (H_levels K + 1)

/-! ### Appendix G.2 & G.4: Tolerance Schedule and Uniform Precision Powers Table -/

/-- Population precision base `N = 1000 * k` (Appendix G, p. 62, line 2957). -/
def N_prec (k : ℕ) : ℝ := 1000 * (k : ℝ)

/-- Working-slot reference mass `F = N^{-3}` (Section F.2 & Appendix G.1, p. 62, line 2965). -/
noncomputable def F_slot (k : ℕ) : ℝ := (N_prec k)⁻¹ ^ 3

/-- Depth-`j` division row-shortfall numerator `a_j = 8^{-j} * N^{-A}`
(Appendix G.2, p. 62, line 2976). -/
noncomputable def a_tol (A k j : ℕ) : ℝ := (8 : ℝ)⁻¹ ^ j * (N_prec k)⁻¹ ^ A

/-- Entrance fixed-table shortfall tolerance `τ_0 = N^{-T}` (Appendix G.1–G.2, p. 62, line 2964). -/
noncomputable def tau_0_tol (T k : ℕ) : ℝ := (N_prec k)⁻¹ ^ T

/-- Single-level continuation error allowance `ε_g = τ_0 / (100 * k)`
(Appendix G.2, p. 62, line 2983). -/
noncomputable def eps_g_tol (T k : ℕ) : ℝ := tau_0_tol T k / (100 * (k : ℝ))

/-- Cumulative continuation row-shortfall allowance `u_j = (H + 2 - j) * ε_g` at depth `j`
(Appendix G.2, p. 62, line 2984). -/
noncomputable def u_cont_tol (T K k j : ℕ) : ℝ :=
  ((H_levels K + 2 - j : ℕ) : ℝ) * eps_g_tol T k

/-- Guarded-deletion witness margin `γ_j = 12 + j / (H + 2)` in tail units
(Section F.1 & Appendix G.3, pp. 54 & 63, lines 2584 & 3062). -/
noncomputable def gamma_margin (K j : ℕ) : ℝ :=
  12 + (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ)

/-- Uniform precision power base `x = N^{-L}` (Appendix G.4, p. 64, line 3087). -/
noncomputable def x_prec (L k : ℕ) : ℝ := (N_prec k)⁻¹ ^ L

/-- Complete 17-quantity uniform precision schedule from the table in Appendix G.4 (p. 64,
lines 3091–3108), together with the derived density floor `r_* = θ / 4` and branch thresholds
from Sections F.4 and F.5. -/
structure PrecisionTable (A T L K k : ℕ) where
  N : ℝ := N_prec k
  F : ℝ := F_slot k
  tau_0 : ℝ := tau_0_tol T k
  eps_g : ℝ := eps_g_tol T k
  x : ℝ := x_prec L k
  -- Row 1: Restoring a return (exponents 1, 2, 3)
  theta : ℝ := (x_prec L k) ^ 1
  nu : ℝ := (x_prec L k) ^ 2
  d_star : ℝ := (x_prec L k) ^ 3
  -- Row 2: Comparable or fixed placement (exponents 1, 4, 5, 6)
  e_star_C : ℝ := (x_prec L k) ^ 1
  K_tax_C_inv : ℝ := (x_prec L k) ^ 4
  K_tax_C : ℝ := ((x_prec L k) ^ 4)⁻¹
  t_C : ℝ := (x_prec L k) ^ 5
  q : ℝ := (x_prec L k) ^ 6
  -- Row 3: Neutral fine stock (exponents 7, 9, 10)
  e_star_N : ℝ := (x_prec L k) ^ 7
  e_back : ℝ := (x_prec L k) ^ 9
  e_out : ℝ := (x_prec L k) ^ 9
  e_in : ℝ := (x_prec L k) ^ 10
  -- Row 4: Nonneutral fine stock (exponents 11, 12)
  u_D : ℝ := (x_prec L k) ^ 11
  e_star_D : ℝ := (x_prec L k) ^ 12
  -- Row 5: All fine trials (exponents 15, 16)
  K_tax_F_inv : ℝ := (x_prec L k) ^ 15
  K_tax_F : ℝ := ((x_prec L k) ^ 15)⁻¹
  t_F : ℝ := (x_prec L k) ^ 16
  -- Row 6: Stock and return tests (exponents 17, 44, 100, 200)
  eta : ℝ := (x_prec L k) ^ 17
  omega : ℝ := (x_prec L k) ^ 44
  delta_raw : ℝ := (x_prec L k) ^ 100
  delta : ℝ := (x_prec L k) ^ 200
  -- Derived quantities (Sections F.4, F.5, G.2, G.4)
  r_star : ℝ := (x_prec L k) ^ 1 / 4
  e_star_T : ℝ := (x_prec L k) ^ 1
  alpha_neutral : ℝ := (x_prec L k) ^ 6 / (30 * ((k : ℝ) + 1))
  kappa_neutral : ℝ := (x_prec L k) ^ 6 / (300 * ((k : ℝ) + 1))
  u_fee_min : ℝ := (x_prec L k) ^ 10 / (N_prec k) ^ 6
  h_D_min : ℝ := (x_prec L k) ^ 10 / (N_prec k) ^ 14
  h_comp : ℝ := (x_prec L k) ^ 17 / (1000 * (k : ℝ) ^ 2)
  g_0_one_piece : ℝ := (x_prec L k) ^ 15 / 2
  lambda_one_piece : ℝ := (x_prec L k) ^ 15 / (20000 * (k : ℝ))

/-- Canonical instance of the Appendix G.4 precision table at `(A, T, L, K, k)`. -/
noncomputable def mkPrecisionTable (A T L K k : ℕ) : PrecisionTable A T L K k := {}

/-- Group 1 (Appendix G.2, lines 2972–2995 & 3061–3065): depth tolerance schedule `a_j`, `τ_0`,
`ε_g`, `u_j`, and witness margins `γ_j`. -/
structure DepthScheduleValid {A T L K k : ℕ} (P : PrecisionTable A T L K k) (j : ℕ) : Prop where
  A_add_ten_lt_T : A + 10 < T
  x_pos : 0 < P.x
  x_lt_one : P.x < 1
  r_star_pos : 0 < P.r_star
  a_tol_succ : a_tol A k (j + 1) = a_tol A k j / 8
  a_tol_lower : (P.N)⁻¹ ^ (A + 1) < a_tol A k j
  tau_0_lt_a_div_k : P.tau_0 < a_tol A k j / (k : ℝ)
  u_cont_step : u_cont_tol T K k (j + 1) + P.eps_g = u_cont_tol T K k j
  eps_g_le_u_cont : P.eps_g ≤ u_cont_tol T K k j
  u_cont_lt_tau_0 : u_cont_tol T K k j < P.tau_0
  gamma_step : gamma_margin K j ≤
    gamma_margin K (j + 1) - a_tol A k (j + 1) / (k : ℝ) - P.eps_g
  twelve_lt_gamma : 12 < gamma_margin K j
  gamma_lt_twenty : gamma_margin K j < 20

/-- Group 2 (Appendix G.3 & G.4, lines 3010–3056, 3109–3116, & 3130): return restoration ratios,
significant & small-crop transfer errors, rebalancing bounds (exponents 3 and 14), and settlement
tolerance `δ = x^{200}` bounds. -/
structure ReturnRestorationValid {A T L K k : ℕ} (P : PrecisionTable A T L K k)
    (C_P j : ℕ) : Prop where
  restoration_ratios_small :
    P.nu / P.r_star + P.d_star / (P.theta * P.r_star) <
      (1 / 100 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g
  significant_transfer_comparable :
    (P.nu + P.N ^ C_P * P.K_tax_C_inv / P.e_star_C + 2 * (k : ℝ) * P.e_back / P.e_star_C) /
      P.r_star < (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g
  significant_transfer_neutral :
    (P.nu + P.N ^ C_P * P.K_tax_F_inv / P.e_star_N + 2 * (k : ℝ) * P.e_back / P.e_star_N) /
      P.r_star < (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g
  significant_transfer_nonneutral :
    (P.nu + P.N ^ C_P * P.K_tax_F_inv / P.e_star_D) / P.r_star <
      (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g
  small_crop_restoration :
    P.nu / P.r_star + (P.N ^ C_P * P.K_tax_C_inv + 20 * (P.eta + (k : ℝ) * P.e_back)) *
      (4 * P.d_star / P.theta) < (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g
  rebalancing_comparable :
    P.N ^ (C_P + 10) * P.K_tax_C_inv < P.e_star_C * P.r_star * P.theta
  rebalancing_nonneutral_fine :
    P.N ^ (C_P + 10) * P.K_tax_F_inv < P.e_star_D * P.r_star * P.theta
  rebalancing_neutral_fine :
    P.N ^ (C_P + 10) * P.K_tax_F_inv < P.e_star_N * P.r_star * P.theta
  settlement_significant :
    2 * P.delta * ((1 + 1 / P.e_star_D) / P.r_star) <
      (1 / 100 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g
  settlement_small_crop :
    2 * P.delta * (1 / P.r_star + 8 * P.d_star / P.theta) <
      (1 / 100 : ℝ) * min (a_tol A k j / (k : ℝ)) P.eps_g

/-- Group 3 (Appendix G.4, lines 3115–3118 & 3127): trigger bounds (`t_C`, `t_F`) and installation
ratios (`q / t_C = x` and `η / t_F = x` absorbing `N^{C_6}`). -/
structure PlacementTriggersValid {A T L K k : ℕ} (P : PrecisionTable A T L K k)
    (C_6 : ℕ) : Prop where
  trigger_C_lt_K_tax : P.N ^ 20 * P.t_C < P.K_tax_C_inv
  trigger_C_lt_e_star : P.N ^ 20 * P.t_C < P.e_star_C
  trigger_F_lt_K_tax : P.N ^ 20 * P.t_F < P.K_tax_F_inv
  trigger_F_lt_e_star : P.N ^ 20 * P.t_F < P.e_star_D
  q_div_t_C : P.q / P.t_C = P.x
  install_comparable : P.N ^ C_6 * P.q < P.t_C
  eta_div_t_F : P.eta / P.t_F = P.x
  install_fine : P.N ^ C_6 * P.eta < P.t_F

/-- Group 4 (Section F.4, Section F.5, & Appendix G.4, lines 2678–2723, 2922–2929, & 3120–3125):
neutral fine stock, nonneutral fine cycle stock, and last-scale fine calibration inequalities. -/
structure FineStockScheduleValid {A T L K k : ℕ} (P : PrecisionTable A T L K k)
    (C_P C_2 : ℕ) : Prop where
  neutral_packet_sum : (k : ℝ) * (P.q / 4 + P.kappa_neutral) < (1 / 2 : ℝ)
  alpha_dominates_e_star_N : P.N ^ 20 * P.e_star_N < P.alpha_neutral
  e_back_lt_e_star_N_r_star : P.N ^ 20 * P.e_back < P.e_star_N * P.r_star
  calibrated_neutral_shortfall :
    (k : ℝ) * (P.N ^ C_P * P.t_F + 4 * P.e_star_N + 2 * (k : ℝ) * P.e_back) <
      P.alpha_neutral / 4
  u_D_lt_u_fee : P.N ^ 10 * (k : ℝ) ^ 4 * P.u_D < P.u_fee_min
  e_star_D_lt_thresholds :
    P.N ^ 20 * P.e_star_D < min P.u_D (min P.h_D_min (P.u_fee_min / P.N ^ C_2))
  calibrated_nonneutral_shortfall :
    (k : ℝ) * (P.N ^ C_P * P.t_F + 4 * P.e_star_D) < P.h_D_min / 4
  last_scale_calibrated_gain :
    (k : ℝ) * P.N ^ C_P * P.t_F < P.q / (32 * P.N ^ 10)

/-- Group 5 (Section F.5 & Appendix G.4, lines 2801, 2918–2921, 2937–2951, & 3127–3131):
comparable calibrated support, one-piece placement score & subsidy guarantees, share tolerance
`ω = x^{44}` (exponents 43 and 24), and raw tolerance `δ_raw = x^{100}` bounds. -/
structure CalibratedAndShareValid {A T L K k : ℕ} (P : PrecisionTable A T L K k)
    (C_P : ℕ) : Prop where
  calibrated_comparable_shortfall :
    (k : ℝ) * (P.N ^ C_P * P.t_C + 4 * P.e_star_C + (k : ℝ) * P.q) < (P.N)⁻¹ ^ 14
  calibrated_comparable_subsidy :
    (k : ℝ) * ((P.N)⁻¹ ^ 14 + P.h_comp) < (1 / 4 : ℝ)
  one_piece_aux_demand : 2 * P.K_tax_F * P.delta_raw ≤ P.F / (100 * (k : ℝ))
  one_piece_K_tax_e_out_inv : (P.K_tax_F * P.e_out)⁻¹ = P.x ^ 6
  one_piece_nonpendant_ratio :
    2 * P.e_in / P.e_out + 2 * P.K_tax_F * P.e_in * P.omega < (1 / 1000 : ℝ)
  one_piece_backup_error : 2 * P.eta ≤ P.lambda_one_piece / 100
  one_piece_subsidy :
    (k : ℝ) ^ 3 * (P.K_tax_F_inv + 2 * P.eta +
      10 * (P.e_star_D + (k : ℝ) * P.theta + P.N ^ C_P * P.K_tax_F_inv) + P.lambda_one_piece) <
      (1 / 4 : ℝ)
  omega_lt_fine_share : P.N ^ 20 * P.omega < P.e_star_D * P.t_F * P.K_tax_F_inv
  omega_lt_comp_share : P.N ^ 20 * P.omega < P.e_star_C * P.t_C * P.K_tax_C_inv
  omega_lt_e_star_D_sq : P.N ^ 20 * P.omega < P.e_star_D ^ 2
  delta_raw_lt_F_eta_K_tax : P.N ^ 20 * P.delta_raw < P.F * P.eta * P.K_tax_F_inv
  delta_raw_lt_q_F_tau_0 : P.N ^ 20 * P.delta_raw < P.q * P.F * P.tau_0

/-- Full `Prop`-valued bundle collecting EVERY simultaneous depth-independent and depth-`j`
tolerance inequality required across Sections F.4, F.5, G.2, G.3, and G.4
(`1 ≤ j ≤ H_levels K + 1`). -/
structure PrecisionScheduleValid (C_P C_2 C_6 A T L K k j : ℕ) : Prop where
  depth : DepthScheduleValid (mkPrecisionTable A T L K k) j
  restoration : ReturnRestorationValid (mkPrecisionTable A T L K k) C_P j
  triggers : PlacementTriggersValid (mkPrecisionTable A T L K k) C_6
  fineStock : FineStockScheduleValid (mkPrecisionTable A T L K k) C_P C_2
  calibratedShare : CalibratedAndShareValid (mkPrecisionTable A T L K k) C_P

/-- Clean `0 ≤ c` power-comparison lemma: when `1000 ≤ N`, `0 ≤ c`, `c < 1000`, and `d + a + 1 ≤ b`,
`c * N ^ d * N⁻¹ ^ b < N⁻¹ ^ a`. -/
private lemma poly_mul_inv_pow_lt {N c : ℝ} {d a b : ℕ}
    (hN : 1000 ≤ N) (hc0 : 0 ≤ c) (hc : c < 1000) (hab : d + a + 1 ≤ b) :
    c * N ^ d * N⁻¹ ^ b < N⁻¹ ^ a := by
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hinv_le : N⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
  have hsub : d ≤ b := by omega
  have hcancel : N ^ d * N⁻¹ ^ b = N⁻¹ ^ (b - d) := by
    have hb : b = d + (b - d) := (Nat.add_sub_of_le hsub).symm
    conv_lhs => rw [hb, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN_pos.ne', one_pow, one_mul]
  rw [mul_assoc, hcancel]
  have hab' : a + 1 ≤ b - d := by omega
  have hpow_le : N⁻¹ ^ (b - d) ≤ N⁻¹ ^ (a + 1) :=
    pow_le_pow_of_le_one hinv_pos.le (le_trans hinv_le (by norm_num)) hab'
  calc c * N⁻¹ ^ (b - d)
      ≤ c * N⁻¹ ^ (a + 1) := mul_le_mul_of_nonneg_left hpow_le hc0
    _ = (c * N⁻¹) * N⁻¹ ^ a := by rw [pow_succ']; ring
    _ < 1 * N⁻¹ ^ a := by
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hinv_pos a)
        calc c * N⁻¹ < 1000 * N⁻¹ := mul_lt_mul_of_pos_right hc hinv_pos
          _ ≤ 1000 * (1000 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
          _ = 1 := by norm_num
    _ = N⁻¹ ^ a := one_mul _

/-- Two-factor `0 ≤ c < 1000000` power-comparison lemma: when `1000 ≤ N`, `0 ≤ c`,
`c < 1000000`, and `d + a + 2 ≤ b`, `c * N ^ d * N⁻¹ ^ b < N⁻¹ ^ a`. -/
private lemma poly_mul_inv_pow_lt₂ {N c : ℝ} {d a b : ℕ}
    (hN : 1000 ≤ N) (hc0 : 0 ≤ c) (hc : c < 1000000) (hab : d + a + 2 ≤ b) :
    c * N ^ d * N⁻¹ ^ b < N⁻¹ ^ a := by
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hc_le : c ≤ (c / 1000) * N := by
    calc c = (c / 1000) * 1000 := by ring
      _ ≤ (c / 1000) * N := mul_le_mul_of_nonneg_left hN (by linarith)
  have hmul : c * N ^ d * N⁻¹ ^ b ≤ (c / 1000) * N ^ (d + 1) * N⁻¹ ^ b := by
    calc c * N ^ d * N⁻¹ ^ b
        ≤ ((c / 1000) * N) * N ^ d * N⁻¹ ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity))
            (by positivity)
      _ = (c / 1000) * N ^ (d + 1) * N⁻¹ ^ b := by rw [pow_succ']; ring
  exact lt_of_le_of_lt hmul
    (poly_mul_inv_pow_lt hN (by linarith) (by linarith) (by omega))

private lemma pow_sub_cancel {x : ℝ} (hx : x ≠ 0) (a b : ℕ) (h : b ≤ a) :
    x ^ a / x ^ b = x ^ (a - b) := by
  have ha : a = (a - b) + b := by omega
  conv_lhs => rw [ha, pow_add]
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hx), mul_one]

private lemma inv_pow_mul_pow {x : ℝ} (hx : x ≠ 0) (a b : ℕ) (h : b ≤ a) :
    (x ^ b)⁻¹ * x ^ a = x ^ (a - b) := by
  have ha : a = b + (a - b) := by omega
  conv_lhs => rw [ha, pow_add]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hx), one_mul]

private lemma inv_pow_div_pow {N : ℝ} (a b : ℕ) :
    N⁻¹ ^ a / N ^ b = N⁻¹ ^ (a + b) := by
  rw [pow_add, div_eq_mul_inv, ← inv_pow]

private lemma div_eq_of_eq_mul {a b c : ℝ} (hb : b ≠ 0) (h : a = c * b) :
    a / b = c := by
  rw [h, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hb, mul_one]

private lemma a_tol_lower_of_cutoff {A K k j : ℕ}
    (hK : 25600 ^ 50 ≤ K) (hk1 : K / 2 < k) (hjH : j ≤ H_levels K + 1) :
    (N_prec k)⁻¹ ^ (A + 1) < a_tol A k j := by
  have hk1_nat : 1 ≤ k := by omega
  have hN_ge : (1000 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1_nat
    linarith
  have hN_pos : 0 < N_prec k := lt_of_lt_of_le (by norm_num) hN_ge
  have hk_lt_N : (k : ℝ) < N_prec k := by
    unfold N_prec
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1_nat
    linarith
  have h8j_lt_N : (8 : ℝ) ^ j < N_prec k := by
    have h8_le : (8 : ℝ) ^ j ≤ (8 : ℝ) ^ (H_levels K + 1) :=
      pow_le_pow_right₀ (by norm_num) hjH
    have h8_calls : (8 : ℝ) ^ (H_levels K + 1) ≤ (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hcalls := trial_tree_calls_le_half_K hK
    have hk_gt : (K : ℝ) / 2 < (k : ℝ) := by
      have h2 : K < 2 * k := by omega
      have h2' : (K : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h2
      linarith
    exact lt_of_le_of_lt (le_trans h8_le (le_trans h8_calls hcalls)) (lt_trans hk_gt hk_lt_N)
  unfold a_tol
  rw [pow_succ']
  refine mul_lt_mul_of_pos_right ?_ (pow_pos (inv_pos.mpr hN_pos) A)
  rw [inv_pow]
  exact inv_strictAnti₀ (by positivity) h8j_lt_N

private lemma a_tol_div_k_lower_of_cutoff {A K k j : ℕ}
    (hK : 25600 ^ 50 ≤ K) (hk1 : K / 2 < k) (hjH : j ≤ H_levels K + 1) :
    (N_prec k)⁻¹ ^ (A + 2) < a_tol A k j / (k : ℝ) := by
  have hk1_nat : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1_nat
  have hk_lt_N : (k : ℝ) < N_prec k := by unfold N_prec; linarith
  have hN_pos : 0 < N_prec k := lt_trans hk_pos hk_lt_N
  have ha_gt := a_tol_lower_of_cutoff (A := A) hK hk1 hjH
  have h1 : (N_prec k)⁻¹ ^ (A + 2) = (N_prec k)⁻¹ ^ (A + 1) / N_prec k := by
    rw [pow_succ, div_eq_mul_inv]
  rw [h1]
  calc (N_prec k)⁻¹ ^ (A + 1) / N_prec k
      < a_tol A k j / N_prec k := div_lt_div_of_pos_right ha_gt hN_pos
    _ < a_tol A k j / (k : ℝ) := by
        have ha_pos : 0 < a_tol A k j := by unfold a_tol; positivity
        exact div_lt_div_of_pos_left ha_pos hk_pos hk_lt_N

private lemma min_tol_lower_of_exponents {A T K k j : ℕ}
    (hA : A = 20) (hT : T = 35)
    (hK : 25600 ^ 50 ≤ K) (hk1 : K / 2 < k) (hjH : j ≤ H_levels K + 1) :
    (N_prec k)⁻¹ ^ 37 ≤ min (a_tol A k j / (k : ℝ)) (eps_g_tol T k) := by
  have hk1_nat : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1_nat
  have hN_ge : (1000 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1_nat
    linarith
  have hN_pos : 0 < N_prec k := lt_of_lt_of_le (by norm_num) hN_ge
  have hinv_pos : 0 < (N_prec k)⁻¹ := inv_pos.mpr hN_pos
  have ha_div_gt := a_tol_div_k_lower_of_cutoff (A := A) hK hk1 hjH
  have heps_gt : (N_prec k)⁻¹ ^ (T + 1) ≤ eps_g_tol T k := by
    unfold eps_g_tol tau_0_tol
    have h100k : 100 * (k : ℝ) ≤ N_prec k := by unfold N_prec; linarith
    rw [pow_succ, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (pow_nonneg hinv_pos.le T) (by positivity) h100k
  refine le_min ?_ ?_
  · have hle : (N_prec k)⁻¹ ^ 37 ≤ (N_prec k)⁻¹ ^ (A + 2) :=
      pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
    exact le_trans hle ha_div_gt.le
  · have hle : (N_prec k)⁻¹ ^ 37 ≤ (N_prec k)⁻¹ ^ (T + 1) :=
      pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
    exact le_trans hle heps_gt

/-- Group 1 of `PrecisionScheduleValid`: Appendix G.2 depth-tolerance schedule. -/
private lemma depth_schedule_valid_of_exponents {A T L K k j : ℕ}
    (hA : A = 20) (hT : T = 35) (hL : 1 ≤ L)
    (hK : 25600 ^ 50 ≤ K) (hk1 : K / 2 < k)
    (hj1 : 1 ≤ j) (hjH : j ≤ H_levels K + 1) :
    DepthScheduleValid (mkPrecisionTable A T L K k) j := by
  let N : ℝ := N_prec k
  let x : ℝ := x_prec L k
  have hk1_nat : 1 ≤ k := by omega
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1_nat
  have hN_ge : (1000 : ℝ) ≤ N := by change (1000 : ℝ) ≤ 1000 * (k : ℝ); linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN_ge
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hx_pos : 0 < x := pow_pos hinv_pos L
  have hx_lt_one : x < 1 :=
    pow_lt_one₀ hinv_pos.le (inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) hN_ge)) (by omega)
  have hH_lt_k : H_levels K + 1 < k := H_levels_succ_lt_of_cutoff hK hk1
  have ha_gt : N⁻¹ ^ (A + 1) < a_tol A k j := a_tol_lower_of_cutoff hK hk1 hjH
  have ha_div_gt : N⁻¹ ^ (A + 2) < a_tol A k j / (k : ℝ) :=
    a_tol_div_k_lower_of_cutoff hK hk1 hjH
  exact
    { A_add_ten_lt_T := by omega
      x_pos := hx_pos
      x_lt_one := hx_lt_one
      r_star_pos := by dsimp [mkPrecisionTable]; exact div_pos (pow_pos hx_pos 1) (by norm_num)
      a_tol_succ := by unfold a_tol; rw [pow_succ]; ring
      a_tol_lower := ha_gt
      tau_0_lt_a_div_k := by
        dsimp [mkPrecisionTable]; unfold tau_0_tol
        have hle : N⁻¹ ^ T ≤ N⁻¹ ^ (A + 2) :=
          pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
        exact lt_of_le_of_lt hle ha_div_gt
      u_cont_step := by
        dsimp [mkPrecisionTable]; unfold u_cont_tol
        have hsub : H_levels K + 2 - j = (H_levels K + 2 - (j + 1)) + 1 := by omega
        rw [hsub]; push_cast; ring
      eps_g_le_u_cont := by
        dsimp [mkPrecisionTable]; unfold u_cont_tol
        have h1 : (1 : ℝ) ≤ ((H_levels K + 2 - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ H_levels K + 2 - j)
        have he_pos : 0 ≤ eps_g_tol T k := by unfold eps_g_tol tau_0_tol; positivity
        nlinarith
      u_cont_lt_tau_0 := by
        dsimp [mkPrecisionTable]; unfold u_cont_tol eps_g_tol
        have hsub_lt : ((H_levels K + 2 - j : ℕ) : ℝ) < 100 * (k : ℝ) := by
          exact_mod_cast (by omega : H_levels K + 2 - j < 100 * k)
        have htau_pos : 0 < tau_0_tol T k := by unfold tau_0_tol; positivity
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      gamma_step := by
        dsimp [mkPrecisionTable]; unfold gamma_margin
        have hH2_le_N : ((H_levels K + 2 : ℕ) : ℝ) ≤ N := by
          have : ((H_levels K + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by omega : H_levels K + 2 ≤ k)
          have hN_eq : N = 1000 * (k : ℝ) := rfl
          linarith
        have hstep_ge : N⁻¹ ≤ 1 / ((H_levels K + 2 : ℕ) : ℝ) := by
          rw [one_div]; exact inv_anti₀ (by positivity) hH2_le_N
        have ha_next_lt : a_tol A k (j + 1) / (k : ℝ) < (1 / 2 : ℝ) * N⁻¹ := by
          unfold a_tol
          have h1 : (8 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h2 : (8 : ℝ)⁻¹ ^ (j + 1) * N⁻¹ ^ A / (k : ℝ) ≤ N⁻¹ ^ A := by
            calc (8 : ℝ)⁻¹ ^ (j + 1) * N⁻¹ ^ A / (k : ℝ)
                ≤ 1 * N⁻¹ ^ A / 1 := by
                  refine div_le_div₀ (by positivity) ?_ zero_lt_one hk_ge_one
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = N⁻¹ ^ A := by ring
          have h3 : 2 * N ^ 0 * N⁻¹ ^ A < N⁻¹ ^ 1 :=
            poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
          simp only [pow_zero, mul_one, pow_one] at h3
          linarith
        have heps_lt : eps_g_tol T k < (1 / 2 : ℝ) * N⁻¹ := by
          unfold eps_g_tol tau_0_tol
          have h1 : N⁻¹ ^ T / (100 * (k : ℝ)) ≤ N⁻¹ ^ T :=
            div_le_self (by positivity) (by linarith)
          have h2 : 2 * N ^ 0 * N⁻¹ ^ T < N⁻¹ ^ 1 :=
            poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
          simp only [pow_zero, mul_one, pow_one] at h2
          linarith
        have hdiff : 12 + ((j + 1 : ℕ) : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) -
            (12 + (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ)) = 1 / ((H_levels K + 2 : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      twelve_lt_gamma := by
        unfold gamma_margin
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hden_pos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
        have : 0 < (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) := div_pos hj_pos hden_pos
        linarith
      gamma_lt_twenty := by
        unfold gamma_margin
        have hdiv_le : (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : j ≤ H_levels K + 2)
        linarith }

/-- Group 2 of `PrecisionScheduleValid`: return restoration, rebalancing, and settlement. -/
private lemma return_restoration_valid_of_exponents {C_P C_2 C_6 A T L K k j : ℕ}
    (hA : A = 20) (hT : T = 35) (hL : L = C_P + C_2 + C_6 + 65)
    (hK : 25600 ^ 50 ≤ K) (hk1 : K / 2 < k) (hjH : j ≤ H_levels K + 1) :
    ReturnRestorationValid (mkPrecisionTable A T L K k) C_P j := by
  let N : ℝ := N_prec k
  let x : ℝ := x_prec L k
  have hk1_nat : 1 ≤ k := by omega
  have hN_eq : N = 1000 * (k : ℝ) := rfl
  have hN_ge : (1000 : ℝ) ≤ N := by
    rw [hN_eq]; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1_nat; linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN_ge
  have hk_lt_N : (k : ℝ) < N := by
    rw [hN_eq]; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1_nat; linarith
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hx_eq : x = N⁻¹ ^ L := rfl
  have hx_pos : 0 < x := pow_pos hinv_pos L
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_pow : ∀ m : ℕ, x ^ m = N⁻¹ ^ (m * L) := fun m => by
    rw [hx_eq, ← pow_mul, mul_comm]
  have hmin_gt : N⁻¹ ^ 37 ≤ min (a_tol A k j / (k : ℝ)) (eps_g_tol T k) :=
    min_tol_lower_of_exponents hA hT hK hk1 hjH
  refine
    { restoration_ratios_small := ?_
      significant_transfer_comparable := ?_
      significant_transfer_neutral := ?_
      significant_transfer_nonneutral := ?_
      small_crop_restoration := ?_
      rebalancing_comparable := ?_
      rebalancing_nonneutral_fine := ?_
      rebalancing_neutral_fine := ?_
      settlement_significant := ?_
      settlement_small_crop := ?_ }
  · change x ^ 2 / (x ^ 1 / 4) + x ^ 3 / (x ^ 1 * (x ^ 1 / 4)) <
      (1 / 100 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have h1 : x ^ 2 / (x ^ 1 / 4) = 4 * x :=
      div_eq_of_eq_mul (by positivity) (by ring)
    have h2 : x ^ 3 / (x ^ 1 * (x ^ 1 / 4)) = 4 * x :=
      div_eq_of_eq_mul (by positivity) (by ring)
    have hlt : 800 * N ^ 0 * N⁻¹ ^ L < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [pow_zero, mul_one] at hlt
    rw [h1, h2, show 4 * x + 4 * x = 8 * x by ring, hx_eq]
    linarith
  · change (x ^ 2 + N ^ C_P * x ^ 4 / x ^ 1 + 2 * (k : ℝ) * x ^ 9 / x ^ 1) / (x ^ 1 / 4) <
      (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have ha : N ^ C_P * x ^ 4 / x ^ 1 = N ^ C_P * x ^ 3 := by
      rw [mul_div_assoc, pow_sub_cancel hx_ne 4 1 (by omega)]
    have hb : 2 * (k : ℝ) * x ^ 9 / x ^ 1 = 2 * (k : ℝ) * x ^ 8 := by
      rw [mul_div_assoc, pow_sub_cancel hx_ne 9 1 (by omega)]
    have hsimp : (x ^ 2 + N ^ C_P * x ^ 3 + 2 * (k : ℝ) * x ^ 8) / (x ^ 1 / 4) =
        4 * x + 4 * N ^ C_P * x ^ 2 + 8 * (k : ℝ) * x ^ 7 :=
      div_eq_of_eq_mul (by positivity) (by ring)
    rw [ha, hb, hsimp]
    have h1 : 192 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 192 * N ^ C_P * N⁻¹ ^ (2 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h3 : 384 * N ^ 1 * N⁻¹ ^ (7 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    rw [hx_pow 7, hx_pow 2, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
    simp only [pow_zero, mul_one, pow_one] at h1 h3
    have hk_x : 8 * (k : ℝ) * N⁻¹ ^ (7 * L) ≤ 8 * N * N⁻¹ ^ (7 * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · change (x ^ 2 + N ^ C_P * x ^ 15 / x ^ 7 + 2 * (k : ℝ) * x ^ 9 / x ^ 7) / (x ^ 1 / 4) <
      (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have ha : N ^ C_P * x ^ 15 / x ^ 7 = N ^ C_P * x ^ 8 := by
      rw [mul_div_assoc, pow_sub_cancel hx_ne 15 7 (by omega)]
    have hb : 2 * (k : ℝ) * x ^ 9 / x ^ 7 = 2 * (k : ℝ) * x ^ 2 := by
      rw [mul_div_assoc, pow_sub_cancel hx_ne 9 7 (by omega)]
    have hsimp : (x ^ 2 + N ^ C_P * x ^ 8 + 2 * (k : ℝ) * x ^ 2) / (x ^ 1 / 4) =
        4 * x + 4 * N ^ C_P * x ^ 7 + 8 * (k : ℝ) * x :=
      div_eq_of_eq_mul (by positivity) (by ring)
    rw [ha, hb, hsimp]
    have h1 : 192 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 192 * N ^ C_P * N⁻¹ ^ (7 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h3 : 384 * N ^ 1 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    rw [hx_pow 7, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
    simp only [pow_zero, mul_one, pow_one] at h1 h3
    have hk_x : 8 * (k : ℝ) * N⁻¹ ^ (1 * L) ≤ 8 * N * N⁻¹ ^ (1 * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · change (x ^ 2 + N ^ C_P * x ^ 15 / x ^ 12) / (x ^ 1 / 4) <
      (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have ha : N ^ C_P * x ^ 15 / x ^ 12 = N ^ C_P * x ^ 3 := by
      rw [mul_div_assoc, pow_sub_cancel hx_ne 15 12 (by omega)]
    have hsimp : (x ^ 2 + N ^ C_P * x ^ 3) / (x ^ 1 / 4) =
        4 * x + 4 * N ^ C_P * x ^ 2 :=
      div_eq_of_eq_mul (by positivity) (by ring)
    rw [ha, hsimp]
    have h1 : 128 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 128 * N ^ C_P * N⁻¹ ^ (2 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    rw [hx_pow 2, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
    simp only [pow_zero, mul_one] at h1
    linarith
  · change x ^ 2 / (x ^ 1 / 4) + (N ^ C_P * x ^ 4 + 20 * (x ^ 17 + (k : ℝ) * x ^ 9)) *
        (4 * x ^ 3 / x ^ 1) <
      (1 / 16 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have ha : x ^ 2 / (x ^ 1 / 4) = 4 * x :=
      div_eq_of_eq_mul (by positivity) (by ring)
    have hb : 4 * x ^ 3 / x ^ 1 = 4 * x ^ 2 := by
      rw [mul_div_assoc, pow_sub_cancel hx_ne 3 1 (by omega)]
    have hsimp : 4 * x + (N ^ C_P * x ^ 4 + 20 * (x ^ 17 + (k : ℝ) * x ^ 9)) * (4 * x ^ 2) =
        4 * x + 4 * N ^ C_P * x ^ 6 + 80 * x ^ 19 + 80 * (k : ℝ) * x ^ 11 := by ring
    rw [ha, hb, hsimp]
    have h1 : 256 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 256 * N ^ C_P * N⁻¹ ^ (6 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h3 : 5120 * N ^ 0 * N⁻¹ ^ (19 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
    have h4 : 5120 * N ^ 1 * N⁻¹ ^ (11 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
    rw [hx_pow 6, hx_pow 19, hx_pow 11, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
    simp only [pow_zero, mul_one, pow_one] at h1 h3 h4
    have hk_x11 : 80 * (k : ℝ) * N⁻¹ ^ (11 * L) ≤ 80 * N * N⁻¹ ^ (11 * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · change N ^ (C_P + 10) * x ^ 4 < x ^ 1 * (x ^ 1 / 4) * x ^ 1
    have hrhs : x ^ 1 * (x ^ 1 / 4) * x ^ 1 = (1 / 4 : ℝ) * N⁻¹ ^ (3 * L) := by
      rw [← hx_pow 3]; ring
    rw [hrhs, hx_pow 4]
    have hlt : 4 * N ^ (C_P + 10) * N⁻¹ ^ (4 * L) < N⁻¹ ^ (3 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ (C_P + 10) * x ^ 15 < x ^ 12 * (x ^ 1 / 4) * x ^ 1
    have hrhs : x ^ 12 * (x ^ 1 / 4) * x ^ 1 = (1 / 4 : ℝ) * N⁻¹ ^ (14 * L) := by
      rw [← hx_pow 14]; ring
    rw [hrhs, hx_pow 15]
    have hlt : 4 * N ^ (C_P + 10) * N⁻¹ ^ (15 * L) < N⁻¹ ^ (14 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ (C_P + 10) * x ^ 15 < x ^ 7 * (x ^ 1 / 4) * x ^ 1
    have hrhs : x ^ 7 * (x ^ 1 / 4) * x ^ 1 = (1 / 4 : ℝ) * N⁻¹ ^ (9 * L) := by
      rw [← hx_pow 9]; ring
    rw [hrhs, hx_pow 15]
    have hlt : 4 * N ^ (C_P + 10) * N⁻¹ ^ (15 * L) < N⁻¹ ^ (9 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change 2 * x ^ 200 * ((1 + 1 / x ^ 12) / (x ^ 1 / 4)) <
      (1 / 100 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have hlhs : 2 * x ^ 200 * ((1 + 1 / x ^ 12) / (x ^ 1 / 4)) =
        8 * x ^ 199 + 8 * x ^ 187 := by
      have h1 : 2 * x ^ 200 * ((1 + 1 / x ^ 12) / (x ^ 1 / 4)) =
          (2 * (x ^ 200 * 1 + x ^ 200 * (1 / x ^ 12))) / (x ^ 1 / 4) := by
        rw [mul_div_assoc', mul_assoc, mul_add]
      have h2 : x ^ 200 * (1 / x ^ 12) = x ^ 188 := by
        rw [mul_one_div, pow_sub_cancel hx_ne 200 12 (by omega)]
      rw [h1, h2, mul_one]
      refine div_eq_of_eq_mul (by positivity) ?_
      have h200 : x ^ 200 = x ^ 199 * x ^ 1 := by rw [← pow_add]
      have h188 : x ^ 188 = x ^ 187 * x ^ 1 := by rw [← pow_add]
      rw [h200, h188]; ring
    rw [hlhs, hx_pow 199, hx_pow 187]
    have hle : N⁻¹ ^ (199 * L) ≤ N⁻¹ ^ (187 * L) :=
      pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
    have hlt : 1600 * N ^ 0 * N⁻¹ ^ (187 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [pow_zero, mul_one] at hlt
    linarith
  · change 2 * x ^ 200 * (1 / (x ^ 1 / 4) + 8 * x ^ 3 / x ^ 1) <
      (1 / 100 : ℝ) * min (a_tol A k j / (k : ℝ)) (eps_g_tol T k)
    have hlhs : 2 * x ^ 200 * (1 / (x ^ 1 / 4) + 8 * x ^ 3 / x ^ 1) =
        8 * x ^ 199 + 16 * x ^ 202 := by
      rw [mul_add]
      have h1 : 2 * x ^ 200 * (1 / (x ^ 1 / 4)) = 8 * x ^ 199 := by
        rw [mul_one_div]
        refine div_eq_of_eq_mul (by positivity) ?_
        have h200 : x ^ 200 = x ^ 199 * x ^ 1 := by rw [← pow_add]
        rw [h200]; ring
      have h2 : 2 * x ^ 200 * (8 * x ^ 3 / x ^ 1) = 16 * x ^ 202 := by
        rw [mul_div_assoc, pow_sub_cancel hx_ne 3 1 (by omega)]
        have h202 : x ^ 202 = x ^ 200 * x ^ 2 := by rw [← pow_add]
        rw [h202]; ring
      rw [h1, h2]
    rw [hlhs, hx_pow 199, hx_pow 202]
    have hle : N⁻¹ ^ (202 * L) ≤ N⁻¹ ^ (199 * L) :=
      pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
    have hlt : 2400 * N ^ 0 * N⁻¹ ^ (199 * L) < N⁻¹ ^ 37 :=
      poly_mul_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [pow_zero, mul_one] at hlt
    linarith

/-- Group 3 of `PrecisionScheduleValid`: placement triggers and local price installations. -/
private lemma placement_triggers_valid_of_exponents {C_P C_2 C_6 A T L K k : ℕ}
    (hL : L = C_P + C_2 + C_6 + 65) (hk : 1 ≤ k) :
    PlacementTriggersValid (mkPrecisionTable A T L K k) C_6 := by
  let N : ℝ := N_prec k
  let x : ℝ := x_prec L k
  have hN_ge : (1000 : ℝ) ≤ N := by
    change (1000 : ℝ) ≤ 1000 * (k : ℝ)
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN_ge
  have hx_pos : 0 < x := pow_pos (inv_pos.mpr hN_pos) L
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_pow : ∀ m : ℕ, x ^ m = N⁻¹ ^ (m * L) := fun m => by
    change (N⁻¹ ^ L) ^ m = N⁻¹ ^ (m * L)
    rw [← pow_mul, mul_comm]
  refine
    { trigger_C_lt_K_tax := ?_
      trigger_C_lt_e_star := ?_
      trigger_F_lt_K_tax := ?_
      trigger_F_lt_e_star := ?_
      q_div_t_C := ?_
      install_comparable := ?_
      eta_div_t_F := ?_
      install_fine := ?_ }
  · change N ^ 20 * x ^ 5 < x ^ 4
    rw [hx_pow 5, hx_pow 4]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (5 * L) < N⁻¹ ^ (4 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 5 < x ^ 1
    rw [hx_pow 5, hx_pow 1]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (5 * L) < N⁻¹ ^ (1 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 16 < x ^ 15
    rw [hx_pow 16, hx_pow 15]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (16 * L) < N⁻¹ ^ (15 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 16 < x ^ 12
    rw [hx_pow 16, hx_pow 12]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (16 * L) < N⁻¹ ^ (12 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change x ^ 6 / x ^ 5 = x
    rw [pow_sub_cancel hx_ne 6 5 (by omega), show 6 - 5 = 1 by rfl, pow_one]
  · change N ^ C_6 * x ^ 6 < x ^ 5
    rw [hx_pow 6, hx_pow 5]
    have hlt : 1 * N ^ C_6 * N⁻¹ ^ (6 * L) < N⁻¹ ^ (5 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change x ^ 17 / x ^ 16 = x
    rw [pow_sub_cancel hx_ne 17 16 (by omega), show 17 - 16 = 1 by rfl, pow_one]
  · change N ^ C_6 * x ^ 17 < x ^ 16
    rw [hx_pow 17, hx_pow 16]
    have hlt : 1 * N ^ C_6 * N⁻¹ ^ (17 * L) < N⁻¹ ^ (16 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith

/-- Group 4 of `PrecisionScheduleValid`: neutral and non-neutral fine-stock inequalities. -/
private lemma fine_stock_schedule_valid_of_exponents {C_P C_2 C_6 A T L K k : ℕ}
    (hL : L = C_P + C_2 + C_6 + 65) (hk : 1 ≤ k) :
    FineStockScheduleValid (mkPrecisionTable A T L K k) C_P C_2 := by
  let N : ℝ := N_prec k
  let x : ℝ := x_prec L k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hN_eq : N = 1000 * (k : ℝ) := rfl
  have hN_ge : (1000 : ℝ) ≤ N := by rw [hN_eq]; linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN_ge
  have hk_lt_N : (k : ℝ) < N := by rw [hN_eq]; linarith
  have hk1_le_N : (k : ℝ) + 1 ≤ N := by rw [hN_eq]; linarith
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hx_pos : 0 < x := pow_pos hinv_pos L
  have hx_pow : ∀ m : ℕ, x ^ m = N⁻¹ ^ (m * L) := fun m => by
    change (N⁻¹ ^ L) ^ m = N⁻¹ ^ (m * L)
    rw [← pow_mul, mul_comm]
  refine
    { neutral_packet_sum := ?_
      alpha_dominates_e_star_N := ?_
      e_back_lt_e_star_N_r_star := ?_
      calibrated_neutral_shortfall := ?_
      u_D_lt_u_fee := ?_
      e_star_D_lt_thresholds := ?_
      calibrated_nonneutral_shortfall := ?_
      last_scale_calibrated_gain := ?_ }
  · change (k : ℝ) * (x ^ 6 / 4 + x ^ 6 / (300 * ((k : ℝ) + 1))) < (1 / 2 : ℝ)
    have hkap : x ^ 6 / (300 * ((k : ℝ) + 1)) ≤ x ^ 6 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hlt : 1 * N ^ 1 * N⁻¹ ^ (6 * L) < N⁻¹ ^ 0 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [one_mul, pow_one, pow_zero] at hlt
    rw [hx_pow 6] at hkap ⊢
    have hkap_k : (k : ℝ) * (N⁻¹ ^ (6 * L) / 4 + N⁻¹ ^ (6 * L) / (300 * ((k : ℝ) + 1))) ≤
        (k : ℝ) * (N⁻¹ ^ (6 * L) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
    have hk_mul : (k : ℝ) * (N⁻¹ ^ (6 * L) / 2) ≤ (N * N⁻¹ ^ (6 * L)) / 2 := by
      have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ N⁻¹ ^ (6 * L) / 2 by positivity)
      linarith
    linarith
  · change N ^ 20 * x ^ 7 < x ^ 6 / (30 * ((k : ℝ) + 1))
    have halpha_ge : (1 / 30 : ℝ) * N⁻¹ ^ (6 * L + 1) ≤ x ^ 6 / (30 * ((k : ℝ) + 1)) := by
      rw [hx_pow 6, pow_succ]
      have hr : N⁻¹ ^ (6 * L) / (30 * ((k : ℝ) + 1)) =
          (1 / 30 : ℝ) * (N⁻¹ ^ (6 * L) * ((k : ℝ) + 1)⁻¹) := by
        conv_lhs => rw [div_eq_mul_inv, mul_inv]
        ring
      rw [hr]
      have hinv_k1 : N⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hk1_le_N
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinv_k1 (by positivity)) (by norm_num)
    rw [hx_pow 7]
    have hlt : 30 * N ^ 20 * N⁻¹ ^ (7 * L) < N⁻¹ ^ (6 * L + 1) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 9 < x ^ 7 * (x ^ 1 / 4)
    have hrhs : x ^ 7 * (x ^ 1 / 4) = (1 / 4 : ℝ) * N⁻¹ ^ (8 * L) := by
      rw [← hx_pow 8]; ring
    rw [hrhs, hx_pow 9]
    have hlt : 4 * N ^ 20 * N⁻¹ ^ (9 * L) < N⁻¹ ^ (8 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change (k : ℝ) * (N ^ C_P * x ^ 16 + 4 * x ^ 7 + 2 * (k : ℝ) * x ^ 9) <
      (x ^ 6 / (30 * ((k : ℝ) + 1))) / 4
    have halpha4_ge : (1 / 120 : ℝ) * N⁻¹ ^ (6 * L + 1) ≤ (x ^ 6 / (30 * ((k : ℝ) + 1))) / 4 := by
      rw [hx_pow 6, pow_succ, div_div]
      have h30 : 30 * ((k : ℝ) + 1) * 4 ≤ 120 * N := by linarith
      have : N⁻¹ ^ (6 * L) / (120 * N) ≤ N⁻¹ ^ (6 * L) / (30 * ((k : ℝ) + 1) * 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h30
      have heq : (1 / 120 : ℝ) * (N⁻¹ ^ (6 * L) * N⁻¹) = N⁻¹ ^ (6 * L) / (120 * N) := by
        (conv_rhs => rw [div_eq_mul_inv, mul_inv]); ring
      linarith
    have h1 : 360 * N ^ (C_P + 1) * N⁻¹ ^ (16 * L) < N⁻¹ ^ (6 * L + 1) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 1440 * N ^ 1 * N⁻¹ ^ (7 * L) < N⁻¹ ^ (6 * L + 1) :=
      poly_mul_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
    have h3 : 720 * N ^ 2 * N⁻¹ ^ (9 * L) < N⁻¹ ^ (6 * L + 1) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have hlhs_le : (k : ℝ) * (N ^ C_P * x ^ 16 + 4 * x ^ 7 + 2 * (k : ℝ) * x ^ 9) ≤
        N ^ (C_P + 1) * N⁻¹ ^ (16 * L) + 4 * N ^ 1 * N⁻¹ ^ (7 * L) + 2 * N ^ 2 * N⁻¹ ^ (9 * L) := by
      rw [hx_pow 16, hx_pow 7, hx_pow 9, pow_succ', pow_one, sq]
      have ha : (k : ℝ) * (N ^ C_P * N⁻¹ ^ (16 * L)) ≤ N * N ^ C_P * N⁻¹ ^ (16 * L) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)
      have hb : (k : ℝ) * (4 * N⁻¹ ^ (7 * L)) ≤ 4 * N * N⁻¹ ^ (7 * L) := by
        have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ 4 * N⁻¹ ^ (7 * L) by positivity)
        linarith
      have hc : (k : ℝ) * (2 * (k : ℝ) * N⁻¹ ^ (9 * L)) ≤ 2 * (N * N) * N⁻¹ ^ (9 * L) := by
        have hkk : (k : ℝ) * (k : ℝ) ≤ N * N := mul_le_mul hk_lt_N.le hk_lt_N.le hk_pos.le hN_pos.le
        have := mul_le_mul_of_nonneg_right hkk (show 0 ≤ 2 * N⁻¹ ^ (9 * L) by positivity)
        linarith
      linarith
    linarith
  · change N ^ 10 * (k : ℝ) ^ 4 * x ^ 11 < x ^ 10 / N ^ 6
    have hrhs : x ^ 10 / N ^ 6 = N⁻¹ ^ (10 * L + 6) := by
      rw [hx_pow 10, inv_pow_div_pow]
    rw [hrhs, hx_pow 11]
    have hk4 : (k : ℝ) ^ 4 ≤ N ^ 4 := pow_le_pow_left₀ hk_pos.le hk_lt_N.le 4
    have hle : N ^ 10 * (k : ℝ) ^ 4 * N⁻¹ ^ (11 * L) ≤ 1 * N ^ 14 * N⁻¹ ^ (11 * L) := by
      have : N ^ 10 * (k : ℝ) ^ 4 ≤ 1 * N ^ 14 := by
        calc N ^ 10 * (k : ℝ) ^ 4 ≤ N ^ 10 * N ^ 4 := mul_le_mul_of_nonneg_left hk4 (by positivity)
          _ = 1 * N ^ 14 := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hlt : 1 * N ^ 14 * N⁻¹ ^ (11 * L) < N⁻¹ ^ (10 * L + 6) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 12 <
      min (x ^ 11) (min (x ^ 10 / N ^ 14) ((x ^ 10 / N ^ 6) / N ^ C_2))
    rw [lt_min_iff, lt_min_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx_pow 12, hx_pow 11]
      have hlt : 1 * N ^ 20 * N⁻¹ ^ (12 * L) < N⁻¹ ^ (11 * L) :=
        poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
      linarith
    · have hrhs : x ^ 10 / N ^ 14 = N⁻¹ ^ (10 * L + 14) := by
        rw [hx_pow 10, inv_pow_div_pow]
      rw [hrhs, hx_pow 12]
      have hlt : 1 * N ^ 20 * N⁻¹ ^ (12 * L) < N⁻¹ ^ (10 * L + 14) :=
        poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
      linarith
    · have hrhs : (x ^ 10 / N ^ 6) / N ^ C_2 = N⁻¹ ^ (10 * L + 6 + C_2) := by
        rw [hx_pow 10, inv_pow_div_pow, inv_pow_div_pow]
      rw [hrhs, hx_pow 12]
      have hlt : 1 * N ^ 20 * N⁻¹ ^ (12 * L) < N⁻¹ ^ (10 * L + 6 + C_2) :=
        poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
      linarith
  · change (k : ℝ) * (N ^ C_P * x ^ 16 + 4 * x ^ 12) < (x ^ 10 / N ^ 14) / 4
    have hrhs : (x ^ 10 / N ^ 14) / 4 = (1 / 4 : ℝ) * N⁻¹ ^ (10 * L + 14) := by
      have h0 : x ^ 10 / N ^ 14 = N⁻¹ ^ (10 * L + 14) := by
        rw [hx_pow 10, inv_pow_div_pow]
      rw [h0]; ring
    rw [hrhs, hx_pow 16, hx_pow 12]
    have h1 : 8 * N ^ (C_P + 1) * N⁻¹ ^ (16 * L) < N⁻¹ ^ (10 * L + 14) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 32 * N ^ 1 * N⁻¹ ^ (12 * L) < N⁻¹ ^ (10 * L + 14) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have ha : (k : ℝ) * (N ^ C_P * N⁻¹ ^ (16 * L)) ≤ N ^ (C_P + 1) * N⁻¹ ^ (16 * L) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)) (by positivity)
    have hb : (k : ℝ) * (4 * N⁻¹ ^ (12 * L)) ≤ 4 * N ^ 1 * N⁻¹ ^ (12 * L) := by
      rw [pow_one]
      have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ 4 * N⁻¹ ^ (12 * L) by positivity)
      linarith
    linarith
  · change (k : ℝ) * N ^ C_P * x ^ 16 < x ^ 6 / (32 * N ^ 10)
    have hrhs : x ^ 6 / (32 * N ^ 10) = (1 / 32 : ℝ) * N⁻¹ ^ (6 * L + 10) := by
      have h0 : x ^ 6 / N ^ 10 = N⁻¹ ^ (6 * L + 10) := by
        rw [hx_pow 6, inv_pow_div_pow]
      have h1 : x ^ 6 / (32 * N ^ 10) = (x ^ 6 / N ^ 10) / 32 := by
        rw [div_div, mul_comm]
      rw [h1, h0]; ring
    rw [hrhs, hx_pow 16]
    have h1 : 32 * N ^ (C_P + 1) * N⁻¹ ^ (16 * L) < N⁻¹ ^ (6 * L + 10) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have ha : (k : ℝ) * N ^ C_P * N⁻¹ ^ (16 * L) ≤ N ^ (C_P + 1) * N⁻¹ ^ (16 * L) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)) (by positivity)
    linarith

/-- Group 5 of `PrecisionScheduleValid`: calibrated comparable shortfall, one-piece stage, and
share/atom tolerances `ω, δ_raw, δ`. -/
private lemma calibrated_and_share_valid_of_exponents {C_P C_2 C_6 A T L K k : ℕ}
    (hT : T = 35) (hL : L = C_P + C_2 + C_6 + 65) (hk : 1 ≤ k) :
    CalibratedAndShareValid (mkPrecisionTable A T L K k) C_P := by
  let N : ℝ := N_prec k
  let x : ℝ := x_prec L k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hN_eq : N = 1000 * (k : ℝ) := rfl
  have hN_ge : (1000 : ℝ) ≤ N := by rw [hN_eq]; linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN_ge
  have hk_lt_N : (k : ℝ) < N := by rw [hN_eq]; linarith
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hx_eq : x = N⁻¹ ^ L := rfl
  have hx_pos : 0 < x := pow_pos hinv_pos L
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_lt_one : x < 1 :=
    pow_lt_one₀ hinv_pos.le (inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) hN_ge)) (by omega)
  have hx_pow : ∀ m : ℕ, x ^ m = N⁻¹ ^ (m * L) := fun m => by
    rw [hx_eq, ← pow_mul, mul_comm]
  refine
    { calibrated_comparable_shortfall := ?_
      calibrated_comparable_subsidy := ?_
      one_piece_aux_demand := ?_
      one_piece_K_tax_e_out_inv := ?_
      one_piece_nonpendant_ratio := ?_
      one_piece_backup_error := ?_
      one_piece_subsidy := ?_
      omega_lt_fine_share := ?_
      omega_lt_comp_share := ?_
      omega_lt_e_star_D_sq := ?_
      delta_raw_lt_F_eta_K_tax := ?_
      delta_raw_lt_q_F_tau_0 := ?_ }
  · change (k : ℝ) * (N ^ C_P * x ^ 5 + 4 * x ^ 1 + (k : ℝ) * x ^ 6) < N⁻¹ ^ 14
    rw [hx_pow 5, hx_pow 1, hx_pow 6]
    have h1 : 3 * N ^ (C_P + 1) * N⁻¹ ^ (5 * L) < N⁻¹ ^ 14 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 12 * N ^ 1 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 14 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h3 : 3 * N ^ 2 * N⁻¹ ^ (6 * L) < N⁻¹ ^ 14 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have ha : (k : ℝ) * (N ^ C_P * N⁻¹ ^ (5 * L)) ≤ N ^ (C_P + 1) * N⁻¹ ^ (5 * L) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)) (by positivity)
    have hb : (k : ℝ) * (4 * N⁻¹ ^ (1 * L)) ≤ 4 * N ^ 1 * N⁻¹ ^ (1 * L) := by
      rw [pow_one]
      have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ 4 * N⁻¹ ^ (1 * L) by positivity)
      linarith
    have hc : (k : ℝ) * ((k : ℝ) * N⁻¹ ^ (6 * L)) ≤ N ^ 2 * N⁻¹ ^ (6 * L) := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hk_lt_N.le hk_lt_N.le hk_pos.le hN_pos.le) (by positivity)
    linarith
  · change (k : ℝ) * (N⁻¹ ^ 14 + x ^ 17 / (1000 * (k : ℝ) ^ 2)) < (1 / 4 : ℝ)
    have hh : x ^ 17 / (1000 * (k : ℝ) ^ 2) ≤ N⁻¹ ^ (17 * L) := by
      rw [hx_pow 17]; exact div_le_self (by positivity) (by nlinarith)
    have h1 : 8 * N ^ 1 * N⁻¹ ^ 14 < N⁻¹ ^ 0 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 8 * N ^ 1 * N⁻¹ ^ (17 * L) < N⁻¹ ^ 0 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [pow_one, pow_zero] at h1 h2
    have ha : (k : ℝ) * N⁻¹ ^ 14 ≤ N * N⁻¹ ^ 14 := mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)
    have hb : (k : ℝ) * (x ^ 17 / (1000 * (k : ℝ) ^ 2)) ≤ N * N⁻¹ ^ (17 * L) :=
      mul_le_mul hk_lt_N.le hh (by positivity) hN_pos.le
    linarith
  · change 2 * (x ^ 15)⁻¹ * x ^ 100 ≤ F_slot k / (100 * (k : ℝ))
    have hlhs : 2 * (x ^ 15)⁻¹ * x ^ 100 = 2 * N ^ 0 * N⁻¹ ^ (85 * L) := by
      rw [mul_assoc, inv_pow_mul_pow hx_ne 100 15 (by omega),
        show 100 - 15 = 85 by rfl, hx_pow 85, pow_zero, mul_one]
    have hrhs : N⁻¹ ^ 4 ≤ F_slot k / (100 * (k : ℝ)) := by
      unfold F_slot
      change N⁻¹ ^ 4 ≤ N⁻¹ ^ 3 / (100 * (k : ℝ))
      rw [pow_succ, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [hN_eq]; linarith)
    rw [hlhs]
    exact le_of_lt (lt_of_lt_of_le (poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num)
      (by omega)) hrhs)
  · change ((x ^ 15)⁻¹ * x ^ 9)⁻¹ = x ^ 6
    rw [mul_inv, inv_inv, mul_comm, inv_pow_mul_pow hx_ne 15 9 (by omega)]
  · change 2 * x ^ 10 / x ^ 9 + 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44 < (1 / 1000 : ℝ)
    have hsimp : 2 * x ^ 10 / x ^ 9 + 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44 =
        2 * x + 2 * x ^ 39 := by
      have ha : 2 * x ^ 10 / x ^ 9 = 2 * x := by
        rw [mul_div_assoc, pow_sub_cancel hx_ne 10 9 (by omega), show 10 - 9 = 1 by rfl, pow_one]
      have hb : 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44 = 2 * x ^ 39 := by
        have h54 : x ^ 10 * x ^ 44 = x ^ 54 := by rw [← pow_add]
        calc 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44
            = 2 * ((x ^ 15)⁻¹ * (x ^ 10 * x ^ 44)) := by ring
          _ = 2 * x ^ 39 := by rw [h54, inv_pow_mul_pow hx_ne 54 15 (by omega)]
      rw [ha, hb]
    rw [hsimp, hx_pow 39, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
    have h1 : 4 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 1 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 4 * N ^ 0 * N⁻¹ ^ (39 * L) < N⁻¹ ^ 1 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have hinv_le : N⁻¹ ≤ (1 / 1000 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hN_ge
    simp only [pow_zero, mul_one, pow_one] at h1 h2
    linarith
  · change 2 * x ^ 17 ≤ (x ^ 15 / (20000 * (k : ℝ))) / 100
    have hrhs : (1 / 2000 : ℝ) * N⁻¹ ^ (15 * L + 1) = (x ^ 15 / (20000 * (k : ℝ))) / 100 := by
      have h20k : (20000 : ℝ) * (k : ℝ) = 20 * N := by rw [hN_eq]; ring
      have h0 : x ^ 15 / N = N⁻¹ ^ (15 * L + 1) := by
        rw [hx_pow 15, pow_succ, div_eq_mul_inv]
      rw [h20k, show x ^ 15 / (20 * N) = (x ^ 15 / N) / 20 by rw [div_div, mul_comm], h0]
      ring
    rw [← hrhs, hx_pow 17]
    have hlt : 4000 * N ^ 0 * N⁻¹ ^ (17 * L) < N⁻¹ ^ (15 * L + 1) :=
      poly_mul_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [pow_zero, mul_one] at hlt
    linarith
  · change (k : ℝ) ^ 3 * (x ^ 15 + 2 * x ^ 17 +
        10 * (x ^ 12 + (k : ℝ) * x ^ 1 + N ^ C_P * x ^ 15) + x ^ 15 / (20000 * (k : ℝ))) <
      (1 / 4 : ℝ)
    have hk3 : (k : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hk_pos.le hk_lt_N.le 3
    have hinside : x ^ 15 + 2 * x ^ 17 +
        10 * (x ^ 12 + (k : ℝ) * x ^ 1 + N ^ C_P * x ^ 15) + x ^ 15 / (20000 * (k : ℝ)) ≤
        24 * N * x + 10 * N ^ C_P * x ^ 15 := by
      rw [pow_one]
      have hx15 : x ^ 15 ≤ x := pow_le_of_le_one hx_pos.le hx_lt_one.le (by omega)
      have hx17 : x ^ 17 ≤ x := pow_le_of_le_one hx_pos.le hx_lt_one.le (by omega)
      have hx12 : x ^ 12 ≤ x := pow_le_of_le_one hx_pos.le hx_lt_one.le (by omega)
      have hlam : x ^ 15 / (20000 * (k : ℝ)) ≤ x :=
        le_trans (div_le_self (by positivity) (by linarith)) hx15
      have hx_le_Nx : x ≤ N * x := by nlinarith
      have hkx_le_Nx : (k : ℝ) * x ≤ N * x := mul_le_mul_of_nonneg_right hk_lt_N.le hx_pos.le
      linarith
    have h1 : 192 * N ^ 4 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 0 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    have h2 : 80 * N ^ (C_P + 3) * N⁻¹ ^ (15 * L) < N⁻¹ ^ 0 :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    simp only [pow_zero] at h1 h2
    have hprod : (k : ℝ) ^ 3 * (x ^ 15 + 2 * x ^ 17 +
        10 * (x ^ 12 + (k : ℝ) * x ^ 1 + N ^ C_P * x ^ 15) + x ^ 15 / (20000 * (k : ℝ))) ≤
        24 * N ^ 4 * N⁻¹ ^ (1 * L) + 10 * N ^ (C_P + 3) * N⁻¹ ^ (15 * L) := by
      calc (k : ℝ) ^ 3 * (x ^ 15 + 2 * x ^ 17 +
            10 * (x ^ 12 + (k : ℝ) * x ^ 1 + N ^ C_P * x ^ 15) + x ^ 15 / (20000 * (k : ℝ)))
          ≤ N ^ 3 * (24 * N * x + 10 * N ^ C_P * x ^ 15) :=
            mul_le_mul hk3 hinside (by positivity) (by positivity)
        _ = 24 * N ^ 4 * N⁻¹ ^ (1 * L) + 10 * N ^ (C_P + 3) * N⁻¹ ^ (15 * L) := by
            rw [hx_pow 15, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq], pow_add]; ring
    linarith
  · change N ^ 20 * x ^ 44 < x ^ 12 * x ^ 16 * x ^ 15
    have hrhs : x ^ 12 * x ^ 16 * x ^ 15 = N⁻¹ ^ (43 * L) := by
      rw [← hx_pow 43]; ring
    rw [hrhs, hx_pow 44]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (44 * L) < N⁻¹ ^ (43 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 44 < x ^ 1 * x ^ 5 * x ^ 4
    have hrhs : x ^ 1 * x ^ 5 * x ^ 4 = N⁻¹ ^ (10 * L) := by
      rw [← hx_pow 10]; ring
    rw [hrhs, hx_pow 44]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (44 * L) < N⁻¹ ^ (10 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 44 < (x ^ 12) ^ 2
    have hrhs : (x ^ 12) ^ 2 = N⁻¹ ^ (24 * L) := by
      rw [← hx_pow 24]; ring
    rw [hrhs, hx_pow 44]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (44 * L) < N⁻¹ ^ (24 * L) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 100 < F_slot k * x ^ 17 * x ^ 15
    have hrhs : F_slot k * x ^ 17 * x ^ 15 = N⁻¹ ^ (32 * L + 3) := by
      unfold F_slot
      change N⁻¹ ^ 3 * x ^ 17 * x ^ 15 = N⁻¹ ^ (32 * L + 3)
      have : x ^ 17 * x ^ 15 = N⁻¹ ^ (32 * L) := by rw [← hx_pow 32]; ring
      rw [mul_assoc, this, pow_add, mul_comm]
    rw [hrhs, hx_pow 100]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (100 * L) < N⁻¹ ^ (32 * L + 3) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith
  · change N ^ 20 * x ^ 100 < x ^ 6 * F_slot k * tau_0_tol T k
    have hrhs : x ^ 6 * F_slot k * tau_0_tol T k = N⁻¹ ^ (6 * L + 3 + T) := by
      unfold F_slot tau_0_tol
      change x ^ 6 * N⁻¹ ^ 3 * N⁻¹ ^ T = N⁻¹ ^ (6 * L + 3 + T)
      rw [hx_pow 6, pow_add, pow_add]
    rw [hrhs, hx_pow 100]
    have hlt : 1 * N ^ 20 * N⁻¹ ^ (100 * L) < N⁻¹ ^ (6 * L + 3 + T) :=
      poly_mul_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
    linarith

/-- Parametric proof of `PrecisionScheduleValid` keeping `A, T, L : ℕ` as opaque variables (avoiding
kernel power unfolding on `L = C_P + C_2 + C_6 + 65`). -/
lemma precision_schedule_valid_of_exponents {C_P C_2 C_6 A T L K k j : ℕ}
    (hA : A = 20) (hT : T = 35) (hL : L = C_P + C_2 + C_6 + 65)
    (hK : 25600 ^ 50 ≤ K) (hk1 : K / 2 < k) (_hk2 : k ≤ K)
    (hj1 : 1 ≤ j) (hjH : j ≤ H_levels K + 1) :
    PrecisionScheduleValid C_P C_2 C_6 A T L K k j :=
  { depth := depth_schedule_valid_of_exponents hA hT (by omega) hK hk1 hj1 hjH
    restoration := return_restoration_valid_of_exponents hA hT hL hK hk1 hjH
    triggers := placement_triggers_valid_of_exponents hL (by omega)
    fineStock := fine_stock_schedule_valid_of_exponents hL (by omega)
    calibratedShare := calibrated_and_share_valid_of_exponents hT hL (by omega) }

/-- **Master Appendix G.2 & G.4 Uniform Precision Theorem (pp. 62–65, lines 2972–3147)**:
Given arbitrary polynomial exponents `C_P, C_2, C_6 : ℕ`, the explicit depth-independent integers
`A = 20`, `T = 35`, and `L = C_P + C_2 + C_6 + 65` satisfy every inequality of Sections F.4, F.5,
G.2, G.3, and G.4 simultaneously across all depths `1 ≤ j ≤ H_levels K + 1` and all phase
populations `K / 2 < k ≤ K` above `K_0 = 25600 ^ 50`. -/
theorem exists_uniform_precision_schedule (C_P C_2 C_6 : ℕ) :
    ∃ (A T L K_0 : ℕ), 2 ≤ K_0 ∧ A = 20 ∧ T = 35 ∧ L = C_P + C_2 + C_6 + 65 ∧
      ∀ ⦃K k j : ℕ⦄, K_0 ≤ K → K / 2 < k → k ≤ K → 1 ≤ j → j ≤ H_levels K + 1 →
        PrecisionScheduleValid C_P C_2 C_6 A T L K k j := by
  refine ⟨20, 35, C_P + C_2 + C_6 + 65, 25600 ^ 50, by norm_num, rfl, rfl, rfl, ?_⟩
  intro K k j hK hk1 hk2 hj1 hjH
  exact precision_schedule_valid_of_exponents rfl rfl rfl hK hk1 hk2 hj1 hjH

/-! ## Part 4: Section 3.5 Phase, Sparse-Bottom, and Division-Tree $O(n^3)$ Summation Lemmas -/

/-! ### Sparse-Bottom `Δ < m_H` Edge-Decay & `w_{H+1}` Complexity Bounds (lines 950–958) -/

/-- At every phase size `K`, the first genuine sparse entrance has `500 * A_H ≤ K^2` incidences
(since `H_levels K ≥ 1` and `128^5 > 500`, Section 3.5, p. 19, line 952). -/
lemma five_hundred_A_budget_H_le_sq (K : ℕ) :
    500 * A_budget K (H_levels K) ≤ (K : ℝ) ^ 2 := by
  unfold A_budget T_scale
  have h1 : (500 : ℝ) ≤ (128 : ℝ) ^ (5 * H_levels K) := by
    calc (500 : ℝ) ≤ (128 : ℝ) ^ (5 * 1) := by norm_num
      _ ≤ (128 : ℝ) ^ (5 * H_levels K) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 5 (one_le_H_levels K))
  push_cast
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc 500 * (K : ℝ) ^ 2
      ≤ (128 : ℝ) ^ (5 * H_levels K) * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = (K : ℝ) ^ 2 * (128 : ℝ) ^ (5 * H_levels K) := mul_comm _ _

/-- **Sparse-Bottom Exponential Edge-Decay Bound (Section 3.5, p. 19, lines 955–956)**:
If an edge-count sequence `e : ℕ → ℝ` starts at `e 0 ≤ K^2` (e.g., `e 0 ≤ 500 * A_H ≤ K^2`),
never increases (`e (t + 1) ≤ e t`), and has a set `B_steps ⊆ range T_steps` of `Δ < m_H` sparse
batches each multiplying `e` by `≤ (1 - c / K)` (`0 < c`) while `1 ≤ e T_steps` remains at the end,
then `B_steps.card ≤ (2 / c) * K * log(2K)`. -/
theorem sparse_bottom_edge_decay_card_le
    {K T_steps : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc : 0 < c)
    (e : ℕ → ℝ) (B_steps : Finset ℕ)
    (hB_sub : B_steps ⊆ Finset.range T_steps)
    (he0 : e 0 ≤ (K : ℝ) ^ 2)
    (hmono : ∀ t < T_steps, e (t + 1) ≤ e t)
    (hdecay : ∀ t ∈ B_steps, e (t + 1) ≤ (1 - c / (K : ℝ)) * e t)
    (hend : 1 ≤ e T_steps) :
    (B_steps.card : ℝ) ≤ (2 / c) * (K : ℝ) * Real.log (2 * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog_pos : 0 < Real.log (2 * (K : ℝ)) :=
    Real.log_pos (by have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK; linarith)
  by_cases hB_empty : B_steps = ∅
  · rw [hB_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · -- Since B_steps is nonempty and `1 ≤ e T_steps`, we must have `1 - c / K > 0`
    obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB_empty
    have ht₀_lt : t₀ < T_steps := Finset.mem_range.mp (hB_sub ht₀)
    have hmono_le : ∀ a b : ℕ, a ≤ b → b ≤ T_steps → e b ≤ e a := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m _ ih =>
          intro hm
          exact le_trans (hmono m (Nat.lt_of_succ_le hm)) (ih (Nat.le_of_succ_le hm))
    have het_ge_end : ∀ t ≤ T_steps, e T_steps ≤ e t :=
      fun t ht => hmono_le t T_steps ht le_rfl
    have het₀_pos : 0 < e t₀ := lt_of_lt_of_le zero_lt_one (le_trans hend (het_ge_end t₀ ht₀_lt.le))
    have het₀1_pos : 0 < e (t₀ + 1) :=
      lt_of_lt_of_le zero_lt_one (le_trans hend (het_ge_end (t₀ + 1) ht₀_lt))
    have hfac_pos : 0 < 1 - c / (K : ℝ) := by
      by_contra hnp
      have hnp' : 1 - c / (K : ℝ) ≤ 0 := le_of_not_gt hnp
      have : e (t₀ + 1) ≤ 0 :=
        le_trans (hdecay t₀ ht₀) (mul_nonpos_of_nonpos_of_nonneg hnp' het₀_pos.le)
      linarith
    -- Induction on `n ≤ T_steps`: `e n ≤ (1 - c / K) ^ (B_steps.filter (· < n)).card * e 0`
    have hind : ∀ n ≤ T_steps,
        e n ≤ (1 - c / (K : ℝ)) ^ (B_steps.filter (· < n)).card * e 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          have hm' : m ≤ T_steps := Nat.le_of_succ_le hm
          have ih_m := ih hm'
          by_cases hmem : m ∈ B_steps
          · have hfilt : B_steps.filter (· < m + 1) = insert m (B_steps.filter (· < m)) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hxB, hxl⟩
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxl) with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨hxB, hlt⟩
              · rintro (rfl | ⟨hxB, hlt⟩)
                · exact ⟨hmem, Nat.lt_succ_self _⟩
                · exact ⟨hxB, Nat.lt_succ_of_lt hlt⟩
            have hnot : m ∉ B_steps.filter (· < m) := by simp
            rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ', mul_assoc]
            exact le_trans (hdecay m hmem) (mul_le_mul_of_nonneg_left ih_m hfac_pos.le)
          · have hfilt : B_steps.filter (· < m + 1) = B_steps.filter (· < m) := by
              ext x
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hxB, hxl⟩
                refine ⟨hxB, ?_⟩
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxl) with rfl | hlt
                · exact False.elim (hmem hxB)
                · exact hlt
              · rintro ⟨hxB, hlt⟩
                exact ⟨hxB, Nat.lt_succ_of_lt hlt⟩
            rw [hfilt]
            exact le_trans (hmono m (Nat.lt_of_succ_le hm)) ih_m
    have hT := hind T_steps le_rfl
    have hfilt_all : B_steps.filter (· < T_steps) = B_steps :=
      Finset.filter_eq_self.mpr fun x hx => Finset.mem_range.mp (hB_sub hx)
    rw [hfilt_all] at hT
    -- Bound `(1 - c / K)^S ≤ exp(- S * c / K)`
    have hexp_bound : (1 - c / (K : ℝ)) ^ B_steps.card ≤
        Real.exp (- (B_steps.card : ℝ) * c / (K : ℝ)) := by
      have h1 : 1 - c / (K : ℝ) ≤ Real.exp (- (c / (K : ℝ))) := by
        have := Real.add_one_le_exp (- (c / (K : ℝ)))
        linarith
      calc (1 - c / (K : ℝ)) ^ B_steps.card
          ≤ (Real.exp (- (c / (K : ℝ)))) ^ B_steps.card :=
            pow_le_pow_left₀ hfac_pos.le h1 _
        _ = Real.exp (- (B_steps.card : ℝ) * c / (K : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
    have he0_pos : 0 ≤ e 0 := le_trans zero_le_one (le_trans hend (het_ge_end 0 (Nat.zero_le _)))
    have h1_le : 1 ≤ Real.exp (- (B_steps.card : ℝ) * c / (K : ℝ)) * (K : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ e T_steps := hend
        _ ≤ (1 - c / (K : ℝ)) ^ B_steps.card * e 0 := hT
        _ ≤ Real.exp (- (B_steps.card : ℝ) * c / (K : ℝ)) * (K : ℝ) ^ 2 :=
            mul_le_mul hexp_bound he0 (by positivity) (Real.exp_pos _).le
    have hexp_le_2K2 : Real.exp ((B_steps.card : ℝ) * c / (K : ℝ)) ≤ (2 * (K : ℝ)) ^ 2 := by
      have hpos_exp : 0 < Real.exp ((B_steps.card : ℝ) * c / (K : ℝ)) := Real.exp_pos _
      have hneg_eq : Real.exp (- (B_steps.card : ℝ) * c / (K : ℝ)) =
          (Real.exp ((B_steps.card : ℝ) * c / (K : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg_eq] at h1_le
      have hm := mul_le_mul_of_nonneg_left h1_le hpos_exp.le
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos_exp.ne', one_mul] at hm
      have hK_le_2K : (K : ℝ) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 := by nlinarith
      exact le_trans hm hK_le_2K
    have hlog_le : (B_steps.card : ℝ) * c / (K : ℝ) ≤ 2 * Real.log (2 * (K : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) hexp_le_2K2
      rw [Real.log_exp, Real.log_pow] at this
      norm_num at this
      exact this
    have hmul_le := (div_le_iff₀ hK_pos).mp hlog_le
    have hmul_le' : (B_steps.card : ℝ) * c ≤ 2 * (K : ℝ) * Real.log (2 * (K : ℝ)) := by linarith
    have hdiv_c : (B_steps.card : ℝ) ≤ 2 * (K : ℝ) * Real.log (2 * (K : ℝ)) / c :=
      (le_div_iff₀ hc).mpr hmul_le'
    calc (B_steps.card : ℝ)
        ≤ 2 * (K : ℝ) * Real.log (2 * (K : ℝ)) / c := hdiv_c
      _ = (2 / c) * (K : ℝ) * Real.log (2 * (K : ℝ)) := by ring

/-- Sparse-bottom batch count bound allowing the final step to empty the graph (`e ≥ 0` everywhere,
with `1 ≤ e t` before every `t ∈ B_steps`): at most `(2 / c + 2) * K * log(2K)` such batches occur. -/
theorem sparse_bottom_edge_decay_with_final_step
    {K T_steps : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc : 0 < c)
    (e : ℕ → ℝ) (B_steps : Finset ℕ)
    (hB_sub : B_steps ⊆ Finset.range T_steps)
    (he0 : e 0 ≤ (K : ℝ) ^ 2)
    (hmono : ∀ t < T_steps, e (t + 1) ≤ e t)
    (hdecay : ∀ t ∈ B_steps, e (t + 1) ≤ (1 - c / (K : ℝ)) * e t)
    (hpre_one : ∀ t ∈ B_steps, 1 ≤ e t) :
    (B_steps.card : ℝ) ≤ (2 / c + 2) * (K : ℝ) * Real.log (2 * (K : ℝ)) := by
  have hK1_r : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hlog_ge_half : (1 : ℝ) / 2 ≤ Real.log (2 * (K : ℝ)) :=
    le_trans half_lt_log_two.le (Real.log_le_log (by norm_num) (by linarith))
  have h1_le_2Klog : (1 : ℝ) ≤ 2 * (K : ℝ) * Real.log (2 * (K : ℝ)) := by nlinarith
  by_cases hne : B_steps.Nonempty
  · set t_max : ℕ := B_steps.max' hne
    have ht_max_mem : t_max ∈ B_steps := Finset.max'_mem B_steps hne
    have ht_max_lt : t_max < T_steps := Finset.mem_range.mp (hB_sub ht_max_mem)
    set B' : Finset ℕ := B_steps.erase t_max
    have hB'_sub : B' ⊆ Finset.range t_max := by
      intro t ht
      rcases Finset.mem_erase.mp ht with ⟨hne_t, htB⟩
      have hle : t ≤ t_max := Finset.le_max' B_steps t htB
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne_t)
    have hB'_card := sparse_bottom_edge_decay_card_le hK hc e B' hB'_sub he0
      (fun t ht => hmono t (lt_trans ht ht_max_lt))
      (fun t ht => hdecay t (Finset.mem_of_mem_erase ht))
      (hpre_one t_max ht_max_mem)
    have hcard_eq : (B_steps.card : ℝ) = (B'.card : ℝ) + 1 := by
      have := Finset.card_erase_add_one ht_max_mem
      exact_mod_cast this.symm
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 < 2 / c + 2 := by positivity
    positivity

/-- Sparse-bottom weight bound `w_{H+1} ≤ C * K^2 / (log(2K))^3` for `K ≥ 2` and `C ≥ 0`
(Section 3.5, p. 19, line 957). -/
lemma w_charge_sparse_bottom_le {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 2 ≤ K) :
    w_charge C K (H_levels K + 1) ≤ C * (K : ℝ) ^ 2 / (Real.log (2 * (K : ℝ))) ^ 3 := by
  unfold w_charge
  simp only [Nat.add_sub_cancel]
  have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  have hlog_pos : 0 < Real.log (2 * (K : ℝ)) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K))
  have hpow : (Real.log (2 * (K : ℝ))) ^ 3 ≤ (128 : ℝ) ^ (3 * H_levels K) := by
    rw [mul_comm 3 (H_levels K), pow_mul]
    exact pow_le_pow_left₀ hlog_pos.le (log_two_mul_le_pow_H_levels (le_trans (by norm_num) hK)) 3
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlog_pos 3) hpow

/-- **Sparse-Bottom Total Charge Bound (Section 3.5, p. 19, line 957)**:
For ALL `K ≥ 1` and `C ≥ 0`, `(K * log(2K)) * w_{H+1} ≤ C * K^3`. -/
theorem sparse_bottom_log_mul_w_charge_le_cubic {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) * Real.log (2 * (K : ℝ))) * w_charge C K (H_levels K + 1) ≤ C * (K : ℝ) ^ 3 := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp only [Nat.cast_one, one_mul, mul_one, one_pow]
    unfold w_charge
    simp only [Nat.add_sub_cancel, Nat.cast_one, one_pow, mul_one]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hdiv : C / (128 : ℝ) ^ (3 * H_levels 1) ≤ C :=
      div_le_self hC (one_le_pow₀ (by norm_num))
    calc Real.log 2 * (C / (128 : ℝ) ^ (3 * H_levels 1))
        ≤ 1 * C := mul_le_mul hlog2 hdiv (by positivity) zero_le_one
      _ = C := one_mul C
  · have hK2' : 2 ≤ K := hK2
    have h2K : (4 : ℝ) ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2'
      linarith
    have hlog_gt_one : 1 < Real.log (2 * (K : ℝ)) :=
      lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2K)
    have hlog_pos : 0 < Real.log (2 * (K : ℝ)) := lt_trans zero_lt_one hlog_gt_one
    have hw := w_charge_sparse_bottom_le hC hK2'
    calc ((K : ℝ) * Real.log (2 * (K : ℝ))) * w_charge C K (H_levels K + 1)
        ≤ ((K : ℝ) * Real.log (2 * (K : ℝ))) *
            (C * (K : ℝ) ^ 2 / (Real.log (2 * (K : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = C * (K : ℝ) ^ 3 / (Real.log (2 * (K : ℝ))) ^ 2 := by
          have hne : Real.log (2 * (K : ℝ)) ≠ 0 := hlog_pos.ne'
          field_simp [hne]
      _ ≤ C * (K : ℝ) ^ 3 :=
          div_le_self (by positivity) (one_le_pow₀ hlog_gt_one.le)

/-- Cumulative-loss stop bound `(K^2 / A_H) * ∑_{j=1}^{H+1} w_j ≤ 2 * C * K^3` above `25600 ^ 50`
(Section 3.5, p. 19, lines 944–946). -/
lemma cumulative_loss_stops_charge_le_cubic {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    ((K : ℝ) ^ 2 / A_budget K (H_levels K)) *
      (∑ j ∈ Finset.Icc 1 (H_levels K + 1), w_charge C K j) ≤ 2 * C * (K : ℝ) ^ 3 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hquot : (K : ℝ) ^ 2 / A_budget K (H_levels K) ≤ (K : ℝ) := by
    unfold A_budget
    have hK_ne : (K : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hK_pos).ne'
    have hT_ne : (T_scale (H_levels K) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (T_scale_pos _)).ne'
    have heq : (K : ℝ) ^ 2 / ((K : ℝ) ^ 2 / (T_scale (H_levels K) : ℝ)) =
        (T_scale (H_levels K) : ℝ) := by
      field_simp [hK_ne, hT_ne]
    rw [heq]
    have hTH := T_scale_H_levels_le_half_rpow hK
    have hrp_le : (K : ℝ) ^ ((1 : ℝ) / 5) ≤ (K : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
    linarith
  have hw := sum_w_charge_le hC K
  have hw_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (H_levels K + 1), w_charge C K j :=
    Finset.sum_nonneg fun j _ => w_charge_nonneg hC K j
  calc ((K : ℝ) ^ 2 / A_budget K (H_levels K)) *
        (∑ j ∈ Finset.Icc 1 (H_levels K + 1), w_charge C K j)
      ≤ (K : ℝ) * (2 * C * (K : ℝ) ^ 2) :=
        mul_le_mul hquot hw hw_nn hK_pos.le
    _ = 2 * C * (K : ℝ) ^ 3 := by ring

/-! ### Geometric Phase-Halving Sums (Section 3.5, p. 19, lines 959–963) -/

/-- Single-buyer geometric phase-halving sum over `Finset.range M`: if `K_seq 0 ≤ n` and
`2 * K_seq (r + 1) ≤ K_seq r` for all `r + 1 < M`, then `∑_{r < M} K_r^2 ≤ (4 / 3) * n^2`. -/
lemma phase_halving_sum_range_le {n M : ℕ} (K_seq : ℕ → ℕ)
    (h0 : M = 0 ∨ K_seq 0 ≤ n)
    (hstep : ∀ r, r + 1 < M → 2 * K_seq (r + 1) ≤ K_seq r) :
    (∑ r ∈ Finset.range M, (K_seq r : ℝ) ^ 2) ≤ (4 / 3 : ℝ) * (n : ℝ) ^ 2 := by
  rcases h0 with rfl | h0_le
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have hbound : ∀ r < M, (K_seq r : ℝ) ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ r) := by
      intro r hr
      induction r with
      | zero =>
          simp only [pow_zero, mul_one]
          exact_mod_cast h0_le
      | succ r ih =>
          have hr' : r < M := Nat.lt_of_succ_lt hr
          have ih_r := ih hr'
          have h2 : 2 * (K_seq (r + 1) : ℝ) ≤ (K_seq r : ℝ) := by
            exact_mod_cast hstep r hr
          rw [pow_succ]
          linarith
    have hsq : ∀ r ∈ Finset.range M, (K_seq r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ r) := by
      intro r hr
      have hb := hbound r (Finset.mem_range.mp hr)
      calc (K_seq r : ℝ) ^ 2
          ≤ ((n : ℝ) * ((1 / 2 : ℝ) ^ r)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
        _ = (n : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2) ^ r := by rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]
        _ = (n : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ r) := by norm_num
    calc (∑ r ∈ Finset.range M, (K_seq r : ℝ) ^ 2)
        ≤ ∑ r ∈ Finset.range M, (n : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ r) := Finset.sum_le_sum hsq
      _ = (n : ℝ) ^ 2 * ∑ r ∈ Finset.range M, ((1 / 4 : ℝ) ^ r) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / 3 : ℝ) * (n : ℝ) ^ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hgeom : ((1 / 4 : ℝ) ^ M - 1) / ((1 / 4 : ℝ) - 1) ≤ (4 / 3 : ℝ) := by
            have hpow : 0 ≤ (1 / 4 : ℝ) ^ M := by positivity
            have hrew : ((1 / 4 : ℝ) ^ M - 1) / ((1 / 4 : ℝ) - 1) =
                (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by ring
            rw [hrew]
            linarith
          have := mul_le_mul_of_nonneg_left hgeom (sq_nonneg (n : ℝ))
          linarith

/-- Single-buyer geometric phase-halving sum over `0, 1, ..., m` (`Finset.Icc 0 m`,
Section 3.5, p. 19, lines 961–962): if `K_0 ≤ n` and `2 * K_{r+1} ≤ K_r` for `r < m`, then
`∑_{r=0}^m K_r^2 ≤ (4 / 3) * n^2`. -/
theorem phase_halving_sum_Icc_le {n m : ℕ} (K_seq : ℕ → ℕ)
    (h0 : K_seq 0 ≤ n) (hstep : ∀ r < m, 2 * K_seq (r + 1) ≤ K_seq r) :
    (∑ r ∈ Finset.Icc 0 m, (K_seq r : ℝ) ^ 2) ≤ (4 / 3 : ℝ) * (n : ℝ) ^ 2 := by
  have heq : Finset.Icc 0 m = Finset.range (m + 1) := by
    ext x; simp
  rw [heq]
  exact phase_halving_sum_range_le K_seq (Or.inr h0) (fun r hr => hstep r (by omega))

/-- Summing per-buyer phase-halving charges across `n` buyers gives at most `(4 / 3) * n^3`
(Section 3.5, p. 19, line 962). -/
theorem sum_buyers_phase_halving_le {n : ℕ} (M : Fin n → ℕ) (K_seq : Fin n → ℕ → ℕ)
    (h0 : ∀ i : Fin n, M i = 0 ∨ K_seq i 0 ≤ n)
    (hstep : ∀ (i : Fin n) (r : ℕ), r + 1 < M i → 2 * K_seq i (r + 1) ≤ K_seq i r) :
    (∑ i : Fin n, ∑ r ∈ Finset.range (M i), (K_seq i r : ℝ) ^ 2) ≤
      (4 / 3 : ℝ) * (n : ℝ) ^ 3 := by
  calc (∑ i : Fin n, ∑ r ∈ Finset.range (M i), (K_seq i r : ℝ) ^ 2)
      ≤ ∑ _i : Fin n, ((4 / 3 : ℝ) * (n : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => phase_halving_sum_range_le (K_seq i) (h0 i) (hstep i)
    _ = (n : ℝ) * ((4 / 3 : ℝ) * (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (4 / 3 : ℝ) * (n : ℝ) ^ 3 := by ring

/-! ### Division-Tree Cubic Potential Telescoping (Section 3.5, pp. 19–20, lines 982–996) -/

/-- List helper: maximum element of `L : List ℕ` (`0` if `L = []`). -/
def listMax (L : List ℕ) : ℕ :=
  L.foldr max 0

lemma mem_le_listMax {x : ℕ} {L : List ℕ} (hx : x ∈ L) : x ≤ listMax L := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
      simp only [listMax] at ih ⊢
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)

lemma listMax_le_sum (L : List ℕ) : listMax L ≤ L.sum := by
  induction L with
  | nil => simp [listMax]
  | cons a tl ih =>
      simp only [listMax, List.foldr_cons, List.sum_cons]
      exact max_le (Nat.le_add_right a tl.sum) (le_trans ih (Nat.le_add_left tl.sum a))

lemma list_sum_cubes_le_sum_mul_sq (L : List ℕ) {M : ℕ} (hM : ∀ x ∈ L, x ≤ M) :
    (L.map (fun x => x ^ 3)).sum ≤ L.sum * M ^ 2 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : a ≤ M := hM a List.mem_cons_self
      have htl : (tl.map (fun x => x ^ 3)).sum ≤ tl.sum * M ^ 2 :=
        ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      have ha3 : a ^ 3 ≤ a * M ^ 2 := by
        have : a ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left ha 2
        calc a ^ 3 = a * a ^ 2 := by ring
          _ ≤ a * M ^ 2 := Nat.mul_le_mul_left a this
      nlinarith

/-- **One-Step Division Cubic Potential Drop (`ℕ` list form, Section 3.5, p. 20, line 990)**:
For any population `u` splitting into child populations `children : List ℕ` with
`children.sum ≤ u` (allowing frozen buyers in null divisions) and `s = u - max_l u_l`:
`∑_l u_l^3 + u^2 * s ≤ u^3`. -/
theorem cubic_split_step_list {u : ℕ} (children : List ℕ) (hsum : children.sum ≤ u) :
    (children.map (fun x => x ^ 3)).sum + u ^ 2 * (u - listMax children) ≤ u ^ 3 := by
  set m : ℕ := listMax children
  have hm_le_u : m ≤ u := le_trans (listMax_le_sum children) hsum
  set s : ℕ := u - m
  have hu_eq : u = m + s := (Nat.add_sub_of_le hm_le_u).symm
  have hcubes : (children.map (fun x => x ^ 3)).sum ≤ u * m ^ 2 := by
    calc (children.map (fun x => x ^ 3)).sum
        ≤ children.sum * m ^ 2 := list_sum_cubes_le_sum_mul_sq children (fun _ hx => mem_le_listMax hx)
      _ ≤ u * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hsum
  calc (children.map (fun x => x ^ 3)).sum + u ^ 2 * s
      ≤ u * m ^ 2 + u ^ 2 * s := Nat.add_le_add_right hcubes _
    _ ≤ u ^ 3 := by
        rw [hu_eq]
        have hid : (m + s) * m ^ 2 + (m + s) ^ 2 * s + (m + s) * m * s = (m + s) ^ 3 := by ring
        omega

/-- Real-valued form of `cubic_split_step_list` (`u^3 - ∑_l u_l^3 ≥ u^2 * s` and
`u^2 * (1 + s) ≤ 2 * (u^3 - ∑_l u_l^3)` when `s ≥ 1`, Section 3.5, p. 20, lines 988–991). -/
theorem cubic_split_step_finset_real {ι : Type*} (I : Finset ι) (u_sub : ι → ℕ) {u : ℕ}
    (hsum : ∑ l ∈ I, u_sub l ≤ u) (hs1 : 1 ≤ u - I.sup u_sub) :
    (u : ℝ) ^ 2 * ((u - I.sup u_sub : ℕ) : ℝ) ≤
      (u : ℝ) ^ 3 - (∑ l ∈ I, (u_sub l : ℝ) ^ 3) ∧
    (u : ℝ) ^ 2 * (1 + ((u - I.sup u_sub : ℕ) : ℝ)) ≤
      2 * ((u : ℝ) ^ 3 - (∑ l ∈ I, (u_sub l : ℝ) ^ 3)) := by
  set m : ℕ := I.sup u_sub
  have hm_le_sum : m ≤ ∑ l ∈ I, u_sub l := by
    refine Finset.sup_le fun l hl => ?_
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl
  have hm_le_u : m ≤ u := le_trans hm_le_sum hsum
  set s : ℕ := u - m
  have hu_eq : u = m + s := (Nat.add_sub_of_le hm_le_u).symm
  have hcubes : (∑ l ∈ I, (u_sub l) ^ 3) ≤ u * m ^ 2 := by
    calc (∑ l ∈ I, (u_sub l) ^ 3)
        ≤ ∑ l ∈ I, u_sub l * m ^ 2 := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlm : u_sub l ≤ m := Finset.le_sup hl
          have hlm2 : (u_sub l) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hlm 2
          calc (u_sub l) ^ 3 = u_sub l * (u_sub l) ^ 2 := by ring
            _ ≤ u_sub l * m ^ 2 := Nat.mul_le_mul_left _ hlm2
      _ = (∑ l ∈ I, u_sub l) * m ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ u * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hsum
  have hnat : (∑ l ∈ I, (u_sub l) ^ 3) + u ^ 2 * s ≤ u ^ 3 := by
    calc (∑ l ∈ I, (u_sub l) ^ 3) + u ^ 2 * s
        ≤ u * m ^ 2 + u ^ 2 * s := Nat.add_le_add_right hcubes _
      _ ≤ u ^ 3 := by
          rw [hu_eq]
          have hid : (m + s) * m ^ 2 + (m + s) ^ 2 * s + (m + s) * m * s = (m + s) ^ 3 := by ring
          omega
  have hreal : (∑ l ∈ I, (u_sub l : ℝ) ^ 3) + (u : ℝ) ^ 2 * (s : ℝ) ≤ (u : ℝ) ^ 3 := by
    exact_mod_cast hnat
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
  constructor
  · linarith
  · nlinarith [sq_nonneg (u : ℝ)]

/-- A rooted division tree recording buyer populations `u_v` and permanently closed new comparison
counts `e_{+, v}` at every proper division (Section 3.5, pp. 19–20, lines 982–996). -/
inductive DivisionTree where
  | leaf (u : ℕ) : DivisionTree
  | split (u : ℕ) (e_plus : ℕ) (children : List DivisionTree) : DivisionTree

namespace DivisionTree

/-- Root population `u` of a division subtree. -/
def pop : DivisionTree → ℕ
  | leaf u => u
  | split u _ _ => u

/-- Number `s = u - max_l u_l` of buyers outside the largest positive child at the root of a split
(`0` at a leaf). -/
def outsideLargest : DivisionTree → ℕ
  | leaf _ => 0
  | split u _ children => u - listMax (children.map pop)

/-- A division tree is valid if at every `split u e_plus children`, the child populations sum to at
most `u` (allowing frozen buyers in null divisions) and `s = u - max_l u_l ≥ 1` (proper split). -/
def Valid : DivisionTree → Prop
  | leaf _ => True
  | split u _ children =>
      (children.map pop).sum ≤ u ∧
      1 ≤ u - listMax (children.map pop) ∧
      ∀ c ∈ children, Valid c

/-- Sum of `u_v^2 * (1 + s_v)` over all internal proper-division nodes `v` in the tree. -/
def splitCost : DivisionTree → ℕ
  | leaf _ => 0
  | split u _ children =>
      u ^ 2 * (1 + (u - listMax (children.map pop))) +
        (children.map splitCost).sum

/-- Total number `∑_v e_{+, v}` of comparisons permanently closed across all divisions in the tree. -/
def closedEdges : DivisionTree → ℕ
  | leaf _ => 0
  | split _ e_plus children =>
      e_plus + (children.map closedEdges).sum

/-- Sum of `u_v * e_{+, v}` over all internal proper-division nodes `v` in the tree. -/
def edgeCost : DivisionTree → ℕ
  | leaf _ => 0
  | split u e_plus children =>
      u * e_plus + (children.map edgeCost).sum

/-- Total amortized division implementation cost `∑_v (u_v^2 * (1 + s_v) + u_v * e_{+, v})`
across the entire division tree (Section 3.5, p. 19, line 985). -/
def totalCost (T : DivisionTree) : ℕ :=
  T.splitCost + T.edgeCost

private lemma list_sum_le_list_sum :
    ∀ {cs : List DivisionTree} {f g : DivisionTree → ℕ},
      (∀ c ∈ cs, f c ≤ g c) → (cs.map f).sum ≤ (cs.map g).sum
  | [], _, _, _ => le_rfl
  | c :: cs, f, g, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h c List.mem_cons_self)
        (list_sum_le_list_sum fun x hx => h x (List.mem_cons_of_mem c hx))

private lemma splitCost_le_two_mul_pop_cube_aux :
    ∀ (T : DivisionTree), T.Valid → T.splitCost ≤ 2 * T.pop ^ 3
  | leaf u => fun _ => by simp [splitCost]
  | split u e_plus children => fun hT => by
      simp only [Valid] at hT
      rcases hT with ⟨hsum, hs1, hvalid⟩
      simp only [splitCost, pop]
      have ih_sum : (children.map splitCost).sum ≤
          2 * ((children.map pop).map (fun x => x ^ 3)).sum := by
        rw [List.map_map, ← List.sum_map_mul_left]
        exact list_sum_le_list_sum fun c hc => splitCost_le_two_mul_pop_cube_aux c (hvalid c hc)
      have hstep := cubic_split_step_list (children.map pop) hsum
      set s : ℕ := u - listMax (children.map pop)
      have h1s : 1 + s ≤ 2 * s := by omega
      have hu2 : u ^ 2 * (1 + s) ≤ 2 * (u ^ 2 * s) := by nlinarith
      nlinarith

/-- **Division-Tree Split Potential Bound (Section 3.5, p. 20, lines 990–992)**:
Across any valid rooted division tree `T` starting with `T.pop ≤ n` buyers,
`∑_v u_v^2 * (1 + s_v) ≤ 2 * n^3`. -/
theorem splitCost_le_two_mul_cube {T : DivisionTree} (hT : T.Valid) {n : ℕ} (hn : T.pop ≤ n) :
    T.splitCost ≤ 2 * n ^ 3 :=
  le_trans (splitCost_le_two_mul_pop_cube_aux T hT)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 3))

private lemma mem_pop_le_sum :
    ∀ {cs : List DivisionTree} {c : DivisionTree}, c ∈ cs → c.pop ≤ (cs.map pop).sum
  | [], _, hc => by cases hc
  | a :: tl, c, hc => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hc with rfl | htl
      · exact Nat.le_add_right _ _
      · exact le_trans (mem_pop_le_sum htl) (Nat.le_add_left _ _)

private lemma edgeCost_le_mul_closedEdges_aux (n : ℕ) :
    ∀ (T : DivisionTree), T.Valid → T.pop ≤ n → T.edgeCost ≤ n * T.closedEdges
  | leaf _ => fun _ _ => by simp [edgeCost, closedEdges]
  | split u e_plus children => fun hT hu_le => by
      simp only [Valid] at hT
      rcases hT with ⟨hsum, _hs1, hvalid⟩
      simp only [edgeCost, closedEdges, pop] at hu_le ⊢
      have ih_sum : (children.map edgeCost).sum ≤ n * (children.map closedEdges).sum := by
        rw [← List.sum_map_mul_left]
        refine list_sum_le_list_sum fun c hc => ?_
        have hc_le : c.pop ≤ n := le_trans (mem_pop_le_sum hc) (le_trans hsum hu_le)
        exact edgeCost_le_mul_closedEdges_aux n c (hvalid c hc) hc_le
      have hroot : u * e_plus ≤ n * e_plus := Nat.mul_le_mul_right e_plus hu_le
      nlinarith

/-- **Division-Tree Closed-Comparison Cost Bound (Section 3.5, p. 20, lines 994–995)**:
If `T` starts with `T.pop ≤ n` buyers and closes `T.closedEdges ≤ n^2` pairwise-disjoint comparisons
in total, then `∑_v u_v * e_{+, v} ≤ n^3`. -/
theorem edgeCost_le_cube {T : DivisionTree} (hT : T.Valid) {n : ℕ}
    (hn : T.pop ≤ n) (hedges : T.closedEdges ≤ n ^ 2) :
    T.edgeCost ≤ n ^ 3 := by
  calc T.edgeCost ≤ n * T.closedEdges := edgeCost_le_mul_closedEdges_aux n T hT hn
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n hedges
    _ = n ^ 3 := by ring

/-- **Master Division-Tree Cubic Bound (Section 3.5, p. 20, lines 985–996)**:
Across any valid rooted division tree `T` starting at `T.pop ≤ n` buyers with `T.closedEdges ≤ n^2`
disjoint closed comparisons,
`∑_v (u_v^2 * (1 + s_v) + u_v * e_{+, v}) ≤ 3 * n^3`. -/
theorem totalCost_le_three_mul_cube {T : DivisionTree} (hT : T.Valid) {n : ℕ}
    (hn : T.pop ≤ n) (hedges : T.closedEdges ≤ n ^ 2) :
    T.totalCost ≤ 3 * n ^ 3 := by
  unfold totalCost
  have h1 := splitCost_le_two_mul_cube hT hn
  have h2 := edgeCost_le_cube hT hn hedges
  linarith

/-- Real-cast corollary of `totalCost_le_three_mul_cube`. -/
theorem totalCost_cast_le_three_mul_cube {T : DivisionTree} (hT : T.Valid) {n : ℕ}
    (hn : T.pop ≤ n) (hedges : T.closedEdges ≤ n ^ 2) :
    (T.totalCost : ℝ) ≤ 3 * (n : ℝ) ^ 3 := by
  exact_mod_cast totalCost_le_three_mul_cube hT hn hedges

end DivisionTree

end LeanCubic.UpperBound
