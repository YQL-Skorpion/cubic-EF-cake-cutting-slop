import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Appendix B.3: Using a Measured Gap to Divide the Buyers

This module formalizes Section B.3 (`sec:B.3`, PDF pp. 30–32, lines 1588–1682) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*. All declarations live in the namespace
`LeanCubic.UpperBound.MeasuredGap`.

* **Sections 1–3 (preparing the three portions).** The parameters `N = 1000k`, `α = N^{-30}`,
  `h = αΓ/(100k^2)`, `ρ = hN^{-10}`, `λ = r_*/8` and the admissible tolerance `e`
  (`AdmissibleTol`); the conditional `Q`-mean perturbation `condMean_perturb`, `qMean_perturb`; and
  the preservation of the gap above `Γ/2` on every `T` and `R` through `t0 ≤ k^2` rounds
  (`drift_budget`, `gap_preserved_reserves`).
* **Sections 4–6 (offering the choices).** The option rates and their sum
  (`sum_option_rates_eq_one`), the unrounded and rounded preference margins
  (`plus_reader_prefers`, `minus_reader_prefers`, `rounded_pref_margin`), the posted-score entrance
  regrets (`round1_entrance_regret`, `later_entrance_regret`), and the arm assignment with its
  closures, next-round regret, round-1 gain and frozen-title margin (`realized_rowShortfall_le`,
  `loser_trails`, `regret_in_R_units`, `round1_gain`, `frozen_margin`).
* **Section 7 (choosing which readers compare).** The quota-doubling pairing (`blockPairs`), its
  `O(log(2k))` round bound (`title_mixed_rounds_le`, `rounds_with_mixed_le`) and the charging of the
  triples to closures (`total_triples_le`: at most `2 e_cl`, hence `3 e_cl`).
* **Sections 8 and 10 (allocating the unchosen arms; child banks).** `reserve_lower_bound`,
  `Z_accuracy`, `max_open_remains_open`, `beats_closed_rival`, `beats_frozen`, and the child-bank
  lemmas `childBanks_partition`, `childBank_value`, `child_entrance_regret`, `cross_side_guard`.
* **Section 9 (dividing `S`).** A concrete `RWTree` implementation `propDivide` of the proportional
  `1/j`-mark division of a chart with its specification `propDivide_spec`. With `p` buyers and `m`
  segments it uses at most `p m + p^2` queries: in the round with `j` buyers left, `j` cut queries for
  the marks and `j - 1` evaluation queries, since every buyer who did not mark earliest must read the
  split segment before she can mark `1/j` of her remaining value.
* **Section 11 (the composed procedure).** `b3Tree` composes the reserve rounding and the option
  arms (Lemma A.5), the allocations of `L` and `Z` (Lemma B.1), the pairing, and the proportional
  division. The subroutines enter only through their specifications (`OracleSpecs`), which include
  the public readings that the paper charges to them. Since the number of triples depends on the run,
  queries are counted along each execution (`SpecQ`). The main results are `b3_specQ` (the
  postcondition `B3Post` and the path-dependent query count), `b3_queries_amortized`,
  `b3_spec` (a uniform `RWTree.Spec` budget), and `b3_queries_bigO`
  (`O(k e_cl + k^{45/16} log²(2k))` queries).
* **Section 12.** `relabelTree` runs the division inside a protocol with more buyers.
-/

namespace LeanCubic.UpperBound

namespace MeasuredGap

open Set MeasureTheory
open scoped BigOperators

/-! ## Section 1: Parameters (lines 1599–1601) -/

/-- `N = 1000 k`. -/
def bigN (k : ℕ) : ℕ := 1000 * k

/-- `α = N^{-30}`. -/
noncomputable def alphaR (k : ℕ) : ℝ := ((bigN k : ℝ) ^ 30)⁻¹

/-- `h = α Γ / (100 k^2)`. -/
noncomputable def hR (k : ℕ) (Γ : ℝ) : ℝ := alphaR k * Γ / (100 * (k : ℝ) ^ 2)

/-- `ρ = h N^{-10}`. -/
noncomputable def rhoR (k : ℕ) (Γ : ℝ) : ℝ := hR k Γ * ((bigN k : ℝ) ^ 10)⁻¹

/-- `λ = r_* / 8`. -/
noncomputable def lamR (rstar : ℝ) : ℝ := rstar / 8

/-- First-round unit `s_i = λ v_i(U)`. -/
noncomputable def firstUnit (rstar : ℝ) (v : CakeValuation) (U : Set ℝ) : ℝ :=
  lamR rstar * v.val U

/-- Later-round unit `s_i = v_i(R_prev)`. -/
noncomputable def laterUnit (v : CakeValuation) (Rprev : Set ℝ) : ℝ :=
  v.val Rprev

section Parameters

variable {k : ℕ}

lemma bigN_ge (hk : 1 ≤ k) : (1000 : ℝ) ≤ (bigN k : ℝ) := by
  unfold bigN
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  nlinarith

lemma bigN_pos (hk : 1 ≤ k) : (0 : ℝ) < (bigN k : ℝ) :=
  lt_of_lt_of_le (by norm_num) (bigN_ge hk)

lemma one_le_bigN (hk : 1 ≤ k) : (1 : ℝ) ≤ (bigN k : ℝ) :=
  le_trans (by norm_num) (bigN_ge hk)

lemma bigN_eq (k : ℕ) : (bigN k : ℝ) = 1000 * (k : ℝ) := by
  unfold bigN; push_cast; ring

/-- `N^{-a} ≤ N^{-b}` for `b ≤ a`. -/
lemma inv_pow_bigN_anti (hk : 1 ≤ k) {a b : ℕ} (hba : b ≤ a) :
    ((bigN k : ℝ) ^ a)⁻¹ ≤ ((bigN k : ℝ) ^ b)⁻¹ := by
  have h1 := one_le_bigN hk
  have hb : (0 : ℝ) < (bigN k : ℝ) ^ b := pow_pos (bigN_pos hk) b
  exact inv_anti₀ hb (pow_le_pow_right₀ h1 hba)

lemma inv_pow_bigN_pos (hk : 1 ≤ k) (a : ℕ) : 0 < ((bigN k : ℝ) ^ a)⁻¹ :=
  inv_pos.mpr (pow_pos (bigN_pos hk) a)

lemma inv_pow_bigN_le_one (hk : 1 ≤ k) (a : ℕ) : ((bigN k : ℝ) ^ a)⁻¹ ≤ 1 := by
  simpa using inv_pow_bigN_anti hk (Nat.zero_le a)

/-- `N^{-(a+1)} ≤ N^{-a} / 1000`. -/
lemma inv_pow_bigN_succ_le (hk : 1 ≤ k) (a : ℕ) :
    ((bigN k : ℝ) ^ (a + 1))⁻¹ ≤ ((bigN k : ℝ) ^ a)⁻¹ / 1000 := by
  have hN := bigN_ge hk
  have hNpos := bigN_pos hk
  have hpa : 0 < (bigN k : ℝ) ^ a := pow_pos hNpos a
  rw [pow_succ, mul_inv, div_eq_mul_inv]
  gcongr

lemma alphaR_pos (hk : 1 ≤ k) : 0 < alphaR k := inv_pow_bigN_pos hk 30

lemma alphaR_le_inv_pow (hk : 1 ≤ k) {a : ℕ} (ha : a ≤ 30) :
    alphaR k ≤ ((bigN k : ℝ) ^ a)⁻¹ :=
  inv_pow_bigN_anti hk ha

lemma alphaR_le_one (hk : 1 ≤ k) : alphaR k ≤ 1 := inv_pow_bigN_le_one hk 30

lemma k_sq_ge_one (hk : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

lemma hR_pos (hk : 1 ≤ k) {Γ : ℝ} (hΓ : 0 < Γ) : 0 < hR k Γ := by
  unfold hR
  have := alphaR_pos hk
  have := k_sq_ge_one hk
  positivity

/-- `h ≤ α / 100` when `Γ ≤ 1`. -/
lemma hR_le_alpha (hk : 1 ≤ k) {Γ : ℝ} (_hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) :
    hR k Γ ≤ alphaR k / 100 := by
  unfold hR
  have hα := alphaR_pos hk
  have hk2 := k_sq_ge_one hk
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hΓ1 hα.le]

lemma rhoR_pos (hk : 1 ≤ k) {Γ : ℝ} (hΓ : 0 < Γ) : 0 < rhoR k Γ :=
  mul_pos (hR_pos hk hΓ) (inv_pow_bigN_pos hk 10)

lemma rhoR_eq (k : ℕ) (Γ : ℝ) : rhoR k Γ = hR k Γ * ((bigN k : ℝ) ^ 10)⁻¹ := rfl

/-- `ρ ≤ h N^{-10} ≤ h / 1000`. -/
lemma rhoR_le_h_div (hk : 1 ≤ k) {Γ : ℝ} (hΓ : 0 < Γ) :
    rhoR k Γ ≤ hR k Γ / 1000 := by
  unfold rhoR
  have hh := hR_pos hk hΓ
  have h10 : ((bigN k : ℝ) ^ 10)⁻¹ ≤ 1 / 1000 := by
    have h1 := inv_pow_bigN_succ_le hk 9
    have h2 := inv_pow_bigN_le_one hk 9
    calc ((bigN k : ℝ) ^ 10)⁻¹ ≤ ((bigN k : ℝ) ^ 9)⁻¹ / 1000 := h1
      _ ≤ 1 / 1000 := by gcongr
  calc hR k Γ * ((bigN k : ℝ) ^ 10)⁻¹ ≤ hR k Γ * (1 / 1000) := by gcongr
    _ = hR k Γ / 1000 := by ring

lemma rhoR_le_h (hk : 1 ≤ k) {Γ : ℝ} (hΓ : 0 < Γ) : rhoR k Γ ≤ hR k Γ := by
  have := rhoR_le_h_div hk hΓ
  have := hR_pos hk hΓ
  linarith

lemma rhoR_le_alpha (hk : 1 ≤ k) {Γ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) :
    rhoR k Γ ≤ alphaR k := by
  have h1 := rhoR_le_h hk hΓ0
  have h2 := hR_le_alpha hk hΓ0 hΓ1
  have h3 := alphaR_pos hk
  linarith

lemma rhoR_le_one (hk : 1 ≤ k) {Γ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) : rhoR k Γ ≤ 1 :=
  (rhoR_le_alpha hk hΓ0 hΓ1).trans (alphaR_le_one hk)

/-- `ρ ≤ N^{-40}`: indeed `ρ = α Γ N^{-10} / (100 k^2) ≤ N^{-30} N^{-10}`. -/
lemma rhoR_le_inv_pow (hk : 1 ≤ k) {Γ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) :
    rhoR k Γ ≤ ((bigN k : ℝ) ^ 40)⁻¹ := by
  unfold rhoR
  have hh := hR_le_alpha hk hΓ0 hΓ1
  have hhpos := hR_pos hk hΓ0
  have hα : alphaR k = ((bigN k : ℝ) ^ 30)⁻¹ := rfl
  have hpos10 := inv_pow_bigN_pos hk 10
  have hN40 : ((bigN k : ℝ) ^ 40)⁻¹ = ((bigN k : ℝ) ^ 30)⁻¹ * ((bigN k : ℝ) ^ 10)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [hN40, ← hα]
  have : hR k Γ ≤ alphaR k := by have := alphaR_pos hk; linarith
  gcongr

end Parameters

/-! ### Admissible tolerances (lines 1600–1601) -/

/-- The inverse-polynomial tolerance `e ≪ ρ N^{-20} min{Γ, τ_next, N^{-12}}` used throughout
Section B.3. We fix the explicit constant `16`. -/
structure AdmissibleTol (k : ℕ) (Γ τnext e : ℝ) : Prop where
  k_pos : 1 ≤ k
  Γ_pos : 0 < Γ
  Γ_le_one : Γ ≤ 1
  τ_pos : 0 < τnext
  e_pos : 0 < e
  e_le : 16 * e ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ *
    min Γ (min τnext ((bigN k : ℝ) ^ 12)⁻¹)

namespace AdmissibleTol

variable {k : ℕ} {Γ τnext e : ℝ}

lemma rho_pos (h : AdmissibleTol k Γ τnext e) : 0 < rhoR k Γ := rhoR_pos h.k_pos h.Γ_pos

/-- `16 e ≤ ρ N^{-20} Γ`. -/
lemma e_le_Γ (h : AdmissibleTol k Γ τnext e) :
    16 * e ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * Γ := by
  have := h.e_le
  have hρ := h.rho_pos
  have hN := inv_pow_bigN_pos h.k_pos 20
  calc 16 * e ≤ _ := this
    _ ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * Γ := by gcongr; exact min_le_left _ _

/-- `16 e ≤ ρ N^{-20} τ_next`. -/
lemma e_le_τ (h : AdmissibleTol k Γ τnext e) :
    16 * e ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * τnext := by
  have := h.e_le
  have hρ := h.rho_pos
  have hN := inv_pow_bigN_pos h.k_pos 20
  calc 16 * e ≤ _ := this
    _ ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * τnext := by
        gcongr; exact (min_le_right _ _).trans (min_le_left _ _)

/-- `16 e ≤ ρ N^{-32}`. -/
lemma e_le_N (h : AdmissibleTol k Γ τnext e) :
    16 * e ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * ((bigN k : ℝ) ^ 12)⁻¹ := by
  have := h.e_le
  have hρ := h.rho_pos
  have hN := inv_pow_bigN_pos h.k_pos 20
  calc 16 * e ≤ _ := this
    _ ≤ _ := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)

/-- `16 e ≤ ρ N^{-20}`. -/
lemma e_le_rho_N20 (h : AdmissibleTol k Γ τnext e) :
    16 * e ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ := by
  have h1 := h.e_le_Γ
  have hρ := h.rho_pos
  have hN := inv_pow_bigN_pos h.k_pos 20
  calc 16 * e ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * Γ := h1
    _ ≤ rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * 1 := by gcongr; exact h.Γ_le_one
    _ = _ := by ring

lemma e_lt_rho_div (h : AdmissibleTol k Γ τnext e) : e < rhoR k Γ / 2 := by
  have h1 := h.e_le_rho_N20
  have hρ := h.rho_pos
  have hN := inv_pow_bigN_le_one h.k_pos 20
  have : rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ ≤ rhoR k Γ := by
    calc _ ≤ rhoR k Γ * 1 := by gcongr
      _ = _ := by ring
  linarith

lemma e_lt_rho (h : AdmissibleTol k Γ τnext e) : e < rhoR k Γ := by
  have := h.e_lt_rho_div; have := h.rho_pos; linarith

lemma e_lt_alpha_div (h : AdmissibleTol k Γ τnext e) : e < alphaR k / 2 := by
  have := h.e_lt_rho_div
  have := rhoR_le_alpha h.k_pos h.Γ_pos h.Γ_le_one
  linarith

/-- The tolerance requested by the specification: `e ≤ ρ Γ / (8 (k^2 + 1))`. -/
lemma e_le_spec (h : AdmissibleTol k Γ τnext e) :
    e ≤ rhoR k Γ * Γ / (8 * ((k : ℝ) ^ 2 + 1)) := by
  have h1 := h.e_le_Γ
  have hρ := h.rho_pos
  have hΓ := h.Γ_pos
  have hk := h.k_pos
  have hN : (8 * ((k : ℝ) ^ 2 + 1)) ≤ 16 * (bigN k : ℝ) ^ 20 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hNk : (k : ℝ) ≤ (bigN k : ℝ) := by rw [bigN_eq]; linarith
    have h1N := one_le_bigN hk
    have h2 : (k : ℝ) ^ 2 ≤ (bigN k : ℝ) ^ 2 := by gcongr
    have h3 : (bigN k : ℝ) ^ 2 ≤ (bigN k : ℝ) ^ 20 := pow_le_pow_right₀ h1N (by norm_num)
    have h4 : (1 : ℝ) ≤ (bigN k : ℝ) ^ 20 := one_le_pow₀ h1N
    nlinarith
  have hpos : 0 < 8 * ((k : ℝ) ^ 2 + 1) := by positivity
  have hNpos : 0 < (bigN k : ℝ) ^ 20 := pow_pos (bigN_pos hk) 20
  rw [le_div_iff₀ hpos]
  have : rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * Γ * (8 * ((k : ℝ) ^ 2 + 1)) ≤
      rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * Γ * (16 * (bigN k : ℝ) ^ 20) := by
    gcongr
  have h16 : rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * Γ * (16 * (bigN k : ℝ) ^ 20) =
      16 * (rhoR k Γ * Γ) := by
    have hNne : (bigN k : ℝ) ≠ 0 := (bigN_pos hk).ne'
    field_simp
  nlinarith

/-- `e / (ρ - e) ≤ 2 e / ρ`. -/
lemma e_div_le (h : AdmissibleTol k Γ τnext e) :
    e / (rhoR k Γ - e) ≤ 2 * e / rhoR k Γ := by
  have hρ := h.rho_pos
  have he := h.e_pos
  have hlt := h.e_lt_rho_div
  rw [div_le_div_iff₀ (by linarith) hρ]
  nlinarith

/-- Next entrance regret in bank units: `e / (ρ - e) < N^{-12}` (lines 1646–1647). -/
lemma e_div_lt_N12 (h : AdmissibleTol k Γ τnext e) :
    e / (rhoR k Γ - e) < ((bigN k : ℝ) ^ 12)⁻¹ := by
  have h1 := h.e_div_le
  have h2 := h.e_le_N
  have hρ := h.rho_pos
  have hN20 := inv_pow_bigN_le_one h.k_pos 20
  have hN12 := inv_pow_bigN_pos h.k_pos 12
  have hN20pos := inv_pow_bigN_pos h.k_pos 20
  have : 2 * e / rhoR k Γ < ((bigN k : ℝ) ^ 12)⁻¹ := by
    rw [div_lt_iff₀ hρ]
    have : rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * ((bigN k : ℝ) ^ 12)⁻¹ ≤
        rhoR k Γ * ((bigN k : ℝ) ^ 12)⁻¹ := by
      calc _ ≤ rhoR k Γ * 1 * ((bigN k : ℝ) ^ 12)⁻¹ := by gcongr
        _ = _ := by ring
    nlinarith
  linarith

end AdmissibleTol

/-! ## Section 2: Conditional `Q`-mean perturbation (lines 1609–1617) -/

/-- **Conditional mean perturbation (abstract form).** A reserve piece with target mass `τ s` and
target `Q`-integral `τ μ s` (`μ ∈ [0, 1]`) is rounded to mass error `≤ e s` and integral error
`≤ e s` with `0 ≤ e < τ`. Then its mass is at least `(τ - e) s > 0` and its conditional mean
differs from `μ` by at most `2 e / (τ - e)`. -/
theorem condMean_perturb {s τ e μ m I : ℝ} (hs : 0 < s) (he : 0 ≤ e) (heτ : e < τ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hm : |m - τ * s| ≤ e * s) (hI : |I - τ * μ * s| ≤ e * s) :
    (τ - e) * s ≤ m ∧ |I / m - μ| ≤ 2 * e / (τ - e) := by
  have hm_lb : (τ - e) * s ≤ m := by
    have := (abs_le.mp hm).1
    nlinarith
  have hτe : 0 < τ - e := by linarith
  have hmpos : 0 < m := lt_of_lt_of_le (mul_pos hτe hs) hm_lb
  refine ⟨hm_lb, ?_⟩
  have hnum : |I - μ * m| ≤ 2 * e * s := by
    have h1 : I - μ * m = (I - τ * μ * s) - μ * (m - τ * s) := by ring
    rw [h1]
    have h2 : |μ * (m - τ * s)| ≤ e * s := by
      rw [abs_mul, abs_of_nonneg hμ0]
      calc μ * |m - τ * s| ≤ 1 * (e * s) :=
            mul_le_mul hμ1 hm (abs_nonneg _) zero_le_one
        _ = e * s := one_mul _
    calc |(I - τ * μ * s) - μ * (m - τ * s)| ≤ |I - τ * μ * s| + |μ * (m - τ * s)| :=
          abs_sub _ _
      _ ≤ e * s + e * s := add_le_add hI h2
      _ = 2 * e * s := by ring
  have h2 : I / m - μ = (I - μ * m) / m := by field_simp
  rw [h2, abs_div, abs_of_pos hmpos, div_le_div_iff₀ hmpos hτe]
  calc |I - μ * m| * (τ - e) ≤ 2 * e * s * (τ - e) := by gcongr
    _ = 2 * e * ((τ - e) * s) := by ring
    _ ≤ 2 * e * m := by gcongr

/-- `2 e / (τ - e) ≤ 2 e / (ρ - e)` for `0 ≤ e < ρ ≤ τ`. -/
lemma two_e_div_anti {e ρ τ : ℝ} (he : 0 ≤ e) (heρ : e < ρ) (hρτ : ρ ≤ τ) :
    2 * e / (τ - e) ≤ 2 * e / (ρ - e) :=
  div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- Conditional mean perturbation with the specification's hypotheses
`e < ρ / 2 ≤ τ / 2`. -/
theorem condMean_perturb_rho {s τ ρ e μ m I : ℝ} (hs : 0 < s) (he : 0 ≤ e)
    (heρ : e < ρ / 2) (hρτ : ρ ≤ τ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hm : |m - τ * s| ≤ e * s) (hI : |I - τ * μ * s| ≤ e * s) :
    (τ - e) * s ≤ m ∧ |I / m - μ| ≤ 2 * e / (τ - e) ∧ 2 * e / (τ - e) ≤ 2 * e / (ρ - e) := by
  have heτ : e < τ := by linarith
  obtain ⟨h1, h2⟩ := condMean_perturb hs he heτ hμ0 hμ1 hm hI
  exact ⟨h1, h2, two_e_div_anti he (by linarith) hρτ⟩

/-! ### Measure-level conditional means -/

/-- A recorded statistic `Q : ℝ → [0, 1]` (measurable). -/
structure IsUnitStat (Q : ℝ → ℝ) : Prop where
  meas : Measurable Q
  nonneg : ∀ x, 0 ≤ Q x
  le_one : ∀ x, Q x ≤ 1

/-- The `Q`-integral `∫_P Q dv`. -/
noncomputable def qInt (v : CakeValuation) (Q : ℝ → ℝ) (P : Set ℝ) : ℝ :=
  ∫ x in P, Q x ∂v.measure

/-- The conditional `Q`-mean `(∫_P Q dv) / v(P)`. -/
noncomputable def qMean (v : CakeValuation) (Q : ℝ → ℝ) (P : Set ℝ) : ℝ :=
  qInt v Q P / v.val P

lemma IsUnitStat.integrableOn {Q : ℝ → ℝ} (hQ : IsUnitStat Q) (v : CakeValuation)
    (P : Set ℝ) : IntegrableOn Q P v.measure := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) hQ.meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hQ.nonneg x)]
  exact hQ.le_one x

lemma qInt_nonneg {Q : ℝ → ℝ} (hQ : IsUnitStat Q) (v : CakeValuation) (P : Set ℝ) :
    0 ≤ qInt v Q P :=
  setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall (fun x => hQ.nonneg x))

lemma qInt_le_val {Q : ℝ → ℝ} (hQ : IsUnitStat Q) (v : CakeValuation) (P : Set ℝ) :
    qInt v Q P ≤ v.val P := by
  unfold qInt
  have hint := hQ.integrableOn v P
  have h1 : ∫ x in P, Q x ∂v.measure ≤ ∫ _x in P, (1 : ℝ) ∂v.measure :=
    integral_mono hint (integrable_const 1) (fun x => hQ.le_one x)
  have h2 : ∫ _x in P, (1 : ℝ) ∂v.measure = v.val P := by
    simp [CakeValuation.val, Measure.real]
  linarith

lemma qMean_nonneg {Q : ℝ → ℝ} (hQ : IsUnitStat Q) (v : CakeValuation) (P : Set ℝ) :
    0 ≤ qMean v Q P :=
  div_nonneg (qInt_nonneg hQ v P) (v.val_nonneg P)

lemma qMean_le_one {Q : ℝ → ℝ} (hQ : IsUnitStat Q) (v : CakeValuation) (P : Set ℝ) :
    qMean v Q P ≤ 1 := by
  unfold qMean
  rcases eq_or_lt_of_le (v.val_nonneg P) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]; exact qInt_le_val hQ v P

lemma qInt_eq_qMean_mul {Q : ℝ → ℝ} (v : CakeValuation) {P : Set ℝ} (hP : 0 < v.val P) :
    qInt v Q P = qMean v Q P * v.val P := by
  unfold qMean; field_simp

/-- **Conditional mean perturbation (measure form).** A reserve `P` drawn from a bank `W` with
target mass `τ s` and target `Q`-integral `τ μ_W s` (where `μ_W` is the conditional mean on `W`),
rounded to errors at most `e s`, has conditional mean within `2 e / (τ - e)` of `μ_W`. -/
theorem qMean_perturb {Q : ℝ → ℝ} (hQ : IsUnitStat Q) (v : CakeValuation) {W P : Set ℝ}
    {s τ e : ℝ} (hs : 0 < s) (he : 0 ≤ e) (heτ : e < τ)
    (hm : |v.val P - τ * s| ≤ e * s)
    (hI : |qInt v Q P - τ * qMean v Q W * s| ≤ e * s) :
    (τ - e) * s ≤ v.val P ∧ |qMean v Q P - qMean v Q W| ≤ 2 * e / (τ - e) :=
  condMean_perturb hs he heτ (qMean_nonneg hQ v W) (qMean_le_one hQ v W) hm hI

/-! ## Section 3: Keeping the gap through `k^2` rounds (lines 1616–1617) -/

/-- Accumulated drift along a chain with per-step drift at most `D`. -/
lemma abs_sub_le_of_steps {μ : ℕ → ℝ} {D : ℝ} {t0 : ℕ}
    (h : ∀ t, t < t0 → |μ (t + 1) - μ t| ≤ D) :
    ∀ t, t ≤ t0 → |μ t - μ 0| ≤ t * D := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
      intro ht
      have h1 := h t (by omega)
      have h2 := ih (by omega)
      calc |μ (t + 1) - μ 0| = |(μ (t + 1) - μ t) + (μ t - μ 0)| := by ring_nf
        _ ≤ |μ (t + 1) - μ t| + |μ t - μ 0| := abs_add_le _ _
        _ ≤ D + t * D := add_le_add h1 h2
        _ = ((t + 1 : ℕ) : ℝ) * D := by push_cast; ring

/-- The per-round drift budget: with `e ≤ ρ Γ / (8 (k^2 + 1))`, `0 < Γ ≤ 1`, we get
`e < ρ / 2` and `k^2 · 2 e / (ρ - e) < Γ / 4`. -/
theorem drift_budget {k : ℕ} {Γ ρ e : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) (hρ : 0 < ρ)
    (he0 : 0 ≤ e) (he : e ≤ ρ * Γ / (8 * ((k : ℝ) ^ 2 + 1))) :
    e < ρ / 2 ∧ (k : ℝ) ^ 2 * (2 * e / (ρ - e)) < Γ / 4 := by
  have hK : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  have hpos : 0 < 8 * ((k : ℝ) ^ 2 + 1) := by positivity
  have he' : e * (8 * ((k : ℝ) ^ 2 + 1)) ≤ ρ * Γ := (le_div_iff₀ hpos).mp he
  have heρ8 : 8 * e ≤ ρ := by nlinarith
  have heρ : e < ρ / 2 := by linarith
  refine ⟨heρ, ?_⟩
  have hρe : 0 < ρ - e := by linarith
  rw [mul_div_assoc', div_lt_div_iff₀ hρe (by norm_num : (0 : ℝ) < 4)]
  -- Goal: `k^2 * (2 e) * 4 < Γ (ρ - e)`, i.e. `e (8 k^2 + Γ) < Γ ρ`.
  rcases eq_or_lt_of_le he0 with h0 | hpos'
  · rw [← h0]; nlinarith
  · nlinarith

/-- If two values stay within `< Γ/4` of reference means that are `Γ` apart, they stay more than
`Γ/2` apart. -/
lemma gap_of_close {xi xj mi mj Γ : ℝ} (hgap : Γ ≤ mj - mi)
    (hi : |xi - mi| < Γ / 4) (hj : |xj - mj| < Γ / 4) : Γ / 2 < xj - xi := by
  have := (abs_lt.mp hi).2
  have := (abs_lt.mp hj).1
  linarith

/-- **Gap preservation for chains of means (abstract).** Bank means `m` and `T`-means `q` of two
buyers on opposite sides, with each step drifting by at most `2 e / (ρ - e)`, stay more than `Γ/2`
apart through `t0 ≤ k^2` rounds. -/
theorem gap_preserved_chain {k t0 : ℕ} {Γ ρ e : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) (hρ : 0 < ρ)
    (he0 : 0 ≤ e) (he : e ≤ ρ * Γ / (8 * ((k : ℝ) ^ 2 + 1))) (ht0 : t0 ≤ k ^ 2)
    {mi mj qi qj : ℕ → ℝ} (hgap : Γ ≤ mj 0 - mi 0)
    (hmi : ∀ t, t < t0 → |mi (t + 1) - mi t| ≤ 2 * e / (ρ - e))
    (hmj : ∀ t, t < t0 → |mj (t + 1) - mj t| ≤ 2 * e / (ρ - e))
    (hqi : ∀ t, 1 ≤ t → t ≤ t0 → |qi t - mi (t - 1)| ≤ 2 * e / (ρ - e))
    (hqj : ∀ t, 1 ≤ t → t ≤ t0 → |qj t - mj (t - 1)| ≤ 2 * e / (ρ - e)) :
    (∀ t, t ≤ t0 → Γ / 2 < mj t - mi t) ∧
    (∀ t, 1 ≤ t → t ≤ t0 → Γ / 2 < qj t - qi t) := by
  obtain ⟨heρ, hbud⟩ := drift_budget hΓ0 hΓ1 hρ he0 he
  set D := 2 * e / (ρ - e) with hD
  have hD0 : 0 ≤ D := div_nonneg (by linarith) (by linarith)
  have ht0R : (t0 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast ht0
  have hci := abs_sub_le_of_steps hmi
  have hcj := abs_sub_le_of_steps hmj
  have hsmall : ∀ t : ℕ, t ≤ t0 → (t : ℝ) * D < Γ / 4 := by
    intro t ht
    have : (t : ℝ) ≤ (k : ℝ) ^ 2 := le_trans (by exact_mod_cast ht) ht0R
    calc (t : ℝ) * D ≤ (k : ℝ) ^ 2 * D := by gcongr
      _ < Γ / 4 := hbud
  refine ⟨fun t ht => ?_, fun t ht1 ht => ?_⟩
  · exact gap_of_close hgap (lt_of_le_of_lt (hci t ht) (hsmall t ht))
      (lt_of_le_of_lt (hcj t ht) (hsmall t ht))
  · have hti : |qi t - mi 0| ≤ t * D := by
      have h1 := hqi t ht1 ht
      have h2 := hci (t - 1) (by omega)
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht1]; simp
      rw [hcast] at h2
      calc |qi t - mi 0| = |(qi t - mi (t - 1)) + (mi (t - 1) - mi 0)| := by ring_nf
        _ ≤ |qi t - mi (t - 1)| + |mi (t - 1) - mi 0| := abs_add_le _ _
        _ ≤ D + ((t : ℝ) - 1) * D := add_le_add h1 h2
        _ = t * D := by ring
    have htj : |qj t - mj 0| ≤ t * D := by
      have h1 := hqj t ht1 ht
      have h2 := hcj (t - 1) (by omega)
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht1]; simp
      rw [hcast] at h2
      calc |qj t - mj 0| = |(qj t - mj (t - 1)) + (mj (t - 1) - mj 0)| := by ring_nf
        _ ≤ |qj t - mj (t - 1)| + |mj (t - 1) - mj 0| := abs_add_le _ _
        _ ≤ D + ((t : ℝ) - 1) * D := add_le_add h1 h2
        _ = t * D := by ring
    exact gap_of_close hgap (lt_of_le_of_lt hti (hsmall t ht))
      (lt_of_le_of_lt htj (hsmall t ht))

/-- Per-row reserve chain over rounds `1, …, t0` (lines 1601–1611). The working bank of round `t`
is `B (t - 1)` (with `B 0 = U` the post-refund cake) and the round-`t` reserves are `T t` and
`B t = R_t`. The round-`t` unit is `s t > 0` (`s 1 = λ v(U)` and `s t = v(R_{t-1})` later).
Each reserve has target mass `τ s t` and target `Q`-integral `τ μ s t` where `μ` is the conditional
mean on the round's bank, and both are rounded to error at most `e s t`. -/
structure IsReserveChain (v : CakeValuation) (Q : ℝ → ℝ) (t0 : ℕ) (α ρ e : ℝ)
    (B T : ℕ → Set ℝ) (s : ℕ → ℝ) : Prop where
  unit_pos : ∀ t, 1 ≤ t → t ≤ t0 → 0 < s t
  T_mass : ∀ t, 1 ≤ t → t ≤ t0 → |v.val (T t) - α * s t| ≤ e * s t
  T_int : ∀ t, 1 ≤ t → t ≤ t0 → |qInt v Q (T t) - α * qMean v Q (B (t - 1)) * s t| ≤ e * s t
  R_mass : ∀ t, 1 ≤ t → t ≤ t0 → |v.val (B t) - ρ * s t| ≤ e * s t
  R_int : ∀ t, 1 ≤ t → t ≤ t0 → |qInt v Q (B t) - ρ * qMean v Q (B (t - 1)) * s t| ≤ e * s t

/-- Along a reserve chain, every reserve's conditional mean moves by at most `2e/(ρ-e)` per round
relative to the round's bank. -/
theorem IsReserveChain.step_drift {v : CakeValuation} {Q : ℝ → ℝ} (hQ : IsUnitStat Q)
    {t0 : ℕ} {α ρ e : ℝ} {B T : ℕ → Set ℝ} {s : ℕ → ℝ}
    (hc : IsReserveChain v Q t0 α ρ e B T s) (he : 0 ≤ e) (heρ : e < ρ) (hρα : ρ ≤ α) :
    (∀ t, t < t0 → |qMean v Q (B (t + 1)) - qMean v Q (B t)| ≤ 2 * e / (ρ - e)) ∧
    (∀ t, 1 ≤ t → t ≤ t0 → |qMean v Q (T t) - qMean v Q (B (t - 1))| ≤ 2 * e / (ρ - e)) := by
  refine ⟨fun t ht => ?_, fun t ht1 ht => ?_⟩
  · have h1 := hc.R_mass (t + 1) (by omega) (by omega)
    have h2 := hc.R_int (t + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    exact (qMean_perturb hQ v (hc.unit_pos (t + 1) (by omega) (by omega)) he heρ h1 h2).2
  · have h1 := hc.T_mass t ht1 ht
    have h2 := hc.T_int t ht1 ht
    have := (qMean_perturb hQ v (hc.unit_pos t ht1 ht) he (lt_of_lt_of_le heρ hρα) h1 h2).2
    exact this.trans (two_e_div_anti he heρ hρα)

/-- **Gap preservation on every `T` and `R` (lines 1616–1617).** For two buyers on opposite sides
whose `Q`-means on the post-refund cake `B 0` differ by at least `Γ`, with
`e ≤ ρ Γ / (8 (k^2 + 1))` and `t0 ≤ k^2` rounds, their conditional `Q`-means on every reserve
`T t` and `R t = B t` stay more than `Γ / 2` apart. -/
theorem gap_preserved_reserves {k t0 : ℕ} {Γ α ρ e : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1)
    (hρ : 0 < ρ) (hρα : ρ ≤ α) (he0 : 0 ≤ e) (he : e ≤ ρ * Γ / (8 * ((k : ℝ) ^ 2 + 1)))
    (ht0 : t0 ≤ k ^ 2) {Q : ℝ → ℝ} (hQ : IsUnitStat Q) {vi vj : CakeValuation}
    {B T : ℕ → Set ℝ} {si sj : ℕ → ℝ}
    (hci : IsReserveChain vi Q t0 α ρ e B T si) (hcj : IsReserveChain vj Q t0 α ρ e B T sj)
    (hgap : Γ ≤ qMean vj Q (B 0) - qMean vi Q (B 0)) :
    (∀ t, t ≤ t0 → Γ / 2 < qMean vj Q (B t) - qMean vi Q (B t)) ∧
    (∀ t, 1 ≤ t → t ≤ t0 → Γ / 2 < qMean vj Q (T t) - qMean vi Q (T t)) := by
  have heρ : e < ρ := by
    have := (drift_budget hΓ0 hΓ1 hρ he0 he).1; linarith
  obtain ⟨hi1, hi2⟩ := hci.step_drift hQ he0 heρ hρα
  obtain ⟨hj1, hj2⟩ := hcj.step_drift hQ he0 heρ hρα
  exact gap_preserved_chain hΓ0 hΓ1 hρ he0 he ht0 hgap hi1 hj1 hi2 hj2

/-! ## Section 4: Option rates and preference margins (lines 1624–1632) -/

/-- Rate of the `+` piece of an option pair: `f⁺(x) = (1 + Q(x) - m) / (2M)`. -/
noncomputable def ratePlus (M : ℕ) (Q : ℝ → ℝ) (m x : ℝ) : ℝ := (1 + Q x - m) / (2 * M)

/-- Rate of the `-` piece of an option pair: `f⁻(x) = (1 - Q(x) + m) / (2M)`. -/
noncomputable def rateMinus (M : ℕ) (Q : ℝ → ℝ) (m x : ℝ) : ℝ := (1 - Q x + m) / (2 * M)

section OptionRates

variable {Q : ℝ → ℝ} {M : ℕ}

lemma ratePlus_nonneg (hQ : IsUnitStat Q) {m : ℝ} (hm1 : m ≤ 1) (x : ℝ) :
    0 ≤ ratePlus M Q m x := by
  unfold ratePlus
  have := hQ.nonneg x
  apply div_nonneg <;> [linarith; positivity]

lemma rateMinus_nonneg (hQ : IsUnitStat Q) {m : ℝ} (hm0 : 0 ≤ m) (x : ℝ) :
    0 ≤ rateMinus M Q m x := by
  unfold rateMinus
  have := hQ.le_one x
  apply div_nonneg <;> [linarith; positivity]

/-- `|Q(x) - m| ≤ 1` for `Q(x), m ∈ [0, 1]`. -/
lemma abs_stat_sub_mid_le_one (hQ : IsUnitStat Q) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (x : ℝ) : |Q x - m| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hQ.nonneg x, hQ.le_one x]

lemma ratePlus_add_rateMinus (hM : 1 ≤ M) (m x : ℝ) :
    ratePlus M Q m x + rateMinus M Q m x = 1 / M := by
  unfold ratePlus rateMinus
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  field_simp
  ring

/-- **The option rates sum to one** (line 1625): `∑_{r=1}^M (f_r⁺(x) + f_r⁻(x)) = 1`. -/
theorem sum_option_rates_eq_one (hM : 1 ≤ M) (mid : Fin M → ℝ) (x : ℝ) :
    ∑ r : Fin M, (ratePlus M Q (mid r) x + rateMinus M Q (mid r) x) = 1 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  simp_rw [ratePlus_add_rateMinus hM]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma ratePlus_sub_rateMinus (hM : 1 ≤ M) (m x : ℝ) :
    ratePlus M Q m x - rateMinus M Q m x = (Q x - m) / M := by
  unfold ratePlus rateMinus
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  field_simp
  ring

lemma integrableOn_ratePlus (hQ : IsUnitStat Q) (v : CakeValuation) (T : Set ℝ) (m : ℝ) :
    IntegrableOn (fun x => ratePlus M Q m x) T v.measure := by
  unfold ratePlus
  exact (((integrable_const (1 : ℝ)).add (hQ.integrableOn v T)).sub
    (integrable_const m)).div_const _

lemma integrableOn_rateMinus (hQ : IsUnitStat Q) (v : CakeValuation) (T : Set ℝ) (m : ℝ) :
    IntegrableOn (fun x => rateMinus M Q m x) T v.measure := by
  unfold rateMinus
  exact (((integrable_const (1 : ℝ)).sub (hQ.integrableOn v T)).add
    (integrable_const m)).div_const _

/-- The unrounded arm values differ by `(∫_T Q dv - m v(T)) / M`. -/
theorem armTargets_sub (hQ : IsUnitStat Q) (hM : 1 ≤ M) (v : CakeValuation) (T : Set ℝ)
    (m : ℝ) :
    (∫ x in T, ratePlus M Q m x ∂v.measure) - (∫ x in T, rateMinus M Q m x ∂v.measure) =
      (qInt v Q T - m * v.val T) / M := by
  rw [← integral_sub (integrableOn_ratePlus hQ v T m) (integrableOn_rateMinus hQ v T m)]
  simp_rw [ratePlus_sub_rateMinus hM]
  rw [integral_div, integral_sub (hQ.integrableOn v T) (integrable_const m)]
  simp [qInt, CakeValuation.val, Measure.real, mul_comm]

/-- **Unrounded preference of the `+` reader** (lines 1626–1627): with `Q`-means `q⁻, q⁺` on `T`,
`q⁺ - q⁻ ≥ Γ/2`, and midpoint `m = (q⁻ + q⁺)/2`, the `+` reader prefers the `+` piece by
`v(T) (q⁺ - m) / M ≥ v(T) Γ / (4M)`. -/
theorem plus_reader_prefers (hQ : IsUnitStat Q) (hM : 1 ≤ M) (v : CakeValuation) {T : Set ℝ}
    (hT : 0 < v.val T) {qm qp Γ : ℝ} (hqp : qMean v Q T = qp) (hgap : Γ / 2 ≤ qp - qm) :
    (∫ x in T, ratePlus M Q ((qm + qp) / 2) x ∂v.measure) -
        (∫ x in T, rateMinus M Q ((qm + qp) / 2) x ∂v.measure) =
      v.val T * (qp - (qm + qp) / 2) / M ∧
    v.val T * Γ / (4 * M) ≤
      (∫ x in T, ratePlus M Q ((qm + qp) / 2) x ∂v.measure) -
        (∫ x in T, rateMinus M Q ((qm + qp) / 2) x ∂v.measure) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [armTargets_sub hQ hM v T, qInt_eq_qMean_mul v hT, hqp]
  refine ⟨by ring, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hMpos]
  have h1 : v.val T * M * Γ ≤ v.val T * M * (2 * (qp - qm)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- **Unrounded preference of the `-` reader** (lines 1626–1627). -/
theorem minus_reader_prefers (hQ : IsUnitStat Q) (hM : 1 ≤ M) (v : CakeValuation) {T : Set ℝ}
    (hT : 0 < v.val T) {qm qp Γ : ℝ} (hqm : qMean v Q T = qm) (hgap : Γ / 2 ≤ qp - qm) :
    (∫ x in T, rateMinus M Q ((qm + qp) / 2) x ∂v.measure) -
        (∫ x in T, ratePlus M Q ((qm + qp) / 2) x ∂v.measure) =
      v.val T * ((qm + qp) / 2 - qm) / M ∧
    v.val T * Γ / (4 * M) ≤
      (∫ x in T, rateMinus M Q ((qm + qp) / 2) x ∂v.measure) -
        (∫ x in T, ratePlus M Q ((qm + qp) / 2) x ∂v.measure) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub := armTargets_sub hQ hM v T ((qm + qp) / 2)
  rw [qInt_eq_qMean_mul v hT, hqm] at hsub
  have hneg : (∫ x in T, rateMinus M Q ((qm + qp) / 2) x ∂v.measure) -
      (∫ x in T, ratePlus M Q ((qm + qp) / 2) x ∂v.measure) =
      v.val T * ((qm + qp) / 2 - qm) / M := by
    rw [← neg_sub, hsub]; ring
  refine ⟨hneg, ?_⟩
  rw [hneg, div_le_div_iff₀ (by positivity) hMpos]
  have h1 : v.val T * M * Γ ≤ v.val T * M * (2 * (qp - qm)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end OptionRates

/-- The parameter inequality behind the rounded preference margin (line 1631):
for `1 ≤ M ≤ k^2` and `e < α/2`, `(α - e) Γ / (4M) - h/2 > h`. -/
theorem option_margin_param {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hMk : M ≤ k ^ 2) {Γ e : ℝ}
    (hΓ0 : 0 < Γ) (he0 : 0 ≤ e) (he : e < alphaR k / 2) :
    hR k Γ < (alphaR k - e) * Γ / (4 * M) - hR k Γ / 2 := by
  have hα := alphaR_pos hk
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hK : (M : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hMk
  have hk2 := k_sq_ge_one hk
  unfold hR
  have hK0 : (0 : ℝ) < (k : ℝ) ^ 2 := by linarith
  have key : 3 / 2 * (alphaR k * Γ / (100 * (k : ℝ) ^ 2)) < (alphaR k - e) * Γ / (4 * M) := by
    rw [show 3 / 2 * (alphaR k * Γ / (100 * (k : ℝ) ^ 2)) =
        3 * alphaR k * Γ / (200 * (k : ℝ) ^ 2) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : alphaR k * Γ * M ≤ alphaR k * Γ * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : 0 < (200 * (alphaR k - e) - 12 * alphaR k) * (Γ * (k : ℝ) ^ 2) :=
      mul_pos (by linarith) (by positivity)
    nlinarith
  linarith

/-- **Rounded preference margin** (lines 1630–1632): if the unrounded preference is at least
`(α - e) Γ s / (4M)` and each arm is rounded to accuracy `h s / 4`, then the reader's strict
preference exceeds `(α - e) Γ s / (4M) - h s / 2 > h s`. -/
theorem rounded_pref_margin {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hMk : M ≤ k ^ 2) {Γ e s : ℝ}
    (hΓ0 : 0 < Γ) (he0 : 0 ≤ e) (he : e < alphaR k / 2) (hs : 0 < s)
    {tWin tLose aWin aLose : ℝ}
    (hpref : (alphaR k - e) * Γ * s / (4 * M) ≤ tWin - tLose)
    (hW : |aWin - tWin| ≤ hR k Γ * s / 4) (hL : |aLose - tLose| ≤ hR k Γ * s / 4) :
    (alphaR k - e) * Γ * s / (4 * M) - hR k Γ * s / 2 ≤ aWin - aLose ∧
    hR k Γ * s < (alphaR k - e) * Γ * s / (4 * M) - hR k Γ * s / 2 := by
  have h1 := (abs_le.mp hW).1
  have h2 := (abs_le.mp hL).2
  refine ⟨by linarith, ?_⟩
  have hp := option_margin_param hk hM hMk hΓ0 he0 he
  have := mul_lt_mul_of_pos_right hp hs
  have heq : ((alphaR k - e) * Γ / (4 * M) - hR k Γ / 2) * s =
      (alphaR k - e) * Γ * s / (4 * M) - hR k Γ * s / 2 := by ring
  linarith

/-- The unrounded preference bound in units: with `v(T) ≥ (α - e) s`, the reader's unrounded
preference `v(T) Γ / (4M)` is at least `(α - e) Γ s / (4M)`. -/
lemma pref_units {M : ℕ} (hM : 1 ≤ M) {Γ e s α vT d : ℝ} (hΓ : 0 < Γ)
    (hvT : (α - e) * s ≤ vT) (hd : vT * Γ / (4 * M) ≤ d) :
    (α - e) * Γ * s / (4 * M) ≤ d := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  calc (α - e) * Γ * s / (4 * M) = ((α - e) * s) * Γ / (4 * M) := by ring
    _ ≤ vT * Γ / (4 * M) := by gcongr
    _ ≤ d := hd

/-! ## Section 5: Posted scores and entrance regrets (lines 1633–1638) -/

section PostedScores

variable {Buyer Title : Type*}

/-- Comparison of shortfalls: if every open difference in row `i` grows by at most `c ≥ 0`, the
row shortfall grows by at most `c`. -/
lemma rowShortfall_le_add_of_diff [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] (G : BipOpenGraph Buyer Title) (A A' : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (i : Buyer) {c : ℝ} (hc : 0 ≤ c)
    (hdiff : ∀ l, (i, l) ∈ G.edges → A' i l - A' i (M i) ≤ A i l - A i (M i) + c) :
    G.rowShortfall A' M i ≤ G.rowShortfall A M i + c := by
  by_cases hne : (G.neighbors i).Nonempty
  · have hA' : G.rowShortfall A' M i = (G.neighbors i).sup' hne (fun l => A' i l - A' i (M i)) := by
      simp [BipOpenGraph.rowShortfall, hne]
    rw [hA']
    refine Finset.sup'_le _ _ (fun l hl => ?_)
    have hl' : (i, l) ∈ G.edges := G.mem_neighbors.mp hl
    have h1 := hdiff l hl'
    have h2 := G.sub_le_rowShortfall A M hl'
    linarith
  · simp [BipOpenGraph.rowShortfall, hne, hc]

/-- Shortfall is antitone in the open graph (closing incidences cannot increase it), as long as the
matched incidence stays open. -/
lemma rowShortfall_mono_graph [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] {G G' : BipOpenGraph Buyer Title} (hsub : G'.edges ⊆ G.edges)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (i : Buyer) (hMi : (i, M i) ∈ G.edges) :
    G'.rowShortfall A M i ≤ G.rowShortfall A M i := by
  by_cases hne : (G'.neighbors i).Nonempty
  · have hA' : G'.rowShortfall A M i = (G'.neighbors i).sup' hne (fun l => A i l - A i (M i)) := by
      simp [BipOpenGraph.rowShortfall, hne]
    rw [hA']
    refine Finset.sup'_le _ _ (fun l hl => ?_)
    exact G.sub_le_rowShortfall A M (hsub (G'.mem_neighbors.mp hl))
  · simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
    exact G.rowShortfall_nonneg_of_mem A hMi

/-- An open title trails the matched title by at most the row shortfall. -/
lemma le_of_rowShortfall_le [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {i : Buyer} {l : Title} (hl : (i, l) ∈ G.edges) {c : ℝ}
    (hc : G.rowShortfall A M i ≤ c) : A i l ≤ A i (M i) + c := by
  have := G.sub_le_rowShortfall A M hl
  linarith

/-- Refund perturbation: if the actual scores differ from the ideal ones by errors whose absolute
values sum to at most `S`, then every difference changes by at most `S`. -/
lemma diff_le_of_errors [Fintype Title] [DecidableEq Title] {a a' err : Title → ℝ}
    (herr : ∀ l, a' l = a l + err l) {S : ℝ} (hS : ∑ l, |err l| ≤ S) (l m : Title) :
    a' l - a' m ≤ a l - a m + S := by
  rw [herr l, herr m]
  by_cases hlm : l = m
  · subst hlm
    have : 0 ≤ S := le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hS
    linarith
  · have hpair : |err l| + |err m| ≤ ∑ l', |err l'| := by
      have hsub : ({l, m} : Finset Title) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => abs_nonneg (err x))
      rwa [Finset.sum_pair hlm] at this
    have h1 := le_abs_self (err l)
    have h2 := neg_abs_le (err m)
    linarith

/-- The posted score at title `l` in row `i`: the old holding plus, in each option pair `r` at `l`,
the larger of `i`'s values for its two arms (line 1633). -/
noncomputable def postedScore [DecidableEq Title] {P : Type*} [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title)
    (aP aM : P → Buyer → ℝ) (i : Buyer) (l : Title) : ℝ :=
  A i l + ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), max (aP r i) (aM r i)

lemma le_postedScore [DecidableEq Title] {P : Type*} [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title)
    {aP aM : P → Buyer → ℝ} {i : Buyer} (hP : ∀ r, 0 ≤ aP r i) (l : Title) :
    A i l ≤ postedScore A ttl aP aM i l := by
  unfold postedScore
  have : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), max (aP r i) (aM r i) :=
    Finset.sum_nonneg (fun r _ => le_max_of_le_left (hP r))
  linarith

lemma postedScore_le [DecidableEq Title] {P : Type*} [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title)
    {aP aM : P → Buyer → ℝ} {i : Buyer} (hP : ∀ r, 0 ≤ aP r i) (hM : ∀ r, 0 ≤ aM r i)
    (l : Title) :
    postedScore A ttl aP aM i l ≤ A i l + ∑ r, (aP r i + aM r i) := by
  unfold postedScore
  have h1 : ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), max (aP r i) (aM r i) ≤
      ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), (aP r i + aM r i) :=
    Finset.sum_le_sum (fun r _ => max_le (by linarith [hM r]) (by linarith [hP r]))
  have h2 : ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), (aP r i + aM r i) ≤
      ∑ r, (aP r i + aM r i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun r _ _ => add_nonneg (hP r) (hM r))
  linarith

/-- **Options add at most `v_i(T)` to the regret** (line 1635). -/
theorem rowShortfall_postedScore_le [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] {P : Type*} [Fintype P] (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (ttl : P → Title) {aP aM : P → Buyer → ℝ} (M : Buyer ≃ Title)
    (i : Buyer) (hP : ∀ r, 0 ≤ aP r i) (hM : ∀ r, 0 ≤ aM r i) {vT : ℝ}
    (hvT : ∑ r, (aP r i + aM r i) ≤ vT) :
    G.rowShortfall (postedScore A ttl aP aM) M i ≤ G.rowShortfall A M i + vT := by
  have hvT0 : 0 ≤ vT :=
    le_trans (Finset.sum_nonneg (fun r _ => add_nonneg (hP r) (hM r))) hvT
  refine rowShortfall_le_add_of_diff G A _ M i hvT0 (fun l _ => ?_)
  have h1 := postedScore_le A ttl hP hM l
  have h2 := le_postedScore A ttl (aM := aM) hP (M i)
  linarith

end PostedScores

/-- **Round-1 retained value** (line 1634): after refunds with total value at most
`v(U) - U_i + e s` and reserves `T, R` of values at most `(α + e) s` and `(ρ + e) s`, the remainder
`L` keeps at least three quarters of the residual value `U_i ≥ 8 s`. -/
theorem round1_L_large {vU U s sumF vT vR vL e α ρ : ℝ} (hs : 0 < s) (hU : 8 * s ≤ U)
    (hpart : vL = vU - sumF - vT - vR) (hF : sumF ≤ vU - U + e * s)
    (hT : vT ≤ (α + e) * s) (hR : vR ≤ (ρ + e) * s) (hsmall : α + ρ + 3 * e ≤ 2) :
    3 / 4 * U ≤ vL := by
  have : (α + ρ + 3 * e) * s ≤ 2 * s := by nlinarith
  nlinarith

/-- **Round-1 posted entrance regret** (lines 1633–1636): the old regret is at most `N^{-8} U_i`
plus the refunds' error `e s_i`, the options add at most `v_i(T) ≤ (α + e) s_i`, and
`v_i(L) ≥ (3/4) U_i` with `U_i ≥ 8 s_i`. Then the posted regret is below `3 N^{-8} v_i(L)`. -/
theorem round1_entrance_regret {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he0 : 0 ≤ e)
    (he : e < alphaR k / 2) {U s vL vT old : ℝ} (hs : 0 < s) (hU : 8 * s ≤ U)
    (hL : 3 / 4 * U ≤ vL) (hold : old ≤ ((bigN k : ℝ) ^ 8)⁻¹ * U + e * s)
    (hT : vT ≤ (alphaR k + e) * s) :
    old + vT < 3 * ((bigN k : ℝ) ^ 8)⁻¹ * vL := by
  have hα := alphaR_pos hk
  have hα8 : alphaR k ≤ ((bigN k : ℝ) ^ 8)⁻¹ := alphaR_le_inv_pow hk (by norm_num)
  have hN8 := inv_pow_bigN_pos hk 8
  have hUpos : 0 < U := by linarith
  have h1 : (alphaR k + 2 * e) * s ≤ 2 * ((bigN k : ℝ) ^ 8)⁻¹ * s := by
    have : alphaR k + 2 * e ≤ 2 * ((bigN k : ℝ) ^ 8)⁻¹ := by linarith
    nlinarith
  have h2 : 2 * ((bigN k : ℝ) ^ 8)⁻¹ * s ≤ ((bigN k : ℝ) ^ 8)⁻¹ * U / 4 := by nlinarith
  have h3 : 3 * ((bigN k : ℝ) ^ 8)⁻¹ * (3 / 4 * U) ≤ 3 * ((bigN k : ℝ) ^ 8)⁻¹ * vL := by
    gcongr
  nlinarith

/-- **Later-round retained value** (line 1637): `v_i(L) ≥ 0.9 s_i`. -/
theorem later_L_large {s vT vR vL e α ρ : ℝ} (hs : 0 < s) (hpart : vL = s - vT - vR)
    (hT : vT ≤ (α + e) * s) (hR : vR ≤ (ρ + e) * s) (hsmall : α + ρ + 2 * e ≤ 1 / 10) :
    9 / 10 * s ≤ vL := by
  nlinarith

/-- **Later-round posted entrance regret** (lines 1637–1638): incoming regret below `N^{-12} s_i`
plus options of value at most `(α + e) s_i` stay below `3 N^{-8} v_i(L)`. -/
theorem later_entrance_regret {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he0 : 0 ≤ e)
    (he : e < alphaR k / 2) {s vL vT old : ℝ} (hs : 0 < s) (hold : old < ((bigN k : ℝ) ^ 12)⁻¹ * s)
    (hT : vT ≤ (alphaR k + e) * s) (hL : 9 / 10 * s ≤ vL) :
    old + vT < 3 * ((bigN k : ℝ) ^ 8)⁻¹ * vL := by
  have hα12 : alphaR k ≤ ((bigN k : ℝ) ^ 12)⁻¹ := alphaR_le_inv_pow hk (by norm_num)
  have hN12_8 : ((bigN k : ℝ) ^ 12)⁻¹ ≤ ((bigN k : ℝ) ^ 9)⁻¹ := inv_pow_bigN_anti hk (by norm_num)
  have hN9 := inv_pow_bigN_succ_le hk 8
  have hN8 := inv_pow_bigN_pos hk 8
  have h1 : old + vT < 3 * ((bigN k : ℝ) ^ 12)⁻¹ * s := by nlinarith
  have h2 : 3 * ((bigN k : ℝ) ^ 12)⁻¹ * s ≤ 3 * ((bigN k : ℝ) ^ 8)⁻¹ * (9 / 10 * s) := by
    have : ((bigN k : ℝ) ^ 12)⁻¹ ≤ ((bigN k : ℝ) ^ 8)⁻¹ * (9 / 10) := by
      have : ((bigN k : ℝ) ^ 8)⁻¹ / 1000 ≤ ((bigN k : ℝ) ^ 8)⁻¹ * (9 / 10) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    nlinarith
  have h3 : 3 * ((bigN k : ℝ) ^ 8)⁻¹ * (9 / 10 * s) ≤ 3 * ((bigN k : ℝ) ^ 8)⁻¹ * vL := by gcongr
  linarith

/-- The relative accuracy of the `L` allocation is inverse-polynomial: `s_i / v_i(L) ≥ λ` (line 1640).
In the first round `v_i(L) ≤ v_i(U) = s_i / λ`; later `v_i(L) ≤ s_i`. Hence the Lemma B.1 accuracy
`k^{-b} v_i(L)` is at most `e s_i` whenever `k^{-b} ≤ e λ` and `λ ≤ 1`. -/
theorem B1_accuracy_units {lam vL s e kb : ℝ} (hlam : 0 < lam) (hL : lam * vL ≤ s)
    (hvL : 0 ≤ vL) (hkb : 0 ≤ kb) (hkb' : kb ≤ e * lam) :
    kb * vL ≤ e * s := by
  have he : 0 ≤ e := by
    by_contra hneg
    have : e * lam < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hlam
    linarith
  calc kb * vL ≤ e * lam * vL := by gcongr
    _ = e * (lam * vL) := by ring
    _ ≤ e * s := by gcongr

/-! ## Section 6: Arm assignment, incidence closure, and the round invariants (lines 1639–1650) -/

section ArmAssignment

variable {Buyer Title P : Type*}

/-- The holder of title `l` under matching `M'` chooses the `+` arm of pair `r` iff she weakly
prefers it. -/
def choosesPlus (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ) (r : P) : Prop :=
  aM r (M'.symm (ttl r)) ≤ aP r (M'.symm (ttl r))

noncomputable instance (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ) (r : P) :
    Decidable (choosesPlus M' ttl aP aM r) := by
  unfold choosesPlus; infer_instance

/-- Value in row `i` of the arm the holder chooses in pair `r`. -/
noncomputable def chosenVal (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (r : P) (i : Buyer) : ℝ :=
  if choosesPlus M' ttl aP aM r then aP r i else aM r i

/-- Value in row `i` of the arm left unchosen in pair `r` (saved for `Z`). -/
noncomputable def unchosenVal (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (r : P) (i : Buyer) : ℝ :=
  if choosesPlus M' ttl aP aM r then aM r i else aP r i

lemma chosenVal_le_max (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (r : P) (i : Buyer) : chosenVal M' ttl aP aM r i ≤ max (aP r i) (aM r i) := by
  unfold chosenVal; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma chosenVal_holder (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (r : P) : chosenVal M' ttl aP aM r (M'.symm (ttl r)) =
      max (aP r (M'.symm (ttl r))) (aM r (M'.symm (ttl r))) := by
  unfold chosenVal choosesPlus
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (not_le.mp h))).symm

lemma chosenVal_add_unchosenVal (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (r : P) (i : Buyer) :
    chosenVal M' ttl aP aM r i + unchosenVal M' ttl aP aM r i = aP r i + aM r i := by
  unfold chosenVal unchosenVal; split_ifs <;> ring

/-- The realized score after the round: old holding, the chosen arms at `l`, and the `L`-grant. -/
noncomputable def realizedScore [DecidableEq Title] [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (g : Buyer → Title → ℝ) (M' : Buyer ≃ Title) (i : Buyer) (l : Title) : ℝ :=
  A i l + ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), chosenVal M' ttl aP aM r i + g i l

/-- The table handed to Lemma B.1 after the allocation: posted scores plus `L`-grants. -/
noncomputable def finalPosted [DecidableEq Title] [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (g : Buyer → Title → ℝ) (i : Buyer) (l : Title) : ℝ :=
  postedScore A ttl aP aM i l + g i l

/-- Every rival title realizes at most its posted score in each row (line 1642). -/
lemma realizedScore_le_finalPosted [DecidableEq Title] [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title)
    (aP aM : P → Buyer → ℝ) (g : Buyer → Title → ℝ) (M' : Buyer ≃ Title) (i : Buyer)
    (l : Title) : realizedScore A ttl aP aM g M' i l ≤ finalPosted A ttl aP aM g i l := by
  unfold realizedScore finalPosted postedScore
  have : ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), chosenVal M' ttl aP aM r i ≤
      ∑ r ∈ Finset.univ.filter (fun r => ttl r = l), max (aP r i) (aM r i) :=
    Finset.sum_le_sum (fun r _ => chosenVal_le_max M' ttl aP aM r i)
  linarith

/-- The holder realizes her posted score exactly (lines 1641–1642). -/
lemma realizedScore_holder [DecidableEq Title] [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (g : Buyer → Title → ℝ) (M' : Buyer ≃ Title) (i : Buyer) :
    realizedScore A ttl aP aM g M' i (M' i) = finalPosted A ttl aP aM g i (M' i) := by
  unfold realizedScore finalPosted postedScore
  congr 2
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr' : ttl r = M' i := (Finset.mem_filter.mp hr).2
  have hi : M'.symm (ttl r) = i := by rw [hr']; exact M'.symm_apply_apply i
  have := chosenVal_holder M' ttl aP aM r
  rw [hi] at this
  exact this

/-- **Open regret after the round is at most the Lemma B.1 accuracy** (line 1643). -/
theorem realized_rowShortfall_le [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] [Fintype P] (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (ttl : P → Title) (aP aM : P → Buyer → ℝ) (g : Buyer → Title → ℝ) (M' : Buyer ≃ Title)
    (i : Buyer) {c : ℝ}
    (hB1 : G.rowShortfall (finalPosted A ttl aP aM g) M' i ≤ c) :
    G.rowShortfall (realizedScore A ttl aP aM g M') M' i ≤ c := by
  have := rowShortfall_le_add_of_diff G (finalPosted A ttl aP aM g)
    (realizedScore A ttl aP aM g M') M' i (le_refl 0) (fun l _ => by
      have h1 := realizedScore_le_finalPosted A ttl aP aM g M' i l
      have h2 := realizedScore_holder A ttl aP aM g M' i
      linarith)
  linarith

/-- In row `u`, the realized score at `ttl r` loses at least `|aP r u - aM r u|` against the
posted score when `u`'s preferred arm of pair `r` is not chosen. -/
lemma realizedScore_le_of_lost [DecidableEq Title] [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (g : Buyer → Title → ℝ) (M' : Buyer ≃ Title) (u : Buyer) (r : P) :
    realizedScore A ttl aP aM g M' u (ttl r) ≤
      finalPosted A ttl aP aM g u (ttl r) -
        (max (aP r u) (aM r u) - chosenVal M' ttl aP aM r u) := by
  unfold realizedScore finalPosted postedScore
  set S := Finset.univ.filter (fun r' => ttl r' = ttl r) with hS
  have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
  have hsplit : ∑ r' ∈ S, max (aP r' u) (aM r' u) - ∑ r' ∈ S, chosenVal M' ttl aP aM r' u =
      ∑ r' ∈ S, (max (aP r' u) (aM r' u) - chosenVal M' ttl aP aM r' u) := by
    rw [Finset.sum_sub_distrib]
  have hge : (max (aP r u) (aM r u) - chosenVal M' ttl aP aM r u) ≤
      ∑ r' ∈ S, (max (aP r' u) (aM r' u) - chosenVal M' ttl aP aM r' u) :=
    Finset.single_le_sum (f := fun r' => max (aP r' u) (aM r' u) - chosenVal M' ttl aP aM r' u)
      (fun r' _ => sub_nonneg.mpr (chosenVal_le_max M' ttl aP aM r' u)) hr
  linarith

/-- The reader of pair `r` whose preferred arm was lost: the `-` reader if the holder chose `+`,
and the `+` reader otherwise. -/
noncomputable def loserOf (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (rdM rdP : P → Buyer) (r : P) : Buyer :=
  if choosesPlus M' ttl aP aM r then rdM r else rdP r

/-- The reader of pair `r` whose preferred arm was chosen. -/
noncomputable def winnerOf (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (rdM rdP : P → Buyer) (r : P) : Buyer :=
  if choosesPlus M' ttl aP aM r then rdP r else rdM r

/-- **Incidence closure** (lines 1643–1645): in every triple, the reader whose preferred arm was
lost trails at that title by at least `(h - e) s`, measured against her newly matched title — the
witness of the closure. Here the strict preferences exceed `h s` and Lemma B.1 leaves open
shortfall at most `e s`. -/
theorem loser_trails [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] [Fintype P] (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (ttl : P → Title)
    (aP aM : P → Buyer → ℝ) (g : Buyer → Title → ℝ) (M' : Buyer ≃ Title)
    (rdM rdP : P → Buyer) (sU : Buyer → ℝ) {h e : ℝ}
    (hprefP : ∀ r, h * sU (rdP r) < aP r (rdP r) - aM r (rdP r))
    (hprefM : ∀ r, h * sU (rdM r) < aM r (rdM r) - aP r (rdM r))
    (hopen : ∀ r, (rdM r, ttl r) ∈ G.edges ∧ (rdP r, ttl r) ∈ G.edges)
    (hB1 : ∀ r, G.rowShortfall (finalPosted A ttl aP aM g) M' (rdM r) ≤ e * sU (rdM r) ∧
      G.rowShortfall (finalPosted A ttl aP aM g) M' (rdP r) ≤ e * sU (rdP r)) (r : P) :
    realizedScore A ttl aP aM g M' (loserOf M' ttl aP aM rdM rdP r) (ttl r) ≤
      realizedScore A ttl aP aM g M' (loserOf M' ttl aP aM rdM rdP r)
          (M' (loserOf M' ttl aP aM rdM rdP r)) -
        (h - e) * sU (loserOf M' ttl aP aM rdM rdP r) := by
  set u := loserOf M' ttl aP aM rdM rdP r with hu
  have hlost : h * sU u < max (aP r u) (aM r u) - chosenVal M' ttl aP aM r u := by
    unfold loserOf at hu
    unfold chosenVal
    by_cases hc : choosesPlus M' ttl aP aM r
    · simp only [hc, ↓reduceIte] at hu ⊢
      rw [hu]
      have := hprefM r
      have := le_max_right (aP r (rdM r)) (aM r (rdM r))
      linarith
    · simp only [hc, ↓reduceIte] at hu ⊢
      rw [hu]
      have := hprefP r
      have := le_max_left (aP r (rdP r)) (aM r (rdP r))
      linarith
  have h1 := realizedScore_le_of_lost A ttl aP aM g M' u r
  have hopen_u : (u, ttl r) ∈ G.edges := by
    rw [hu]; unfold loserOf; split_ifs
    · exact (hopen r).1
    · exact (hopen r).2
  have hB1u : G.rowShortfall (finalPosted A ttl aP aM g) M' u ≤ e * sU u := by
    rw [hu]; unfold loserOf; split_ifs
    · exact (hB1 r).1
    · exact (hB1 r).2
  have h2 := le_of_rowShortfall_le hopen_u hB1u
  have h3 := realizedScore_holder A ttl aP aM g M' u
  nlinarith

/-- The winner of each pair is the other reader (opposite preferences). -/
lemma loserOf_ne_winnerOf (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (rdM rdP : P → Buyer) (hdist : ∀ r, rdM r ≠ rdP r) (r : P) :
    loserOf M' ttl aP aM rdM rdP r ≠ winnerOf M' ttl aP aM rdM rdP r := by
  unfold loserOf winnerOf; split_ifs
  · exact hdist r
  · exact (hdist r).symm

/-- The holder of a title never loses a pair at her own title. -/
lemma loserOf_ne_holder (M' : Buyer ≃ Title) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (rdM rdP : P → Buyer) (sU : Buyer → ℝ) {h : ℝ} (hsU : ∀ i, 0 ≤ sU i) (hh : 0 ≤ h)
    (hprefP : ∀ r, h * sU (rdP r) < aP r (rdP r) - aM r (rdP r))
    (hprefM : ∀ r, h * sU (rdM r) < aM r (rdM r) - aP r (rdM r)) (r : P) :
    M' (loserOf M' ttl aP aM rdM rdP r) ≠ ttl r := by
  intro heq
  have hhold : M'.symm (ttl r) = loserOf M' ttl aP aM rdM rdP r := by
    rw [← heq]; exact M'.symm_apply_apply _
  unfold loserOf at hhold
  by_cases hc : choosesPlus M' ttl aP aM r
  · simp only [hc, ↓reduceIte] at hhold
    have hc' := hc
    unfold choosesPlus at hc'
    rw [hhold] at hc'
    have := hprefM r
    have := mul_nonneg hh (hsU (rdM r))
    linarith
  · simp only [hc, ↓reduceIte] at hhold
    have hc' := hc
    unfold choosesPlus at hc'
    rw [hhold] at hc'
    have := hprefP r
    have := mul_nonneg hh (hsU (rdP r))
    linarith

/-- **Next-round entrance regret in `R`-units** (lines 1646–1647): an open regret of `e s` is at
most `e/(ρ - e) · v(R)` when `v(R) ≥ (ρ - e) s`. -/
lemma regret_in_R_units {e ρ s vR : ℝ} (he : 0 ≤ e) (heρ : e < ρ) (hR : (ρ - e) * s ≤ vR) :
    e * s ≤ e / (ρ - e) * vR := by
  have hρe : 0 < ρ - e := by linarith
  calc e * s = e / (ρ - e) * ((ρ - e) * s) := by field_simp
    _ ≤ e / (ρ - e) * vR := by gcongr

/-- **Round-1 gain** (lines 1647–1649): the Lemma B.1 gain guarantee and the nonnegative posted
options raise each positive holder's realized score by at least `v_i(L)/(2k) - e s_i` over her
entry holding. -/
theorem round1_gain [DecidableEq Title] [Fintype P] (A : Buyer → Title → ℝ) (ttl : P → Title) (aP aM : P → Buyer → ℝ)
    (g : Buyer → Title → ℝ) (M M' : Buyer ≃ Title) (i : Buyer) (hP : ∀ r, 0 ≤ aP r i)
    {k : ℕ} {vL kb e s : ℝ} (hkb : kb * vL ≤ e * s)
    (hgain : postedScore A ttl aP aM i (M i) + vL / (2 * k) - kb * vL ≤
      finalPosted A ttl aP aM g i (M' i)) :
    A i (M i) + vL / (2 * k) - e * s ≤ realizedScore A ttl aP aM g M' i (M' i) := by
  rw [realizedScore_holder]
  have := le_postedScore A ttl (aM := aM) hP (M i)
  linarith

end ArmAssignment

/-- **Frozen titles are covered after round 1** (lines 1648–1649): with entry margin at most
`N^{-8} U_i + e s_i` against a frozen title, `v_i(L) ≥ (3/4) U_i`, `U_i ≥ 8 s_i` and the round-1
gain `v_i(L)/(2k) - e s_i`, the holder beats every frozen title by more than `N^{-9} s_i`. -/
theorem frozen_margin {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : e < alphaR k / 2)
    {U s vL entry frozen new : ℝ} (hs : 0 < s) (hU : 8 * s ≤ U) (hL : 3 / 4 * U ≤ vL)
    (hentry : frozen ≤ entry + ((bigN k : ℝ) ^ 8)⁻¹ * U + e * s)
    (hgain : entry + vL / (2 * k) - e * s ≤ new) :
    frozen + ((bigN k : ℝ) ^ 9)⁻¹ * s < new := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set c := ((bigN k : ℝ) ^ 8)⁻¹ with hc_def
  have hc : 0 < c := inv_pow_bigN_pos hk 8
  have hα8 : alphaR k ≤ c := alphaR_le_inv_pow hk (by norm_num)
  have h98 : ((bigN k : ℝ) ^ 9)⁻¹ ≤ c := inv_pow_bigN_anti hk (by norm_num)
  have hNpos := bigN_pos hk
  have hcN : c * (1000 * k) ≤ 1 := by
    have h81 : c ≤ ((bigN k : ℝ) ^ 1)⁻¹ := inv_pow_bigN_anti hk (by norm_num)
    rw [pow_one] at h81
    rw [← bigN_eq]
    calc c * (bigN k : ℝ) ≤ (bigN k : ℝ)⁻¹ * (bigN k : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have hUpos : 0 < U := by linarith
  have hvL : 3 * U / (8 * k) ≤ vL / (2 * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h375 : 375 * U * c ≤ 3 * U / (8 * k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsmall : c * U + 2 * e * s + ((bigN k : ℝ) ^ 9)⁻¹ * s ≤ 5 / 4 * U * c := by
    have h1 : 2 * e * s ≤ c * s := by nlinarith
    have h2 : ((bigN k : ℝ) ^ 9)⁻¹ * s ≤ c * s := by nlinarith
    nlinarith
  have hpos : 0 < U * c := mul_pos hUpos hc
  nlinarith

/-! ## Section 7: Choosing which readers compare — quota doubling (lines 1618–1623, 1651–1659) -/

/-- Number of opposite readers `d = min{q, ⌊t/s⌋}` given to each smaller-side reader (line 1620). -/
def pairDeg (q s t : ℕ) : ℕ := min q (t / s)

/-- The smaller side's quota doubles iff `d = q` (line 1621). -/
def nextQuota (q s t : ℕ) : ℕ := if pairDeg q s t = q then 2 * q else q

lemma pairDeg_le_quota (q s t : ℕ) : pairDeg q s t ≤ q := Nat.min_le_left _ _

lemma pairDeg_le_div (q s t : ℕ) : pairDeg q s t ≤ t / s := Nat.min_le_right _ _

lemma mul_pairDeg_le (q s t : ℕ) : s * pairDeg q s t ≤ t :=
  (Nat.mul_le_mul_left s (pairDeg_le_div q s t)).trans (Nat.mul_div_le t s)

lemma pairDeg_pos {q s t : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hst : s ≤ t) : 1 ≤ pairDeg q s t :=
  le_min hq (Nat.div_pos hst hs)

/-! ### The concrete pairing at one title -/

/-- Pair the readers of the smaller side `small` with consecutive blocks of `d` readers of the
larger side `large`: the `j`-th smaller-side reader receives readers `j d, …, j d + d - 1`. -/
def blockPairs {β : Type*} : List β → List β → ℕ → List (β × β)
  | [], _, _ => []
  | u :: us, large, d => (large.take d).map (fun v => (u, v)) ++ blockPairs us (large.drop d) d

lemma length_blockPairs {β : Type*} (small large : List β) (d : ℕ)
    (hlen : small.length * d ≤ large.length) :
    (blockPairs small large d).length = small.length * d := by
  induction small generalizing large with
  | nil => simp [blockPairs]
  | cons u us ih =>
      simp only [List.length_cons] at hlen
      have hd : d ≤ large.length := by nlinarith
      have hrest : us.length * d ≤ (large.drop d).length := by
        rw [List.length_drop]; rw [Nat.succ_mul] at hlen; omega
      simp only [blockPairs, List.length_append, List.length_map, List.length_take,
        ih _ hrest, List.length_cons, min_eq_left hd]
      ring

lemma mem_blockPairs {β : Type*} {small large : List β} {d : ℕ} {p : β × β}
    (hp : p ∈ blockPairs small large d) : p.1 ∈ small ∧ p.2 ∈ large := by
  induction small generalizing large with
  | nil => simp [blockPairs] at hp
  | cons u us ih =>
      simp only [blockPairs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨v, hv, rfl⟩ | hp
      · exact ⟨List.mem_cons_self, List.mem_of_mem_take hv⟩
      · obtain ⟨h1, h2⟩ := ih hp
        exact ⟨List.mem_cons_of_mem u h1, List.mem_of_mem_drop h2⟩

/-- **Survivors of the smaller side close all their targets** (lines 1652–1653): if every pair
loses at least one of its readers (the set `C` of closed readers), then the surviving smaller-side
readers times `d` is at most the number of closed larger-side readers. -/
lemma survivors_mul_le_closed {β : Type*} (C : β → Prop) [DecidablePred C]
    (small large : List β) (d : ℕ) (hlen : small.length * d ≤ large.length)
    (hclose : ∀ p ∈ blockPairs small large d, C p.1 ∨ C p.2) :
    (small.filter (fun u => ¬ C u)).length * d ≤ (large.filter (fun v => C v)).length := by
  induction small generalizing large with
  | nil => simp
  | cons u us ih =>
      simp only [List.length_cons] at hlen
      have hd : d ≤ large.length := by nlinarith
      have hrest : us.length * d ≤ (large.drop d).length := by
        rw [List.length_drop]; rw [Nat.succ_mul] at hlen; omega
      have hih := ih (large.drop d) hrest (fun p hp => hclose p (by
        simp only [blockPairs, List.mem_append]; exact Or.inr hp))
      have hsplit : (large.filter (fun v => C v)).length =
          ((large.take d).filter (fun v => C v)).length +
            ((large.drop d).filter (fun v => C v)).length := by
        conv_lhs => rw [← List.take_append_drop d large]
        rw [List.filter_append, List.length_append]
      rw [hsplit]
      by_cases hu : C u
      · simp only [List.filter_cons, hu, not_true_eq_false, decide_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hall : ∀ v ∈ large.take d, C v := by
          intro v hv
          have := hclose (u, v) (by
            simp only [blockPairs, List.mem_append, List.mem_map]
            exact Or.inl ⟨v, hv, rfl⟩)
          exact this.resolve_left hu
        have hblock : ((large.take d).filter (fun v => C v)).length = d := by
          rw [List.filter_eq_self.mpr (fun v hv => by simpa using hall v hv), List.length_take,
            min_eq_left hd]
        simp only [List.filter_cons, hu, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        rw [hblock]
        nlinarith

/-! ### Counting states and the quota-doubling transition -/

/-- Counting state of one title: open readers `a, b` on the two sides and their quotas. -/
structure TitleCount where
  a : ℕ
  b : ℕ
  qA : ℕ
  qB : ℕ

namespace TitleCount

/-- A title is mixed when both sides have open readers. -/
def Mixed (st : TitleCount) : Prop := 1 ≤ st.a ∧ 1 ≤ st.b

instance (st : TitleCount) : Decidable st.Mixed := by unfold Mixed; infer_instance

/-- Number of triples formed at this title in the current round (lines 1620–1622). -/
def triples (st : TitleCount) : ℕ :=
  if st.a = 0 ∨ st.b = 0 then 0
  else if st.a ≤ st.b then st.a * pairDeg st.qA st.a st.b
  else st.b * pairDeg st.qB st.b st.a

lemma triples_le_add (st : TitleCount) : st.triples ≤ st.a + st.b := by
  unfold triples
  split_ifs
  · omega
  · exact (mul_pairDeg_le _ _ _).trans (by omega)
  · exact (mul_pairDeg_le _ _ _).trans (by omega)

lemma triples_pos {st : TitleCount} (hm : st.Mixed) (hqA : 1 ≤ st.qA) (hqB : 1 ≤ st.qB) :
    1 ≤ st.triples := by
  unfold triples
  rcases hm with ⟨ha, hb⟩
  have h0 : ¬ (st.a = 0 ∨ st.b = 0) := by omega
  simp only [h0, ↓reduceIte]
  split_ifs with hab
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (by have := pairDeg_pos hqA ha hab; omega))
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (by have := pairDeg_pos hqB hb (by omega : st.b ≤ st.a); omega))

end TitleCount

/-- One valid round at a title (lines 1620–1621, 1652–1653): readers only leave, the smaller side's
quota is updated by `nextQuota`, and every surviving smaller-side reader closed all `d` of her
disjoint targets. -/
def ValidStep (st st' : TitleCount) : Prop :=
  st'.a ≤ st.a ∧ st'.b ≤ st.b ∧
  (if st.a = 0 ∨ st.b = 0 then st'.qA = st.qA ∧ st'.qB = st.qB
   else if st.a ≤ st.b then
     st'.qA = nextQuota st.qA st.a st.b ∧ st'.qB = st.qB ∧
       st'.a * pairDeg st.qA st.a st.b ≤ st.b - st'.b
   else
     st'.qA = st.qA ∧ st'.qB = nextQuota st.qB st.b st.a ∧
       st'.b * pairDeg st.qB st.b st.a ≤ st.a - st'.a)

/-- Key lemma for rounds without doubling (lines 1656–1657): for `1 ≤ s ≤ t`, if the `s'` surviving
smaller-side readers closed `s' ⌊t/s⌋` opposite readers, then the product of the side sizes at
least halves strictly: `2 s' t' < s t`. -/
lemma nonDoubling_halves {s t s' t' : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (_hs' : s' ≤ s)
    (ht' : t' ≤ t) (hclose : s' * (t / s) ≤ t - t') : 2 * (s' * t') < s * t := by
  set d := t / s with hd
  have hd1 : 1 ≤ d := Nat.div_pos hst hs
  have hmod : s * d + t % s = t := Nat.div_add_mod t s
  have hlt : t % s < s := Nat.mod_lt t (by omega)
  have ht2 : t < 2 * s * d := by nlinarith
  have hsd : s' * d ≤ t := hclose.trans (Nat.sub_le t t')
  have ht'le : t' ≤ t - s' * d := by omega
  have hZ : (2 : ℤ) * s' * ((t : ℤ) - s' * d) < (s : ℤ) * t := by
    have ht2Z : (t : ℤ) < 2 * s * d := by exact_mod_cast ht2
    have hd1Z : (1 : ℤ) ≤ d := by exact_mod_cast hd1
    have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have ht1Z : (1 : ℤ) ≤ t := by exact_mod_cast (hs.trans hst)
    have htZ : (0 : ℤ) < t := by linarith
    -- `8 d s' (t - s' d) = 2 t^2 - 2 (t - 2 s' d)^2 ≤ 2 t^2 < 4 s t d`.
    have hsq : 0 ≤ ((t : ℤ) - 2 * s' * d) ^ 2 := sq_nonneg _
    have hkey : 8 * (d : ℤ) * (s' * ((t : ℤ) - s' * d)) < 4 * (d : ℤ) * (s * t) := by
      nlinarith
    nlinarith
  have hNat : 2 * (s' * (t - s' * d)) < s * t := by
    have : ((2 * (s' * (t - s' * d)) : ℕ) : ℤ) < ((s * t : ℕ) : ℤ) := by
      push_cast [hsd]; linarith
    exact_mod_cast this
  calc 2 * (s' * t') ≤ 2 * (s' * (t - s' * d)) := by gcongr
    _ < s * t := hNat

/-- The termination potential `log₂(2ab) + (L + 1 - log₂ q_A) + (L + 1 - log₂ q_B)` with
`L = ⌊log₂ k⌋`. -/
def termPot (L : ℕ) (st : TitleCount) : ℕ :=
  Nat.log 2 (2 * (st.a * st.b)) + (L + 1 - Nat.log 2 st.qA) + (L + 1 - Nat.log 2 st.qB)

lemma log_two_mul (n : ℕ) (hn : n ≠ 0) : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
  rw [mul_comm]; exact Nat.log_mul_base (by norm_num) hn

/-- A strict halving of the product decreases `log₂(2ab)` by at least one. -/
lemma log_prod_drop {P P' : ℕ} (hP : 1 ≤ P) (hlt : 2 * P' < P) :
    Nat.log 2 (2 * P') + 1 ≤ Nat.log 2 (2 * P) := by
  rcases Nat.eq_zero_or_pos P' with h0 | hpos
  · subst h0
    simp only [mul_zero, Nat.log_zero_right, zero_add]
    exact Nat.log_pos (by norm_num) (by omega)
  · rw [log_two_mul P' (by omega), log_two_mul P (by omega)]
    have : Nat.log 2 P' + 1 ≤ Nat.log 2 P := by
      rw [← log_two_mul P' (by omega)]
      exact Nat.log_mono_right (by omega)
    omega

/-- A doubling of a quota `q ≤ k` decreases `L + 1 - log₂ q` by exactly one. -/
lemma quota_term_drop {L k q : ℕ} (hL : L = Nat.log 2 k) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    (L + 1 - Nat.log 2 (2 * q)) + 1 ≤ L + 1 - Nat.log 2 q := by
  rw [log_two_mul q (by omega)]
  have : Nat.log 2 q ≤ L := hL ▸ Nat.log_mono_right hqk
  omega

/-- Invariants carried along the per-title process. -/
structure TitleInv (k : ℕ) (st : TitleCount) : Prop where
  a_le : st.a ≤ k
  b_le : st.b ≤ k
  qA_pos : 1 ≤ st.qA
  qB_pos : 1 ≤ st.qB

lemma ValidStep.inv {k : ℕ} {st st' : TitleCount} (hstep : ValidStep st st')
    (hinv : TitleInv k st) : TitleInv k st' := by
  rcases hstep with ⟨ha, hb, hrest⟩
  refine ⟨ha.trans hinv.a_le, hb.trans hinv.b_le, ?_, ?_⟩ <;>
  · split_ifs at hrest with h0 hab
    · rcases hrest with ⟨h1, h2⟩
      first | (rw [h1]; exact hinv.qA_pos) | (rw [h2]; exact hinv.qB_pos)
    · rcases hrest with ⟨h1, h2, _⟩
      first
        | (rw [h2]; exact hinv.qB_pos)
        | (rw [h1]; unfold nextQuota; split_ifs <;> have := hinv.qA_pos <;> omega)
    · rcases hrest with ⟨h1, h2, _⟩
      first
        | (rw [h1]; exact hinv.qA_pos)
        | (rw [h2]; unfold nextQuota; split_ifs <;> have := hinv.qB_pos <;> omega)

/-- **Every mixed round decreases the termination potential** (lines 1655–1658). -/
lemma ValidStep.termPot_drop {k L : ℕ} (hL : L = Nat.log 2 k) {st st' : TitleCount}
    (hstep : ValidStep st st') (hinv : TitleInv k st) (hm : st.Mixed) :
    termPot L st' + 1 ≤ termPot L st := by
  rcases hstep with ⟨ha, hb, hrest⟩
  rcases hm with ⟨ha1, hb1⟩
  have h0 : ¬ (st.a = 0 ∨ st.b = 0) := by omega
  simp only [h0, ↓reduceIte] at hrest
  have hprod : Nat.log 2 (2 * (st'.a * st'.b)) ≤ Nat.log 2 (2 * (st.a * st.b)) :=
    Nat.log_mono_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hb))
  unfold termPot
  by_cases hab : st.a ≤ st.b
  · simp only [hab, ↓reduceIte] at hrest
    rcases hrest with ⟨hqA, hqB, hcl⟩
    rw [hqB]
    by_cases hdbl : pairDeg st.qA st.a st.b = st.qA
    · have hq' : st'.qA = 2 * st.qA := by rw [hqA]; unfold nextQuota; simp [hdbl]
      have hqk : st.qA ≤ k := by
        have h1 := pairDeg_le_div st.qA st.a st.b
        rw [hdbl] at h1
        exact h1.trans ((Nat.div_le_self _ _).trans hinv.b_le)
      have := quota_term_drop hL hinv.qA_pos hqk
      rw [hq']
      omega
    · have hdeq : pairDeg st.qA st.a st.b = st.b / st.a := by
        unfold pairDeg at hdbl ⊢
        rcases min_cases st.qA (st.b / st.a) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hdbl
        · exact h
      have hq' : st'.qA = st.qA := by rw [hqA]; unfold nextQuota; simp [hdbl]
      rw [hdeq] at hcl
      have hhalf := nonDoubling_halves ha1 hab ha hb hcl
      have := log_prod_drop (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
        hhalf
      rw [hq']
      omega
  · simp only [hab, ↓reduceIte] at hrest
    rcases hrest with ⟨hqA, hqB, hcl⟩
    rw [hqA]
    have hba : st.b ≤ st.a := by omega
    by_cases hdbl : pairDeg st.qB st.b st.a = st.qB
    · have hq' : st'.qB = 2 * st.qB := by rw [hqB]; unfold nextQuota; simp [hdbl]
      have hqk : st.qB ≤ k := by
        have h1 := pairDeg_le_div st.qB st.b st.a
        rw [hdbl] at h1
        exact h1.trans ((Nat.div_le_self _ _).trans hinv.a_le)
      have := quota_term_drop hL hinv.qB_pos hqk
      rw [hq']
      omega
    · have hdeq : pairDeg st.qB st.b st.a = st.a / st.b := by
        unfold pairDeg at hdbl ⊢
        rcases min_cases st.qB (st.a / st.b) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hdbl
        · exact h
      have hq' : st'.qB = st.qB := by rw [hqB]; unfold nextQuota; simp [hdbl]
      rw [hdeq] at hcl
      have hhalf := nonDoubling_halves hb1 hba hb ha hcl
      have hhalf' : 2 * (st'.a * st'.b) < st.a * st.b := by
        rw [mul_comm st'.a, mul_comm st.a]; exact hhalf
      have := log_prod_drop (P := st.a * st.b) (P' := st'.a * st'.b)
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hhalf'
      rw [hq']
      omega

/-- The initial potential is at most `4L + 4`. -/
lemma termPot_init_le {k L : ℕ} (hL : L = Nat.log 2 k) {st : TitleCount} (ha : st.a ≤ k)
    (hb : st.b ≤ k) (hqA : st.qA = 1) (hqB : st.qB = 1) : termPot L st ≤ 4 * L + 4 := by
  unfold termPot
  rw [hqA, hqB, Nat.log_one_right]
  have hlog : Nat.log 2 (2 * (st.a * st.b)) ≤ 2 * L + 2 := by
    rcases Nat.eq_zero_or_pos (st.a * st.b) with h0 | hpos
    · rw [h0]; simp
    · have hk : k < 2 ^ (L + 1) := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) k
      have hab : st.a * st.b ≤ k * k := Nat.mul_le_mul ha hb
      have hlt : 2 * (st.a * st.b) < 2 ^ (2 * L + 3) := by
        have h1 : k * k < 2 ^ (L + 1) * 2 ^ (L + 1) :=
          Nat.mul_lt_mul'' hk hk
        have h2 : 2 ^ (2 * L + 3) = 2 * (2 ^ (L + 1) * 2 ^ (L + 1)) := by
          rw [← pow_add, ← pow_succ']; ring_nf
        omega
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  omega

/-- **Round bound at one title** (lines 1655–1658): a title starting with at most `k` readers on
each side and unit quotas is mixed in at most `4 ⌊log₂ k⌋ + 4` consecutive valid rounds. -/
theorem title_mixed_rounds_le {k T : ℕ} (tr : ℕ → TitleCount) (ha : (tr 0).a ≤ k)
    (hb : (tr 0).b ≤ k) (hqA : (tr 0).qA = 1) (hqB : (tr 0).qB = 1)
    (hstep : ∀ r, r < T → ValidStep (tr r) (tr (r + 1)))
    (hmixed : ∀ r, r < T → (tr r).Mixed) :
    T ≤ 4 * Nat.log 2 k + 4 := by
  set L := Nat.log 2 k with hL
  have hinv : ∀ r, r ≤ T → TitleInv k (tr r) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨ha, hb, by omega, by omega⟩
    | succ r ih => intro hr; exact (hstep r (by omega)).inv (ih (by omega))
  have hpot : ∀ r, r ≤ T → termPot L (tr r) + r ≤ termPot L (tr 0) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have h1 := (hstep r (by omega)).termPot_drop hL (hinv r (by omega)) (hmixed r (by omega))
        have h2 := ih (by omega)
        omega
  have h0 := termPot_init_le hL ha hb hqA hqB
  have := hpot T le_rfl
  omega

/-! ### Charging the triples to closures (lines 1651–1655) -/

/-- Potential `a (q_A - 1) + b (q_B - 1)`: the closures banked by the current readers in their
side's earlier doublings. -/
def chargePot (st : TitleCount) : ℕ := st.a * (st.qA - 1) + st.b * (st.qB - 1)

/-- **Per-round charging inequality**: `triples + Φ' ≤ 2 · closures + Φ`, i.e. each closure pays
for at most two triples (lines 1652–1655). -/
lemma ValidStep.charge {st st' : TitleCount} (hstep : ValidStep st st') (hqA : 1 ≤ st.qA)
    (hqB : 1 ≤ st.qB) :
    st.triples + chargePot st' ≤ 2 * ((st.a - st'.a) + (st.b - st'.b)) + chargePot st := by
  rcases hstep with ⟨ha, hb, hrest⟩
  unfold TitleCount.triples chargePot
  by_cases h0 : st.a = 0 ∨ st.b = 0
  · simp only [h0, ↓reduceIte] at hrest ⊢
    rw [hrest.1, hrest.2]
    have h1 : st'.a * (st.qA - 1) ≤ st.a * (st.qA - 1) := Nat.mul_le_mul_right _ ha
    have h2 : st'.b * (st.qB - 1) ≤ st.b * (st.qB - 1) := Nat.mul_le_mul_right _ hb
    omega
  · simp only [h0, ↓reduceIte] at hrest ⊢
    -- Work over `ℤ` throughout.
    have key : ∀ (s t s' t' qs qt qs' d : ℕ), 1 ≤ qs → 1 ≤ qt → s' ≤ s → t' ≤ t →
        d ≤ qs → (d = qs → qs' = 2 * qs) → (d ≠ qs → qs' = qs) → s' * d ≤ t - t' →
        s * d + (s' * (qs' - 1) + t' * (qt - 1)) ≤
          2 * ((s - s') + (t - t')) + (s * (qs - 1) + t * (qt - 1)) := by
      intro s t s' t' qs qt qs' d hqs hqt hs' ht' hdq hd1 hd2 hcl
      have hcl' : (s' : ℤ) * d ≤ (t : ℤ) - t' := by
        have : ((s' * d : ℕ) : ℤ) ≤ ((t - t' : ℕ) : ℤ) := by exact_mod_cast hcl
        push_cast [ht'] at this; exact this
      have htq : (t' : ℤ) * ((qt : ℤ) - 1) ≤ (t : ℤ) * ((qt : ℤ) - 1) := by
        have hqt1 : (1 : ℤ) ≤ qt := by exact_mod_cast hqt
        have : (0 : ℤ) ≤ (qt : ℤ) - 1 := by linarith
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht') this
      by_cases hd : d = qs
      · have hq := hd1 hd
        subst hd
        rw [hq]
        have h2q : 1 ≤ 2 * d := by omega
        zify [hqs, hqt, h2q, hs', ht']
        nlinarith
      · have hq := hd2 hd
        rw [hq]
        have hdq' : (d : ℤ) ≤ (qs : ℤ) - 1 := by
          have : d + 1 ≤ qs := by omega
          have : ((d + 1 : ℕ) : ℤ) ≤ (qs : ℤ) := by exact_mod_cast this
          push_cast at this; linarith
        zify [hqs, hqt, hs', ht']
        have hs'0 : (0 : ℤ) ≤ s' := by positivity
        have hd0 : (0 : ℤ) ≤ d := by positivity
        nlinarith
    by_cases hab : st.a ≤ st.b
    · simp only [hab, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hqA', hqB', hcl⟩
      rw [hqB']
      exact key st.a st.b st'.a st'.b st.qA st.qB st'.qA _ hqA hqB ha hb
        (pairDeg_le_quota _ _ _)
        (fun hd => by rw [hqA']; unfold nextQuota; simp [hd])
        (fun hd => by rw [hqA']; unfold nextQuota; simp [hd]) hcl
    · simp only [hab, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hqA', hqB', hcl⟩
      rw [hqA']
      have := key st.b st.a st'.b st'.a st.qB st.qA st'.qB _ hqB hqA hb ha
        (pairDeg_le_quota _ _ _)
        (fun hd => by rw [hqB']; unfold nextQuota; simp [hd])
        (fun hd => by rw [hqB']; unfold nextQuota; simp [hd]) hcl
      linarith

/-- **Charging along one title's history**: over any number of valid rounds starting from unit
quotas, the triples formed at the title are at most twice its closures. -/
theorem title_triples_le_two_closures (tr : ℕ → TitleCount) (T : ℕ) (hqA : (tr 0).qA = 1)
    (hqB : (tr 0).qB = 1) (hstep : ∀ r, r < T → ValidStep (tr r) (tr (r + 1))) :
    ∑ r ∈ Finset.range T, (tr r).triples ≤
      2 * (((tr 0).a - (tr T).a) + ((tr 0).b - (tr T).b)) := by
  have hinv : ∀ r, r ≤ T → TitleInv ((tr 0).a + (tr 0).b) (tr r) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨by omega, by omega, by omega, by omega⟩
    | succ r ih => intro hr; exact (hstep r (by omega)).inv (ih (by omega))
  have hmono : ∀ r, r ≤ T → (tr r).a ≤ (tr 0).a ∧ (tr r).b ≤ (tr 0).b := by
    intro r
    induction r with
    | zero => intro _; exact ⟨le_rfl, le_rfl⟩
    | succ r ih =>
        intro hr
        have := ih (by omega)
        exact ⟨((hstep r (by omega)).1).trans this.1, ((hstep r (by omega)).2.1).trans this.2⟩
  have hsum : ∀ r, r ≤ T → ∑ j ∈ Finset.range r, (tr j).triples + chargePot (tr r) ≤
      2 * (((tr 0).a - (tr r).a) + ((tr 0).b - (tr r).b)) + chargePot (tr 0) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have hi := hinv r (by omega)
        have h2 := (hstep r (by omega)).charge hi.qA_pos hi.qB_pos
        have hm := hmono (r + 1) hr
        have hm' := hmono r (by omega)
        have hs := hstep r (by omega)
        rw [Finset.sum_range_succ]
        have ha' := hs.1
        have hb' := hs.2.1
        omega
  have h0 : chargePot (tr 0) = 0 := by unfold chargePot; rw [hqA, hqB]; simp
  have := hsum T le_rfl
  omega

/-- **Global charging** (lines 1651–1655): summed over all titles, the triples of all rounds are at
most twice — hence at most three times — the number `e_cl` of closed comparisons. -/
theorem total_triples_le {Title : Type*} [Fintype Title] (tr : Title → ℕ → TitleCount) (T : ℕ)
    (hqA : ∀ l, (tr l 0).qA = 1) (hqB : ∀ l, (tr l 0).qB = 1)
    (hstep : ∀ l r, r < T → ValidStep (tr l r) (tr l (r + 1))) :
    ∑ l, ∑ r ∈ Finset.range T, (tr l r).triples ≤
      2 * ∑ l, (((tr l 0).a - (tr l T).a) + ((tr l 0).b - (tr l T).b)) ∧
    ∑ l, ∑ r ∈ Finset.range T, (tr l r).triples ≤
      3 * ∑ l, (((tr l 0).a - (tr l T).a) + ((tr l 0).b - (tr l T).b)) := by
  have h2 : ∑ l, ∑ r ∈ Finset.range T, (tr l r).triples ≤
      2 * ∑ l, (((tr l 0).a - (tr l T).a) + ((tr l 0).b - (tr l T).b)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _ =>
      title_triples_le_two_closures (tr l) T (hqA l) (hqB l) (fun r hr => hstep l r hr))
  refine ⟨h2, h2.trans ?_⟩
  exact Nat.mul_le_mul_right _ (by norm_num)

/-- **`M ≤ k^2` triples per round** (line 1622): with at most `k` titles and at most `k` readers at
each title, one round forms at most `k^2` triples. -/
theorem round_triples_le_sq {Title : Type*} [Fintype Title] {k : ℕ}
    (hcard : Fintype.card Title ≤ k) (st : Title → TitleCount) (hread : ∀ l, (st l).a + (st l).b ≤ k) :
    ∑ l, (st l).triples ≤ k ^ 2 := by
  calc ∑ l, (st l).triples ≤ ∑ _l : Title, k :=
        Finset.sum_le_sum (fun l _ => (st l).triples_le_add.trans (hread l))
    _ = Fintype.card Title * k := by simp
    _ ≤ k * k := Nat.mul_le_mul_right k hcard
    _ = k ^ 2 := by ring

/-- **The titles proceed together** (line 1658): if each title's mixed status can only switch off,
and every title starts with at most `k` readers per side and unit quotas, then every round in
which some title is mixed has index at most `4 ⌊log₂ k⌋ + 4`. Hence the whole procedure, including
the first allocation with possibly empty offers, runs `t0 = O(log(2k))` rounds. -/
theorem rounds_with_mixed_le {Title : Type*} {k : ℕ} (tr : Title → ℕ → TitleCount)
    (ha : ∀ l, (tr l 0).a ≤ k) (hb : ∀ l, (tr l 0).b ≤ k)
    (hqA : ∀ l, (tr l 0).qA = 1) (hqB : ∀ l, (tr l 0).qB = 1)
    (hstep : ∀ l r, ValidStep (tr l r) (tr l (r + 1)))
    (hmono : ∀ l r, (tr l (r + 1)).Mixed → (tr l r).Mixed)
    {r : ℕ} (hr : ∃ l, (tr l r).Mixed) : r + 1 ≤ 4 * Nat.log 2 k + 4 + 1 := by
  obtain ⟨l, hl⟩ := hr
  have hall : ∀ j, j ≤ r → (tr l j).Mixed := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hl
    | of_succ j _ ih => exact hmono l j ih
  have := title_mixed_rounds_le (T := r + 1) (tr l) (ha l) (hb l) (hqA l) (hqB l)
    (fun j _ => hstep l j) (fun j hj => hall j (by omega))
  omega

/-! ## Section 8: Allocating the unchosen arms `Z` and the final margins (lines 1661–1673) -/

/-- **Final reserve lower bound** (line 1663): if `s 1 = λ v(U)`, each later unit is the value of the
previous `R`, and each `R_t` keeps at least `(ρ - e) s t ≥ (ρ/2) s t`, then
`v(R_t) ≥ λ (ρ/2)^t v(U)` for `t ≥ 1`. In particular `v_i(S) ≥ λ (ρ/2)^{t0} v_i(U)`. -/
theorem reserve_lower_bound {lam vU ρ e : ℝ} (hlam : 0 ≤ lam) (hvU : 0 ≤ vU) (he : e ≤ ρ / 2)
    (hρ : 0 ≤ ρ) {s vR : ℕ → ℝ} (hs1 : s 1 = lam * vU) (hnext : ∀ t, 1 ≤ t → s (t + 1) = vR t)
    (hR : ∀ t, 1 ≤ t → (ρ - e) * s t ≤ vR t) :
    ∀ t, 1 ≤ t → lam * (ρ / 2) ^ t * vU ≤ vR t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
      have h1 := hR 1 le_rfl
      rw [hs1] at h1
      have : (ρ / 2) * (lam * vU) ≤ (ρ - e) * (lam * vU) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlam hvU)
      calc lam * (ρ / 2) ^ 1 * vU = (ρ / 2) * (lam * vU) := by ring
        _ ≤ vR 1 := this.trans h1
  | succ t ht ih =>
      have h1 := hR (t + 1) (by omega)
      rw [hnext t ht] at h1
      have hpos : 0 ≤ lam * (ρ / 2) ^ t * vU := by positivity
      have : (ρ / 2) * (lam * (ρ / 2) ^ t * vU) ≤ (ρ - e) * vR t := by
        apply mul_le_mul (by linarith) ih hpos (by linarith)
      calc lam * (ρ / 2) ^ (t + 1) * vU = (ρ / 2) * (lam * (ρ / 2) ^ t * vU) := by ring
        _ ≤ vR (t + 1) := this.trans h1

/-- **Choice of `b` for the allocation of `Z`** (lines 1663–1664): if `k^{-b} ≤ e λ (ρ/2)^{t0}`,
`v_i(Z) ≤ v_i(U)` and `v_i(S) ≥ λ (ρ/2)^{t0} v_i(U)`, then `k^{-b} v_i(Z) ≤ e v_i(S)`. -/
theorem Z_accuracy {kb e lam ρ vU vZ vS : ℝ} {t0 : ℕ} (hkb0 : 0 ≤ kb) (he : 0 ≤ e)
    (hkb : kb ≤ e * (lam * (ρ / 2) ^ t0)) (hZ : vZ ≤ vU) (hZ0 : 0 ≤ vZ)
    (hS : lam * (ρ / 2) ^ t0 * vU ≤ vS) : kb * vZ ≤ e * vS := by
  calc kb * vZ ≤ e * (lam * (ρ / 2) ^ t0) * vZ := by gcongr
    _ ≤ e * (lam * (ρ / 2) ^ t0) * vU := by
        have : 0 ≤ e * (lam * (ρ / 2) ^ t0) := le_trans hkb0 hkb
        gcongr
    _ = e * (lam * (ρ / 2) ^ t0 * vU) := by ring
    _ ≤ e * vS := by gcongr

/-- **A maximum among the initially open titles remains open** (lines 1668–1670): if each closed
title `l ∈ O` has a witness `w l ∈ O` with a strictly larger score, then every maximizer of the
score over `O` is still open. -/
theorem max_open_remains_open {Title : Type*} (O Cl : Finset Title) (F : Title → ℝ)
    (w : Title → Title) (hw : ∀ l ∈ Cl, w l ∈ O ∧ F l < F (w l)) (hO : O.Nonempty) :
    ∃ lstar ∈ O, lstar ∉ Cl ∧ ∀ l ∈ O, F l ≤ F lstar := by
  obtain ⟨lstar, hmem, hmax⟩ := O.exists_max_image F hO
  refine ⟨lstar, hmem, fun hcl => ?_, hmax⟩
  obtain ⟨hwO, hlt⟩ := hw lstar hcl
  exact absurd (hmax _ hwO) (not_le.mpr hlt)

/-- **A closed rival keeps trailing its witness** (lines 1668–1669): a rival that trailed its witness
by `(h - e) s_t` at closure, and later gains at most `v_i(R_t) ≤ (ρ + e) s_t` while the witness
gains nothing negative, trails it by at least `(h - ρ - 2e) s_t` before attachment. -/
theorem closed_rival_trails {Fl Fw Fl' Fw' gain h e ρ s : ℝ} (hclose : Fl ≤ Fw - (h - e) * s)
    (hl : Fl' ≤ Fl + gain) (hgain : gain ≤ (ρ + e) * s) (hw : Fw ≤ Fw') :
    Fl' ≤ Fw' - (h - ρ - 2 * e) * s := by
  nlinarith

/-- **Later losses against the previous matched title** (line 1650): if the matched score drops by
at most `e s_{t+1}` per later round and the units at least halve, the total loss is at most
`e s_1 < 2 e s_1`. -/
theorem later_losses {t0 : ℕ} {e : ℝ} (he : 0 ≤ e) {x s : ℕ → ℝ}
    (hs : ∀ t, 1 ≤ t → 0 ≤ s t) (hhalf : ∀ t, 1 ≤ t → 2 * s (t + 1) ≤ s t)
    (hx : ∀ t, 1 ≤ t → t < t0 → x t - e * s (t + 1) ≤ x (t + 1)) :
    ∀ t, 1 ≤ t → t ≤ t0 → x 1 - e * s 1 ≤ x t - e * s t := by
  intro t ht1
  induction t, ht1 using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ t ht ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := hx t ht (by omega)
      have h3 := hhalf t ht
      have h4 := hs (t + 1) (by omega)
      have : e * (2 * s (t + 1)) ≤ e * s t := mul_le_mul_of_nonneg_left h3 he
      nlinarith

/-- The parameter inequality behind the final margins (lines 1668–1672):
`h - ρ - 2e > (1 + e/(ρ - e) + e)(ρ + e)` when `e < ρ/2` and `ρ ≤ h / 1000`, `e ≤ 1`. -/
lemma final_margin_param {h ρ e : ℝ} (hρ : 0 < ρ) (he : 0 ≤ e) (heρ : e < ρ / 2)
    (hρh : ρ ≤ h / 1000) (he1 : e ≤ 1) :
    (1 + e / (ρ - e) + e) * (ρ + e) < h - ρ - 2 * e := by
  have hρe : 0 < ρ - e := by linarith
  have hq : e / (ρ - e) ≤ 1 := by rw [div_le_one hρe]; linarith
  have h1 : (1 + e / (ρ - e) + e) * (ρ + e) ≤ 3 * (ρ + e) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- **Final margins after attaching `Z`** (lines 1669–1672). In row `i`, let `lstar` be an open
maximizer of the pre-attachment scores `F` over the initially open titles, `M` the final matched
title with regret `F lstar ≤ F M + e v(S)/(ρ - e)`, and `z` the attached grants from `Z` with
`z M ≥ z l - e v(S)`. A rival `l` closed in round `t` trails its witness by `(h - ρ - 2e) s_t`, and
`v(S) ≤ (ρ + e) s_t`. Then the final matched title beats `l` by more than `v(S)`. -/
theorem beats_closed_rival {Fl Fw Fstar FM zl zM vS h ρ e st : ℝ} (hρ : 0 < ρ) (he : 0 ≤ e)
    (heρ : e < ρ / 2) (hρh : ρ ≤ h / 1000) (he1 : e ≤ 1) (hst : 0 < st)
    (hvS : vS ≤ (ρ + e) * st)
    (hl : Fl ≤ Fw - (h - ρ - 2 * e) * st) (hw : Fw ≤ Fstar)
    (hstar : Fstar ≤ FM + e / (ρ - e) * vS) (hz : zl - e * vS ≤ zM) :
    Fl + zl + vS < FM + zM := by
  have hparam := final_margin_param hρ he heρ hρh he1
  have hq0 : 0 ≤ e / (ρ - e) := div_nonneg he (by linarith)
  have h1 : (1 + e / (ρ - e) + e) * vS ≤ (1 + e / (ρ - e) + e) * ((ρ + e) * st) :=
    mul_le_mul_of_nonneg_left hvS (by linarith)
  have h2 : (1 + e / (ρ - e) + e) * ((ρ + e) * st) < (h - ρ - 2 * e) * st := by
    have := mul_lt_mul_of_pos_right hparam hst
    linarith
  nlinarith

/-- **Final margin over frozen titles** (lines 1648–1650, 1671–1672): after round 1 the holder beats
each frozen title by more than `N^{-9} s_1`; later losses total at most `e s_1`; the frozen titles
receive nothing further and the attached grant is nonnegative; and `v(S) ≤ (ρ + e) s_1`. Then the
final matched title beats every frozen title by more than `v(S)`. -/
theorem beats_frozen {k : ℕ} (hk : 1 ≤ k) {Γ e : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ ≤ 1) (he : 0 ≤ e)
    (heρ : e < rhoR k Γ / 2) {frozen x1 FM zM s1 vS : ℝ} (hs1 : 0 < s1)
    (hround1 : frozen + ((bigN k : ℝ) ^ 9)⁻¹ * s1 < x1) (hlater : x1 - e * s1 ≤ FM)
    (hz : 0 ≤ zM) (hvS : vS ≤ (rhoR k Γ + e) * s1) :
    frozen + vS < FM + zM := by
  have hρ40 := rhoR_le_inv_pow hk hΓ0 hΓ1
  have h409 : ((bigN k : ℝ) ^ 40)⁻¹ ≤ ((bigN k : ℝ) ^ 10)⁻¹ := inv_pow_bigN_anti hk (by norm_num)
  have h109 : ((bigN k : ℝ) ^ 10)⁻¹ ≤ ((bigN k : ℝ) ^ 9)⁻¹ / 1000 := inv_pow_bigN_succ_le hk 9
  have hN9 := inv_pow_bigN_pos hk 9
  have hρ := rhoR_pos hk hΓ0
  have hsmall : rhoR k Γ + 2 * e ≤ ((bigN k : ℝ) ^ 9)⁻¹ := by linarith
  have : (rhoR k Γ + 2 * e) * s1 ≤ ((bigN k : ℝ) ^ 9)⁻¹ * s1 :=
    mul_le_mul_of_nonneg_right hsmall hs1.le
  nlinarith

/-- **Old guards survive** (line 1672): a guard `A w - A l > v_i(U)` recorded before the division
remains a guard against all of `S` after it, since only cake from `U \ S` reached `l`. -/
theorem old_guard_survives {Aw Al Fw Fl vU vS gain : ℝ} (hguard : Al + vU < Aw)
    (hw : Aw ≤ Fw) (hl : Fl ≤ Al + gain) (hgain : gain ≤ vU - vS) : Fl + vS < Fw := by
  linarith

/-! ## Section 9: Charts and the proportional `1/j`-mark division (lines 1673–1677) -/

/-- A chart segment: `[a, b]` when `rc = true` and `[a, b)` when `rc = false`. -/
structure Seg where
  a : ℝ
  b : ℝ
  rc : Bool

namespace Seg

/-- The set of a segment. -/
def toSet (s : Seg) : Set ℝ := if s.rc then Icc s.a s.b else Ico s.a s.b

/-- `0 ≤ a ≤ b ≤ 1`. -/
def Valid (s : Seg) : Prop := 0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 1

lemma toSet_subset_Icc (s : Seg) : s.toSet ⊆ Icc s.a s.b := by
  unfold toSet; split_ifs
  · exact subset_rfl
  · exact Ico_subset_Icc_self

lemma Ico_subset_toSet (s : Seg) : Ico s.a s.b ⊆ s.toSet := by
  unfold toSet; split_ifs
  · exact Ico_subset_Icc_self
  · exact subset_rfl

lemma measurableSet_toSet (s : Seg) : MeasurableSet s.toSet := by
  unfold toSet; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

lemma Valid.subset_cake {s : Seg} (hs : s.Valid) : s.toSet ⊆ Cake := fun _ hx =>
  ⟨hs.1.trans (s.toSet_subset_Icc hx).1, (s.toSet_subset_Icc hx).2.trans hs.2.2⟩

lemma Valid.isCakeInterval {s : Seg} (hs : s.Valid) : IsCakeInterval s.toSet := by
  refine ⟨hs.subset_cake, s.a, s.b, ?_⟩
  unfold toSet; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

lemma val_Ico (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Ico a b) = v.val (Icc a b) := by
  rw [← Ico_union_right hab, v.val_union_disjoint (by simp) (measurableSet_singleton b),
    v.val_singleton, add_zero]

lemma val_toSet (v : CakeValuation) (s : Seg) (hab : s.a ≤ s.b) :
    v.val s.toSet = v.val (Icc s.a s.b) := by
  unfold toSet; split_ifs
  · rfl
  · exact val_Ico v hab

/-- The left part `[a, y)` of a segment. -/
def leftOf (s : Seg) (y : ℝ) : Seg := ⟨s.a, y, false⟩

/-- The right part `[y, b]` (or `[y, b)`) of a segment. -/
def rightOf (s : Seg) (y : ℝ) : Seg := ⟨y, s.b, s.rc⟩

lemma leftOf_toSet (s : Seg) (y : ℝ) : (s.leftOf y).toSet = Ico s.a y := by
  simp [leftOf, toSet]

lemma leftOf_subset (s : Seg) {y : ℝ} (hy : y ≤ s.b) : (s.leftOf y).toSet ⊆ s.toSet := by
  rw [leftOf_toSet]
  exact (Ico_subset_Ico_right hy).trans s.Ico_subset_toSet

lemma rightOf_subset (s : Seg) {y : ℝ} (hy : s.a ≤ y) : (s.rightOf y).toSet ⊆ s.toSet := by
  unfold rightOf toSet
  cases s.rc
  · exact Ico_subset_Ico_left hy
  · exact Icc_subset_Icc_left hy

lemma left_union_right (s : Seg) {y : ℝ} (hay : s.a ≤ y) (hyb : y ≤ s.b) :
    (s.leftOf y).toSet ∪ (s.rightOf y).toSet = s.toSet := by
  rw [leftOf_toSet]
  unfold rightOf toSet
  cases s.rc
  · simp [Ico_union_Ico_eq_Ico hay hyb]
  · simp [Ico_union_Icc_eq_Icc hay hyb]

lemma left_disjoint_right (s : Seg) (y : ℝ) :
    Disjoint (s.leftOf y).toSet (s.rightOf y).toSet := by
  rw [leftOf_toSet, Set.disjoint_left]
  intro x hx hx'
  have h1 := ((s.rightOf y).toSet_subset_Icc hx').1
  simp only [rightOf] at h1
  exact absurd hx.2 (not_lt.mpr h1)

lemma leftOf_valid {s : Seg} (hs : s.Valid) {y : ℝ} (hay : s.a ≤ y) (hyb : y ≤ s.b) :
    (s.leftOf y).Valid := ⟨hs.1, hay, hyb.trans hs.2.2⟩

lemma rightOf_valid {s : Seg} (hs : s.Valid) {y : ℝ} (hay : s.a ≤ y) (hyb : y ≤ s.b) :
    (s.rightOf y).Valid := ⟨hs.1.trans hay, hyb, hs.2.2⟩

end Seg

/-- A recorded chart: a list of segments (pairwise disjoint when valid, in any order). -/
abbrev Chart := List Seg

/-- The set covered by a chart. -/
def chartSet (C : Chart) : Set ℝ := ⋃ s ∈ C, s.toSet

@[simp] lemma chartSet_nil : chartSet [] = ∅ := by simp [chartSet]

@[simp] lemma chartSet_cons (s : Seg) (C : Chart) :
    chartSet (s :: C) = s.toSet ∪ chartSet C := by simp [chartSet]

lemma chartSet_append (C₁ C₂ : Chart) : chartSet (C₁ ++ C₂) = chartSet C₁ ∪ chartSet C₂ := by
  ext x; simp [chartSet, or_and_right, exists_or]

lemma measurableSet_chartSet : ∀ C : Chart, MeasurableSet (chartSet C)
  | [] => by simp
  | s :: C => by rw [chartSet_cons]; exact s.measurableSet_toSet.union (measurableSet_chartSet C)

lemma subset_chartSet_of_mem {s : Seg} {C : Chart} (hs : s ∈ C) : s.toSet ⊆ chartSet C := by
  intro x hx
  unfold chartSet
  exact Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩

/-- A chart is valid if its segments are valid and pairwise disjoint. -/
def ChartValid (C : Chart) : Prop :=
  (∀ s ∈ C, s.Valid) ∧ C.Pairwise (fun s t => Disjoint s.toSet t.toSet)

lemma chartValid_nil : ChartValid [] := ⟨by simp, List.Pairwise.nil⟩

lemma chartValid_cons_iff {s : Seg} {C : Chart} :
    ChartValid (s :: C) ↔ s.Valid ∧ Disjoint s.toSet (chartSet C) ∧ ChartValid C := by
  unfold ChartValid
  rw [List.pairwise_cons, chartSet, Set.disjoint_iUnion₂_right]
  constructor
  · rintro ⟨hv, hd, hp⟩
    exact ⟨hv s List.mem_cons_self, hd, fun t ht => hv t (List.mem_cons_of_mem s ht), hp⟩
  · rintro ⟨hs, hd, hv, hp⟩
    refine ⟨fun t ht => ?_, hd, hp⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hs
    · exact hv t ht

lemma ChartValid.isCakeBundle {C : Chart} (hC : ChartValid C) : IsCakeBundle (chartSet C) := by
  refine ⟨C.map Seg.toSet, ?_, ?_⟩
  · intro I hI
    rcases List.mem_map.mp hI with ⟨s, hs, rfl⟩
    exact (hC.1 s hs).isCakeInterval
  · ext x; simp [chartSet]

lemma ChartValid.subset_cake {C : Chart} (hC : ChartValid C) : chartSet C ⊆ Cake :=
  hC.isCakeBundle.subset_cake

/-- The recorded values `v([a, b])` of the segments of a chart. -/
noncomputable def segVals (v : CakeValuation) (C : Chart) : List ℝ :=
  C.map (fun s => v.val (Icc s.a s.b))

lemma segVals_nonneg (v : CakeValuation) (C : Chart) : ∀ x ∈ segVals v C, 0 ≤ x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  exact v.val_nonneg _

lemma ChartValid.val_eq (v : CakeValuation) : ∀ {C : Chart}, ChartValid C →
    v.val (chartSet C) = (segVals v C).sum
  | [], _ => by simp [segVals]
  | s :: C, hC => by
      rw [chartValid_cons_iff] at hC
      rw [chartSet_cons, v.val_union_disjoint hC.2.1 (measurableSet_chartSet C),
        ChartValid.val_eq v hC.2.2, s.val_toSet v hC.1.2.1]
      simp [segVals]

/-! ### Cutting a chart at a position -/

/-- The `r`-th segment (with a dummy default). -/
def segAt : Chart → ℕ → Seg
  | [], _ => ⟨0, 0, false⟩
  | s :: _, 0 => s
  | _ :: C, r + 1 => segAt C r

/-- The prefix of a chart up to position `(r, y)` (`y` inside segment `r`). -/
def cutPre : Chart → ℕ → ℝ → Chart
  | [], _, _ => []
  | s :: _, 0, y => [s.leftOf y]
  | s :: C, r + 1, y => s :: cutPre C r y

/-- The suffix of a chart from position `(r, y)`. -/
def cutSuf : Chart → ℕ → ℝ → Chart
  | [], _, _ => []
  | s :: C, 0, y => s.rightOf y :: C
  | _ :: C, r + 1, y => cutSuf C r y

/-- A legal chart position. -/
def PosOK (C : Chart) (r : ℕ) (y : ℝ) : Prop :=
  r < C.length ∧ (segAt C r).a ≤ y ∧ y ≤ (segAt C r).b

lemma posOK_succ {s : Seg} {C : Chart} {r : ℕ} {y : ℝ} :
    PosOK (s :: C) (r + 1) y ↔ PosOK C r y := by
  simp [PosOK, segAt]

lemma segAt_mem : ∀ {C : Chart} {r : ℕ}, r < C.length → segAt C r ∈ C
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => List.mem_cons_self
  | s :: C, r + 1, h => List.mem_cons_of_mem s (segAt_mem (by simpa using h))

lemma cut_union : ∀ {C : Chart} {r : ℕ} {y : ℝ}, PosOK C r y →
    chartSet (cutPre C r y) ∪ chartSet (cutSuf C r y) = chartSet C
  | [], _, _, h => absurd h.1 (by simp)
  | s :: C, 0, y, h => by
      simp only [cutPre, cutSuf, chartSet_cons, chartSet_nil, union_empty]
      rw [← union_assoc, s.left_union_right h.2.1 h.2.2]
  | s :: C, r + 1, y, h => by
      simp only [cutPre, cutSuf, chartSet_cons]
      rw [union_assoc, cut_union (posOK_succ.mp h)]

lemma cutPre_subset : ∀ {C : Chart} {r : ℕ} {y : ℝ}, PosOK C r y →
    chartSet (cutPre C r y) ⊆ chartSet C
  | C, r, y, h => by rw [← cut_union h]; exact subset_union_left

lemma cutSuf_subset : ∀ {C : Chart} {r : ℕ} {y : ℝ}, PosOK C r y →
    chartSet (cutSuf C r y) ⊆ chartSet C
  | C, r, y, h => by rw [← cut_union h]; exact subset_union_right

lemma cut_disjoint : ∀ {C : Chart} {r : ℕ} {y : ℝ}, ChartValid C → PosOK C r y →
    Disjoint (chartSet (cutPre C r y)) (chartSet (cutSuf C r y))
  | [], _, _, _, h => absurd h.1 (by simp)
  | s :: C, 0, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      simp only [cutPre, cutSuf, chartSet_cons, chartSet_nil, union_empty]
      refine Set.disjoint_union_right.mpr ⟨s.left_disjoint_right y, ?_⟩
      exact hC.2.1.mono_left (s.leftOf_subset h.2.2)
  | s :: C, r + 1, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      have h' := posOK_succ.mp h
      simp only [cutPre, cutSuf, chartSet_cons]
      refine Set.disjoint_union_left.mpr ⟨?_, cut_disjoint hC.2.2 h'⟩
      exact hC.2.1.mono_right (cutSuf_subset h')

lemma cutPre_valid : ∀ {C : Chart} {r : ℕ} {y : ℝ}, ChartValid C → PosOK C r y →
    ChartValid (cutPre C r y)
  | [], _, _, _, h => absurd h.1 (by simp)
  | s :: C, 0, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      simp only [cutPre]
      rw [chartValid_cons_iff]
      exact ⟨Seg.leftOf_valid hC.1 h.2.1 h.2.2, by simp, chartValid_nil⟩
  | s :: C, r + 1, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      have h' := posOK_succ.mp h
      simp only [cutPre]
      rw [chartValid_cons_iff]
      exact ⟨hC.1, hC.2.1.mono_right (cutPre_subset h'), cutPre_valid hC.2.2 h'⟩

lemma cutSuf_valid : ∀ {C : Chart} {r : ℕ} {y : ℝ}, ChartValid C → PosOK C r y →
    ChartValid (cutSuf C r y)
  | [], _, _, _, h => absurd h.1 (by simp)
  | s :: C, 0, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      simp only [cutSuf]
      rw [chartValid_cons_iff]
      exact ⟨Seg.rightOf_valid hC.1 h.2.1 h.2.2, hC.2.1.mono_left (s.rightOf_subset h.2.1),
        hC.2.2⟩
  | s :: C, r + 1, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      simp only [cutSuf]
      exact cutSuf_valid hC.2.2 (posOK_succ.mp h)

lemma val_cutPre (v : CakeValuation) : ∀ {C : Chart} {r : ℕ} {y : ℝ}, ChartValid C →
    PosOK C r y →
    v.val (chartSet (cutPre C r y)) =
      ((segVals v C).take r).sum + v.val (Icc (segAt C r).a y)
  | [], _, _, _, h => absurd h.1 (by simp)
  | s :: C, 0, y, _, h => by
      simp only [cutPre, chartSet_cons, chartSet_nil, union_empty, segAt, List.take_zero,
        List.sum_nil, zero_add]
      rw [Seg.leftOf_toSet]
      exact Seg.val_Ico v h.2.1
  | s :: C, r + 1, y, hC, h => by
      rw [chartValid_cons_iff] at hC
      have h' := posOK_succ.mp h
      simp only [cutPre, chartSet_cons, segAt]
      rw [v.val_union_disjoint (hC.2.1.mono_right (cutPre_subset h'))
        (measurableSet_chartSet _), val_cutPre v hC.2.2 h', s.val_toSet v hC.1.2.1]
      simp [segVals, List.take_succ_cons]
      ring

lemma segVals_cutSuf (v : CakeValuation) : ∀ {C : Chart} {r : ℕ} {y : ℝ}, PosOK C r y →
    segVals v (cutSuf C r y) = v.val (Icc y (segAt C r).b) :: (segVals v C).drop (r + 1)
  | [], _, _, h => absurd h.1 (by simp)
  | s :: C, 0, y, _ => by simp [cutSuf, segVals, segAt, Seg.rightOf]
  | s :: C, r + 1, y, h => by
      simp only [cutSuf, segAt]
      rw [segVals_cutSuf v (posOK_succ.mp h)]
      simp [segVals]

lemma length_segVals (v : CakeValuation) (C : Chart) : (segVals v C).length = C.length := by
  simp [segVals]

lemma segVals_getD (v : CakeValuation) : ∀ {C : Chart} {r : ℕ}, r < C.length →
    (segVals v C).getD r 0 = v.val (Icc (segAt C r).a (segAt C r).b)
  | [], _, h => absurd h (by simp)
  | s :: C, 0, _ => by simp [segVals, segAt]
  | s :: C, r + 1, h => by
      have := segVals_getD v (C := C) (r := r) (by simpa using h)
      simpa [segVals, segAt] using this

/-- Lexicographic order on chart positions. -/
def lexLE (p q : ℕ × ℝ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

noncomputable instance (p q : ℕ × ℝ) : Decidable (lexLE p q) := Classical.dec _

lemma lexLE_refl (p : ℕ × ℝ) : lexLE p p := Or.inr ⟨rfl, le_rfl⟩

lemma lexLE_trans {p q r : ℕ × ℝ} (h1 : lexLE p q) (h2 : lexLE q r) : lexLE p r := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

lemma lexLE_total (p q : ℕ × ℝ) : lexLE p q ∨ lexLE q p := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- **Prefixes are monotone in the position** — the earliest mark gives the smallest prefix. -/
lemma cutPre_mono : ∀ {C : Chart} {r₁ r₂ : ℕ} {y₁ y₂ : ℝ}, PosOK C r₁ y₁ → PosOK C r₂ y₂ →
    lexLE (r₁, y₁) (r₂, y₂) → chartSet (cutPre C r₁ y₁) ⊆ chartSet (cutPre C r₂ y₂)
  | [], _, _, _, _, h, _, _ => absurd h.1 (by simp)
  | s :: C, 0, 0, y₁, y₂, h₁, _, hle => by
      simp only [cutPre, chartSet_cons, chartSet_nil, union_empty, Seg.leftOf_toSet]
      rcases hle with hlt | ⟨_, hy⟩
      · exact absurd hlt (lt_irrefl 0)
      · exact Ico_subset_Ico_right hy
  | s :: C, 0, r₂ + 1, y₁, y₂, h₁, _, _ => by
      simp only [cutPre, chartSet_cons, chartSet_nil, union_empty]
      exact (s.leftOf_subset h₁.2.2).trans subset_union_left
  | s :: C, r₁ + 1, 0, y₁, y₂, _, _, hle => by
      rcases hle with hlt | ⟨heq, _⟩
      · exact absurd hlt (Nat.not_lt_zero _)
      · exact absurd heq (Nat.succ_ne_zero _)
  | s :: C, r₁ + 1, r₂ + 1, y₁, y₂, h₁, h₂, hle => by
      simp only [cutPre, chartSet_cons]
      refine union_subset_union_right _ (cutPre_mono (posOK_succ.mp h₁) (posOK_succ.mp h₂) ?_)
      rcases hle with hlt | ⟨heq, hy⟩
      · exact Or.inl (by simpa using hlt)
      · exact Or.inr ⟨by simpa using heq, hy⟩

/-! ### Locating a target value along the recorded segment values -/

/-- The index of the segment where the cumulative value reaches `t`, with the residual target. -/
noncomputable def locate : List ℝ → ℝ → ℕ × ℝ
  | [], t => (0, t)
  | [_], t => (0, t)
  | x :: y :: xs, t =>
      if t ≤ x then (0, t) else ((locate (y :: xs) (t - x)).1 + 1, (locate (y :: xs) (t - x)).2)

theorem locate_spec : ∀ (vals : List ℝ) (t : ℝ), vals ≠ [] → (∀ x ∈ vals, 0 ≤ x) → 0 ≤ t →
    t ≤ vals.sum →
    (locate vals t).1 < vals.length ∧ 0 ≤ (locate vals t).2 ∧
      (locate vals t).2 ≤ vals.getD (locate vals t).1 0 ∧
      t = (vals.take (locate vals t).1).sum + (locate vals t).2
  | [], _, h, _, _, _ => absurd rfl h
  | [x], t, _, _, ht0, ht1 => by
      simp only [List.sum_cons, List.sum_nil, add_zero] at ht1
      simp [locate, ht0, ht1]
  | x :: y :: xs, t, _, hnn, ht0, ht1 => by
      by_cases htx : t ≤ x
      · simp [locate, htx, ht0]
      · have hx0 := hnn x List.mem_cons_self
        have ih := locate_spec (y :: xs) (t - x) (by simp)
          (fun z hz => hnn z (List.mem_cons_of_mem x hz)) (by linarith)
          (by simp only [List.sum_cons] at ht1 ⊢; linarith)
        simp only [locate, htx, ↓reduceIte]
        refine ⟨by simpa using ih.1, ih.2.1, by simpa using ih.2.2.1, ?_⟩
        rw [List.take_succ_cons, List.sum_cons]
        linarith [ih.2.2.2]

/-! ### The `RWTree` implementation of the proportional division -/

section PropDivision

variable {n : ℕ}

lemma spec_bind_pure {V : Fin n → CakeValuation} {α β : Type} {post : α → Prop}
    {post' : β → Prop} {q : ℕ} {t : RWTree n α} {f : α → β}
    (ht : RWTree.Spec V post q t) (hf : ∀ x, post x → post' (f x)) :
    RWTree.Spec V post' q (t.bind (fun x => .pure (f x))) := by
  have h := RWTree.Spec.bind (q₂ := 0) ht (fun x hx => RWTree.Spec.pure (hf x hx))
  rwa [Nat.add_zero] at h

/-- Read the values of all segments of `C` for buyer `i`: one evaluation query per segment. -/
def readSegs (i : Fin n) : Chart → RWTree n (List ℝ)
  | [] => .pure []
  | s :: C => .eval i s.a s.b (fun x => (readSegs i C).bind (fun xs => .pure (x :: xs)))

lemma readSegs_spec (V : Fin n → CakeValuation) (i : Fin n) :
    ∀ C : Chart, (∀ s ∈ C, s.Valid) →
      RWTree.Spec V (fun xs => xs = segVals (V i) C) C.length (readSegs i C)
  | [], _ => RWTree.Spec.pure rfl
  | s :: C, hv => by
      have hs := hv s List.mem_cons_self
      have ih := readSegs_spec V i C (fun t ht => hv t (List.mem_cons_of_mem s ht))
      exact RWTree.Spec.eval hs.1 hs.2.1 hs.2.2
        (spec_bind_pure (f := fun xs => (V i).val (Icc s.a s.b) :: xs) ih
          (fun xs hxs => by simp [segVals, hxs]))

/-- Read the segment values of `C` for every buyer in `B`. -/
def readAll (C : Chart) : List (Fin n) → RWTree n (Fin n → List ℝ)
  | [] => .pure (fun _ => [])
  | i :: B => (readSegs i C).bind (fun xs =>
      (readAll C B).bind (fun f => .pure (Function.update f i xs)))

lemma readAll_spec (V : Fin n → CakeValuation) (C : Chart) (hC : ∀ s ∈ C, s.Valid) :
    ∀ B : List (Fin n), RWTree.Spec V (fun f => ∀ i ∈ B, f i = segVals (V i) C)
      (B.length * C.length) (readAll C B)
  | [] => RWTree.Spec.pure (by simp)
  | i :: B => by
      have h1 := readSegs_spec V i C hC
      have h2 := readAll_spec V C hC B
      refine (RWTree.Spec.bind h1 (fun xs hxs =>
        spec_bind_pure (f := fun f => Function.update f i xs) h2 (fun f hf j hj => ?_))).mono_budget
        (by rw [List.length_cons, Nat.succ_mul]; omega)
      by_cases hji : j = i
      · subst hji; simp [hxs]
      · rw [Function.update_of_ne hji]
        exact hf j ((List.mem_cons.mp hj).resolve_left hji)

/-- Buyer `i` marks target value `t` along the chart: locate the segment from the recorded values and
ask one cut query inside it, clamping the reply to the segment. -/
noncomputable def markOf (i : Fin n) (C : Chart) (vals : List ℝ) (t : ℝ) : RWTree n (ℕ × ℝ) :=
  .cut i (segAt C (locate vals t).1).a (locate vals t).2
    (fun y => .pure ((locate vals t).1, min y (segAt C (locate vals t).1).b))

lemma markOf_spec (V : Fin n → CakeValuation) (i : Fin n) {C : Chart} (hC : ChartValid C)
    (hne : C ≠ []) {vals : List ℝ} (hvals : vals = segVals (V i) C) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ vals.sum) :
    RWTree.Spec V (fun p => PosOK C p.1 p.2 ∧ (V i).val (chartSet (cutPre C p.1 p.2)) = t) 1
      (markOf i C vals t) := by
  unfold markOf
  have hvne : vals ≠ [] := by
    rw [hvals]; intro h; exact hne (List.map_eq_nil_iff.mp h)
  obtain ⟨hr, hres0, hres1, ht⟩ :=
    locate_spec vals t hvne (by rw [hvals]; exact segVals_nonneg _ _) ht0 ht1
  set r := (locate vals t).1 with hr_def
  set res := (locate vals t).2 with hres_def
  have hrC : r < C.length := by rw [hvals, length_segVals] at hr; exact hr
  have hsv : (segAt C r).Valid := hC.1 _ (segAt_mem hrC)
  have hgetD : vals.getD r 0 = (V i).val (Icc (segAt C r).a (segAt C r).b) := by
    rw [hvals]; exact segVals_getD _ hrC
  rw [hgetD] at hres1
  have hcutok : res ≤ (V i).val (Icc (segAt C r).a 1) :=
    hres1.trans ((V i).val_mono (Icc_subset_Icc_right hsv.2.2))
  refine RWTree.Spec.cut hsv.1 (hsv.2.1.trans hsv.2.2) hres0 hcutok
    (fun y hay _ hval => RWTree.Spec.pure ⟨⟨hrC, le_min hay hsv.2.1, min_le_right _ _⟩, ?_⟩)
  have hvy : (V i).val (Icc (segAt C r).a (min y (segAt C r).b)) = res := by
    rcases le_total y (segAt C r).b with hyb | hyb
    · rw [min_eq_left hyb, hval]
    · rw [min_eq_right hyb]
      have h1 : (V i).val (Icc (segAt C r).a (segAt C r).b) ≤ (V i).val (Icc (segAt C r).a y) :=
        (V i).val_mono (Icc_subset_Icc_right hyb)
      linarith
  rw [val_cutPre (V i) hC ⟨hrC, le_min hay hsv.2.1, min_le_right _ _⟩, hvy, ← hvals]
  exact ht.symm

/-- Every buyer of `B` marks `1/j` of her remaining value (one cut query each). -/
noncomputable def marksAll (C : Chart) (vals : Fin n → List ℝ) (j : ℕ) :
    List (Fin n) → RWTree n (List (Fin n × (ℕ × ℝ)))
  | [] => .pure []
  | i :: B => (markOf i C (vals i) ((vals i).sum / j)).bind (fun p =>
      (marksAll C vals j B).bind (fun ms => .pure ((i, p) :: ms)))

/-- Postcondition of a marking round: one mark per buyer, each a legal position whose prefix is
worth exactly `1/j` of her remaining value. -/
def MarksPost (V : Fin n → CakeValuation) (C : Chart) (vals : Fin n → List ℝ) (j : ℕ)
    (B : List (Fin n)) (ms : List (Fin n × (ℕ × ℝ))) : Prop :=
  ms.map Prod.fst = B ∧ ∀ m ∈ ms, PosOK C m.2.1 m.2.2 ∧
    (V m.1).val (chartSet (cutPre C m.2.1 m.2.2)) = (vals m.1).sum / j

lemma marksAll_spec (V : Fin n → CakeValuation) {C : Chart} (hC : ChartValid C) (hne : C ≠ [])
    (vals : Fin n → List ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∀ B : List (Fin n), (∀ i ∈ B, vals i = segVals (V i) C) →
      RWTree.Spec V (MarksPost V C vals j B) B.length (marksAll C vals j B)
  | [], _ => RWTree.Spec.pure ⟨rfl, by simp⟩
  | i :: B, hB => by
      have hvi := hB i List.mem_cons_self
      have hsum0 : 0 ≤ (vals i).sum := by rw [hvi]; exact List.sum_nonneg (segVals_nonneg _ _)
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h1 := markOf_spec V i hC hne hvi (t := (vals i).sum / j)
        (div_nonneg hsum0 (by linarith)) (div_le_self hsum0 hj1)
      have h2 := marksAll_spec V hC hne vals hj B (fun i' hi' => hB i' (List.mem_cons_of_mem i hi'))
      refine (RWTree.Spec.bind h1 (fun p hp => spec_bind_pure (f := fun ms => (i, p) :: ms) h2
        (fun ms hms => ⟨?_, ?_⟩))).mono_budget (by simp; omega)
      · simp [hms.1]
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hp
        · exact hms.2 m hm

/-- The earliest mark: the lexicographically smallest position. -/
noncomputable def earliest : List (Fin n × (ℕ × ℝ)) → Option (Fin n × (ℕ × ℝ))
  | [] => none
  | m :: ms => match earliest ms with
    | none => some m
    | some m' => if lexLE m.2 m'.2 then some m else some m'

lemma earliest_ne_none (m : Fin n × (ℕ × ℝ)) (ms : List (Fin n × (ℕ × ℝ))) :
    earliest (m :: ms) ≠ none := by
  rcases hE : earliest ms with _ | m'
  · simp [earliest, hE]
  · simp only [earliest, hE]
    split_ifs <;> simp

lemma earliest_spec : ∀ (ms : List (Fin n × (ℕ × ℝ))) (w : Fin n × (ℕ × ℝ)),
    earliest ms = some w → w ∈ ms ∧ ∀ m ∈ ms, lexLE w.2 m.2
  | [], w, h => by simp [earliest] at h
  | m :: ms, w, h => by
      rcases hE : earliest ms with _ | m'
      · simp only [earliest, hE, Option.some.injEq] at h
        subst h
        have hms : ms = [] := by
          cases ms with
          | nil => rfl
          | cons m'' ms'' => exact absurd hE (earliest_ne_none m'' ms'')
        subst hms
        exact ⟨List.mem_cons_self, fun x hx => by
          rw [List.mem_singleton.mp hx]; exact lexLE_refl _⟩
      · have ih := earliest_spec ms m' hE
        simp only [earliest, hE] at h
        split_ifs at h with hle
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_self, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact lexLE_refl _
          · exact lexLE_trans hle (ih.2 x hx)
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_of_mem _ ih.1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact (lexLE_total _ _).resolve_left hle
          · exact ih.2 x hx

/-- After the prefix up to `(r, y)` is awarded, every remaining buyer reads the new first segment
`[y, b_r]` (one evaluation query each) and keeps her other recorded values. -/
def updateVals (C : Chart) (r : ℕ) (y : ℝ) (vals : Fin n → List ℝ) :
    List (Fin n) → RWTree n (Fin n → List ℝ)
  | [] => .pure vals
  | i :: B => (RWTree.askEval i y (segAt C r).b).bind (fun x =>
      (updateVals C r y vals B).bind (fun f =>
        .pure (Function.update f i (x :: (vals i).drop (r + 1)))))

lemma updateVals_spec (V : Fin n → CakeValuation) {C : Chart} {r : ℕ} {y : ℝ}
    (hC : ChartValid C) (hpos : PosOK C r y) (vals : Fin n → List ℝ) :
    ∀ B : List (Fin n), RWTree.Spec V
      (fun f => ∀ i ∈ B, f i = (V i).val (Icc y (segAt C r).b) :: (vals i).drop (r + 1))
      B.length (updateVals C r y vals B)
  | [] => RWTree.Spec.pure (by simp)
  | i :: B => by
      have hsv : (segAt C r).Valid := hC.1 _ (segAt_mem hpos.1)
      have h1 := RWTree.Spec.askEval (V := V) i (hsv.1.trans hpos.2.1) hpos.2.2 hsv.2.2
      have h2 := updateVals_spec V hC hpos vals B
      refine (RWTree.Spec.bind h1 (fun x hx => spec_bind_pure
        (f := fun f => Function.update f i (x :: (vals i).drop (r + 1))) h2
        (fun f hf j hj => ?_))).mono_budget (by simp; omega)
      by_cases hji : j = i
      · subst hji; simp [hx]
      · rw [Function.update_of_ne hji]
        exact hf j ((List.mem_cons.mp hj).resolve_left hji)

/-- Postcondition of the proportional division of chart `C` among the buyers of `B` with value
guarantees `c`: valid pairwise-disjoint shares exactly covering `C`, empty outside `B`, and worth at
least `c i` to each buyer `i ∈ B`. -/
def PropPost (V : Fin n → CakeValuation) (B : List (Fin n)) (C : Chart) (c : Fin n → ℝ)
    (shares : Fin n → Chart) : Prop :=
  (∀ i, ChartValid (shares i)) ∧ (∀ i, i ∉ B → shares i = []) ∧
  (∀ i j, i ≠ j → Disjoint (chartSet (shares i)) (chartSet (shares j))) ∧
  (⋃ i, chartSet (shares i)) = chartSet C ∧
  (∀ i ∈ B, c i ≤ (V i).val (chartSet (shares i)))

/-- The proportional `1/j`-mark division (lines 1673–1676). With `j ≥ 2` buyers left, each marks
`1/j` of her value of the remaining chart; the earliest marker receives that prefix and the suffix
becomes the remaining chart. The last buyer receives the whole remainder. -/
noncomputable def propDivAux :
    ℕ → List (Fin n) → Chart → (Fin n → List ℝ) → RWTree n (Fin n → Chart)
  | 0, _, _, _ => .pure (fun _ => [])
  | _ + 1, [], _, _ => .pure (fun _ => [])
  | _ + 1, [i], C, _ => .pure (fun j => if j = i then C else [])
  | fuel + 1, i₁ :: i₂ :: B, C, vals =>
      match C with
      | [] => .pure (fun _ => [])
      | s :: C' =>
        (marksAll (s :: C') vals (B.length + 2) (i₁ :: i₂ :: B)).bind fun ms =>
          match earliest ms with
          | none => .pure (fun _ => [])
          | some w =>
              (updateVals (s :: C') w.2.1 w.2.2 vals ((i₁ :: i₂ :: B).erase w.1)).bind
                fun vals' =>
                  (propDivAux fuel ((i₁ :: i₂ :: B).erase w.1) (cutSuf (s :: C') w.2.1 w.2.2)
                    vals').bind fun shares =>
                      .pure (Function.update shares w.1 (cutPre (s :: C') w.2.1 w.2.2))

/-- The value bound for a buyer who did not mark earliest: she keeps at least `(j - 1)/j` of her
remaining value. -/
lemma keeps_fraction {X P c : ℝ} {j : ℝ} (hj : 1 ≤ j) (hX : j * c ≤ X) (hP : P ≤ X / j) :
    (j - 1) * c ≤ X - P := by
  have hjpos : 0 < j := by linarith
  have h1 : X - X / j - (j - 1) * c = (j - 1) / j * (X - j * c) := by field_simp
  have h2 : 0 ≤ (j - 1) / j * (X - j * c) :=
    mul_nonneg (div_nonneg (by linarith) hjpos.le) (by linarith)
  linarith

theorem propDivAux_spec (V : Fin n → CakeValuation) :
    ∀ (fuel : ℕ) (B : List (Fin n)) (C : Chart) (vals : Fin n → List ℝ) (c : Fin n → ℝ),
      B.length ≤ fuel → B.Nodup → B ≠ [] → ChartValid C →
      (∀ i ∈ B, vals i = segVals (V i) C) →
      (∀ i ∈ B, (B.length : ℝ) * c i ≤ (V i).val (chartSet C)) →
      RWTree.Spec V (PropPost V B C c) (B.length * B.length) (propDivAux fuel B C vals)
  | 0, B, _, _, _, hlen, _, hne, _, _, _ => by
      exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)) hne
  | _ + 1, [], _, _, _, _, _, hne, _, _, _ => absurd rfl hne
  | _ + 1, [i], C, vals, c, _, _, _, hC, _, hval => by
      refine RWTree.Spec.pure ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only; split_ifs
        · exact hC
        · exact chartValid_nil
      · intro j hj
        simp only [List.mem_singleton] at hj
        simp [hj]
      · intro j₁ j₂ hne12
        by_cases h1 : j₁ = i
        · subst h1; simp [Ne.symm hne12]
        · simp [h1]
      · ext x; simp only [mem_iUnion]; constructor
        · rintro ⟨j, hj⟩
          split_ifs at hj with h
          · exact hj
          · simp at hj
        · intro hx; exact ⟨i, by simpa using hx⟩
      · intro j hj
        simp only [List.mem_singleton] at hj; subst hj
        have := hval j List.mem_cons_self
        simpa using this
  | fuel + 1, i₁ :: i₂ :: B, C, vals, c, hlen, hnd, _, hC, hvals, hval => by
      cases C with
      | nil =>
          refine RWTree.Spec.pure ⟨fun _ => chartValid_nil, fun _ _ => rfl,
            fun _ _ _ => by simp, by simp, ?_⟩
          intro j hj
          have := hval j hj
          simp only [chartSet_nil, CakeValuation.val_empty] at this ⊢
          have hpos : (0 : ℝ) < ((i₁ :: i₂ :: B).length : ℝ) := by
            simp only [List.length_cons]; positivity
          nlinarith
      | cons s C' =>
          simp only [propDivAux]
          have hneC : (s :: C') ≠ [] := by simp
          have hBlen : (i₁ :: i₂ :: B).length = B.length + 2 := by simp
          have hm := marksAll_spec V hC hneC vals (j := B.length + 2) (by omega)
            (i₁ :: i₂ :: B) hvals
          refine (RWTree.Spec.bind hm
            (q₂ := (B.length + 1) + (B.length + 1) * (B.length + 1)) (fun ms hms => ?_)).mono_budget
            (by rw [hBlen]; nlinarith)
          split
          · rename_i hnone
            exfalso
            cases ms with
            | nil => simp [MarksPost] at hms
            | cons m ms' => exact earliest_ne_none m ms' hnone
          · rename_i w hw
            have hw' := earliest_spec ms w hw
            have hwB : w.1 ∈ i₁ :: i₂ :: B := by
              rw [← hms.1]; exact List.mem_map_of_mem hw'.1
            obtain ⟨hwpos, hwval⟩ := hms.2 w hw'.1
            have hBe_len : ((i₁ :: i₂ :: B).erase w.1).length = B.length + 1 := by
              rw [List.length_erase_of_mem hwB]; simp
            have hjR : (1 : ℝ) ≤ ((B.length + 2 : ℕ) : ℝ) := by
              have : 1 ≤ B.length + 2 := by omega
              exact_mod_cast this
            have hsplitv : ∀ i, (V i).val (chartSet (s :: C')) =
                (V i).val (chartSet (cutPre (s :: C') w.2.1 w.2.2)) +
                  (V i).val (chartSet (cutSuf (s :: C') w.2.1 w.2.2)) := by
              intro i
              rw [← cut_union hwpos, (V i).val_union_disjoint (cut_disjoint hC hwpos)
                (measurableSet_chartSet _)]
            have hu := updateVals_spec V hC hwpos vals ((i₁ :: i₂ :: B).erase w.1)
            refine (RWTree.Spec.bind hu (q₂ := (B.length + 1) * (B.length + 1))
              (fun vals' hv' => ?_)).mono_budget (by rw [hBe_len])
            have hIH := propDivAux_spec V fuel ((i₁ :: i₂ :: B).erase w.1)
              (cutSuf (s :: C') w.2.1 w.2.2) vals' c
              (by rw [hBe_len]; simp at hlen; omega) (hnd.erase _)
              (by intro h; rw [h] at hBe_len; simp at hBe_len)
              (cutSuf_valid hC hwpos)
              (fun i hi => by
                rw [hv' i hi, segVals_cutSuf _ hwpos, hvals i (List.mem_of_mem_erase hi)])
              (fun i hi => by
                have hiB : i ∈ i₁ :: i₂ :: B := List.mem_of_mem_erase hi
                obtain ⟨m, hm, hmi⟩ := List.mem_map.mp (hms.1 ▸ hiB : i ∈ ms.map Prod.fst)
                obtain ⟨hmpos, hmval⟩ := hms.2 m hm
                have hsub := cutPre_mono hwpos hmpos (hw'.2 m hm)
                have hle : (V i).val (chartSet (cutPre (s :: C') w.2.1 w.2.2)) ≤
                    (V i).val (chartSet (s :: C')) / ((B.length + 2 : ℕ) : ℝ) := by
                  calc _ ≤ (V i).val (chartSet (cutPre (s :: C') m.2.1 m.2.2)) :=
                        (V i).val_mono hsub
                    _ = _ := by
                        have hm1 : m.1 ∈ i₁ :: i₂ :: B := by rw [hmi]; exact hiB
                        rw [← hmi, hmval, hvals m.1 hm1, ← ChartValid.val_eq (V m.1) hC]
                have hX := hval i hiB
                rw [hBlen] at hX
                have := keeps_fraction hjR hX hle
                have hs := hsplitv i
                rw [hBe_len]
                push_cast at this ⊢
                nlinarith)
            rw [hBe_len] at hIH
            refine spec_bind_pure
              (f := fun shares => Function.update shares w.1 (cutPre (s :: C') w.2.1 w.2.2)) hIH
              (fun shares hsh => ?_)
            have hwnot : w.1 ∉ (i₁ :: i₂ :: B).erase w.1 := hnd.not_mem_erase
            have hshw : shares w.1 = [] := hsh.2.1 w.1 hwnot
            have hsubsuf : ∀ j, j ≠ w.1 →
                chartSet (shares j) ⊆ chartSet (cutSuf (s :: C') w.2.1 w.2.2) := by
              intro j _
              rw [← hsh.2.2.2.1]
              exact subset_iUnion (fun i => chartSet (shares i)) j
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i
              by_cases hi : i = w.1
              · subst hi; simp only [Function.update_self]; exact cutPre_valid hC hwpos
              · rw [Function.update_of_ne hi]; exact hsh.1 i
            · intro i hi
              have hiw : i ≠ w.1 := fun h => hi (h ▸ hwB)
              rw [Function.update_of_ne hiw]
              exact hsh.2.1 i (fun h => hi (List.mem_of_mem_erase h))
            · intro i j hij
              by_cases hi : i = w.1
              · subst hi
                have hj : j ≠ w.1 := fun h => hij h.symm
                rw [Function.update_self, Function.update_of_ne hj]
                exact (cut_disjoint hC hwpos).mono_right (hsubsuf j hj)
              · by_cases hj : j = w.1
                · subst hj
                  rw [Function.update_self, Function.update_of_ne hi]
                  exact ((cut_disjoint hC hwpos).mono_right (hsubsuf i hi)).symm
                · rw [Function.update_of_ne hi, Function.update_of_ne hj]
                  exact hsh.2.2.1 i j hij
            · ext x
              simp only [mem_iUnion]
              constructor
              · rintro ⟨i, hi⟩
                rw [← cut_union hwpos]
                by_cases h : i = w.1
                · subst h
                  rw [Function.update_self] at hi
                  exact Or.inl hi
                · rw [Function.update_of_ne h] at hi
                  exact Or.inr (hsubsuf i h hi)
              · intro hx
                rw [← cut_union hwpos] at hx
                rcases hx with hx | hx
                · exact ⟨w.1, by rw [Function.update_self]; exact hx⟩
                · rw [← hsh.2.2.2.1] at hx
                  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
                  have hiw : i ≠ w.1 := by
                    intro h; subst h; rw [hshw] at hi; simp at hi
                  exact ⟨i, by rw [Function.update_of_ne hiw]; exact hi⟩
            · intro i hi
              by_cases hiw : i = w.1
              · rw [hiw, Function.update_self]
                have hX := hval w.1 hwB
                rw [hBlen] at hX
                rw [hwval, hvals w.1 hwB, ← ChartValid.val_eq (V w.1) hC]
                have hjpos : (0 : ℝ) < ((B.length + 2 : ℕ) : ℝ) := by linarith
                rw [le_div_iff₀ hjpos]
                push_cast at hX ⊢
                linarith
              · rw [Function.update_of_ne hiw]
                exact hsh.2.2.2.2 i ((List.Nodup.mem_erase_iff hnd).mpr ⟨hiw, hi⟩)

/-- **The proportional `1/j`-mark division of a chart** (lines 1673–1677): read all segment values,
then run the `1/j`-mark rounds. -/
noncomputable def propDivide (B : List (Fin n)) (C : Chart) : RWTree n (Fin n → Chart) :=
  (readAll C B).bind (fun vals => propDivAux B.length B C vals)

/-- **Specification of the proportional division** (lines 1673–1677). For `p = |B| ≥ 1` distinct
buyers and a valid chart `C` with `m` segments, the procedure uses at most `p m + p^2 = O(k^2)`
queries (reading the `m` segment values once per buyer, then in the round with `j` buyers `j` cut
queries for the marks and `j - 1` evaluation queries for the losers' new first segment). It returns
pairwise-disjoint valid charts — finite unions of intervals — exactly covering `C`, empty outside
`B`, and every buyer `i ∈ B` receives a share worth at least `v_i(C) / p`. -/
theorem propDivide_spec (V : Fin n → CakeValuation) {B : List (Fin n)} {C : Chart}
    (hnd : B.Nodup) (hne : B ≠ []) (hC : ChartValid C) :
    RWTree.Spec V (PropPost V B C (fun i => (V i).val (chartSet C) / B.length))
      (B.length * C.length + B.length * B.length) (propDivide B C) := by
  have h1 := readAll_spec V C hC.1 B
  refine RWTree.Spec.bind h1 (fun vals hvals =>
    propDivAux_spec V B.length B C vals _ le_rfl hnd hne hC hvals (fun i _ => ?_))
  have hpos : (0 : ℝ) < B.length := by
    cases B with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [List.length_cons]; positivity
  rw [mul_div_cancel₀ _ hpos.ne']

/-- Every share is worth at least `v_i(S)/k` when `p ≤ k` (line 1676). -/
lemma share_ge_div_k {vS share : ℝ} {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) (hvS : 0 ≤ vS)
    (h : vS / p ≤ share) : vS / k ≤ share := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpk' : (p : ℝ) ≤ k := by exact_mod_cast hpk
  exact (div_le_div_of_nonneg_left hvS hp' hpk').trans h

end PropDivision

/-! ## Section 10: Child banks, child entrance regret, and cross-side guards (lines 1676–1678) -/

lemma chartValid_append {C₁ C₂ : Chart} (h₁ : ChartValid C₁) (h₂ : ChartValid C₂)
    (hd : Disjoint (chartSet C₁) (chartSet C₂)) : ChartValid (C₁ ++ C₂) := by
  refine ⟨fun s hs => ?_, List.pairwise_append.mpr ⟨h₁.2, h₂.2, fun s hs t ht => ?_⟩⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact h₁.1 s hs
    · exact h₂.1 s hs
  · exact hd.mono (subset_chartSet_of_mem hs) (subset_chartSet_of_mem ht)

lemma chartSet_flatMap {β : Type*} (L : List β) (f : β → Chart) :
    chartSet (L.flatMap f) = ⋃ b ∈ L, chartSet (f b) := by
  induction L with
  | nil => simp
  | cons b L ih =>
      rw [List.flatMap_cons, chartSet_append, ih]
      ext x; simp

lemma chartValid_flatMap {β : Type*} (L : List β) (f : β → Chart) (hnd : L.Nodup)
    (hv : ∀ b ∈ L, ChartValid (f b))
    (hd : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → Disjoint (chartSet (f b)) (chartSet (f b'))) :
    ChartValid (L.flatMap f) := by
  induction L with
  | nil => exact chartValid_nil
  | cons b L ih =>
      rw [List.flatMap_cons]
      have hnd' := List.nodup_cons.mp hnd
      refine chartValid_append (hv b List.mem_cons_self)
        (ih hnd'.2 (fun b' hb' => hv b' (List.mem_cons_of_mem b hb'))
          (fun b₁ h₁ b₂ h₂ hne => hd b₁ (List.mem_cons_of_mem b h₁) b₂
            (List.mem_cons_of_mem b h₂) hne)) ?_
      rw [chartSet_flatMap, Set.disjoint_iUnion₂_right]
      intro b' hb'
      exact hd b List.mem_cons_self b' (List.mem_cons_of_mem b hb')
        (fun h => hnd'.1 (h ▸ hb'))

section ChildBanks

variable {n : ℕ}

/-- The child bank of side `σ`: the pooled shares of the buyers of `B` on that side (line 1677). -/
def childBank (B : List (Fin n)) (side : Fin n → Bool) (shares : Fin n → Chart) (σ : Bool) :
    Chart :=
  (B.filter (fun i => side i = σ)).flatMap shares

lemma childBank_valid {V : Fin n → CakeValuation} {B : List (Fin n)} {C : Chart} {c : Fin n → ℝ}
    {shares : Fin n → Chart} (hnd : B.Nodup) (hpost : PropPost V B C c shares)
    (side : Fin n → Bool) (σ : Bool) : ChartValid (childBank B side shares σ) :=
  chartValid_flatMap _ _ (hnd.filter _) (fun i _ => hpost.1 i)
    (fun i _ j _ hij => hpost.2.2.1 i j hij)

lemma chartSet_childBank (B : List (Fin n)) (side : Fin n → Bool) (shares : Fin n → Chart)
    (σ : Bool) :
    chartSet (childBank B side shares σ) = ⋃ i ∈ B.filter (fun i => side i = σ), chartSet (shares i) :=
  chartSet_flatMap _ _

/-- **The two child banks are disjoint and together exhaust `S`** (line 1677). -/
theorem childBanks_partition {V : Fin n → CakeValuation} {B : List (Fin n)} {C : Chart}
    {c : Fin n → ℝ} {shares : Fin n → Chart} (hpost : PropPost V B C c shares)
    (side : Fin n → Bool) :
    Disjoint (chartSet (childBank B side shares true)) (chartSet (childBank B side shares false)) ∧
    chartSet (childBank B side shares true) ∪ chartSet (childBank B side shares false) =
      chartSet C := by
  rw [chartSet_childBank, chartSet_childBank]
  constructor
  · rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    have hsi := (List.mem_filter.mp hi).2
    have hsj := (List.mem_filter.mp hj).2
    refine hpost.2.2.1 i j (fun h => ?_)
    subst h
    simp_all
  · rw [← hpost.2.2.2.1]
    ext x
    simp only [mem_union, mem_iUnion, List.mem_filter, decide_eq_true_eq, exists_prop]
    constructor
    · rintro (⟨i, _, hx⟩ | ⟨i, _, hx⟩) <;> exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      by_cases hiB : i ∈ B
      · cases hσ : side i
        · exact Or.inr ⟨i, ⟨hiB, hσ⟩, hx⟩
        · exact Or.inl ⟨i, ⟨hiB, hσ⟩, hx⟩
      · rw [hpost.2.1 i hiB] at hx; simp at hx

lemma share_subset_childBank {B : List (Fin n)} (side : Fin n → Bool) (shares : Fin n → Chart)
    {i : Fin n} (hi : i ∈ B) :
    chartSet (shares i) ⊆ chartSet (childBank B side shares (side i)) := by
  intro x hx
  rw [chartSet_childBank]
  exact Set.mem_iUnion₂.mpr ⟨i, List.mem_filter.mpr ⟨hi, decide_eq_true rfl⟩, hx⟩

/-- **Each buyer's child bank is worth at least `v_i(S)/k` to her** (lines 1676–1677). -/
theorem childBank_value {V : Fin n → CakeValuation} {B : List (Fin n)} {C : Chart}
    {shares : Fin n → Chart} {k : ℕ} (hpost : PropPost V B C
      (fun i => (V i).val (chartSet C) / B.length) shares) (hB : 1 ≤ B.length)
    (hBk : B.length ≤ k) (side : Fin n → Bool) {i : Fin n} (hi : i ∈ B) :
    (V i).val (chartSet C) / k ≤ (V i).val (chartSet (childBank B side shares (side i))) := by
  have h1 := share_ge_div_k hB hBk ((V i).val_nonneg _) (hpost.2.2.2.2 i hi)
  exact h1.trans ((V i).val_mono (share_subset_childBank side shares hi))

/-- The child tolerance bound: `(e/(ρ - e) + e) k ≤ τ_next` for admissible `e`. -/
lemma child_tolerance_param {k : ℕ} {Γ τnext e : ℝ} (h : AdmissibleTol k Γ τnext e) :
    (e / (rhoR k Γ - e) + e) * k ≤ τnext := by
  have hρ := h.rho_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have h1 := h.e_div_le
  have h2 := h.e_le_τ
  have hN20 := inv_pow_bigN_pos h.k_pos 20
  have hτ := h.τ_pos
  -- `k N^{-20} ≤ 1`.
  have hkN : (k : ℝ) * ((bigN k : ℝ) ^ 20)⁻¹ ≤ 1 := by
    have h1N : ((bigN k : ℝ) ^ 20)⁻¹ ≤ ((bigN k : ℝ) ^ 1)⁻¹ := inv_pow_bigN_anti h.k_pos (by norm_num)
    rw [pow_one] at h1N
    have hNpos := bigN_pos h.k_pos
    have hkN' : (k : ℝ) ≤ (bigN k : ℝ) := by rw [bigN_eq]; linarith
    calc (k : ℝ) * ((bigN k : ℝ) ^ 20)⁻¹ ≤ (bigN k : ℝ) * (bigN k : ℝ)⁻¹ := by
          gcongr
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  -- `2e/ρ ≤ N^{-20} τ / 8` and `e ≤ N^{-20} τ / 16`.
  have h3 : 2 * e / rhoR k Γ ≤ ((bigN k : ℝ) ^ 20)⁻¹ * τnext / 8 := by
    rw [div_le_iff₀ hρ]; nlinarith
  have h4 : e ≤ ((bigN k : ℝ) ^ 20)⁻¹ * τnext / 16 := by
    have hρ1 := rhoR_le_one h.k_pos h.Γ_pos h.Γ_le_one
    have : rhoR k Γ * ((bigN k : ℝ) ^ 20)⁻¹ * τnext ≤ ((bigN k : ℝ) ^ 20)⁻¹ * τnext := by
      have := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hN20.le hτ.le)
      nlinarith
    linarith
  have hX : 0 < ((bigN k : ℝ) ^ 20)⁻¹ * τnext := mul_pos hN20 hτ
  have h5 : e / (rhoR k Γ - e) + e ≤ ((bigN k : ℝ) ^ 20)⁻¹ * τnext := by linarith
  calc (e / (rhoR k Γ - e) + e) * k ≤ ((bigN k : ℝ) ^ 20)⁻¹ * τnext * k := by
        gcongr
    _ = (k * ((bigN k : ℝ) ^ 20)⁻¹) * τnext := by ring
    _ ≤ 1 * τnext := by gcongr
    _ = τnext := one_mul _

/-- **Child entrance regret** (lines 1677–1678): the final regret `[e/(ρ - e) + e] v_i(S)` meets the
next entrance tolerance `τ_next v_i(B_side(i))`, since `v_i(B_side(i)) ≥ v_i(S)/k`. -/
theorem child_entrance_regret {k : ℕ} {Γ τnext e : ℝ} (h : AdmissibleTol k Γ τnext e)
    {vS vB : ℝ} (hvS : 0 ≤ vS) (hB : vS / k ≤ vB) :
    (e / (rhoR k Γ - e) + e) * vS ≤ τnext * vB := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have hp := child_tolerance_param h
  have hκ : 0 ≤ e / (rhoR k Γ - e) + e := by
    have := h.e_lt_rho; have := h.e_pos
    exact add_nonneg (div_nonneg this.le (by linarith)) this.le
  calc (e / (rhoR k Γ - e) + e) * vS = ((e / (rhoR k Γ - e) + e) * k) * (vS / k) := by
        field_simp
    _ ≤ τnext * (vS / k) := by gcongr
    _ ≤ τnext * vB := by gcongr; exact h.τ_pos.le

/-- **Cross-side guards cover the whole opposite child bank** (lines 1671–1673): a margin of more
than `v_i(S)` against a title covers every chart inside `S`, in particular the entire opposite
child bank. -/
theorem cross_side_guard {v : CakeValuation} {S Bopp : Set ℝ} (hsub : Bopp ⊆ S) {Fl FM : ℝ}
    (hmargin : Fl + v.val S < FM) : Fl + v.val Bopp < FM := by
  have := v.val_mono hsub
  linarith

end ChildBanks

/-! ## Section 11: The composed procedure in `RWTree` (lines 1588–1682)

The division of Section B.3 is a sequence of subroutine calls: Lemma A.5 for the reserves and for
the option arms, Lemma B.1 for the allocations of `L` and of `Z`, and the proportional division of
`S` from Section 9. We compose them in `RWTree` with the pure decision logic of Sections 5–8.
Because the number of option triples depends on the run (through the closed comparisons
`e_cl`), we count queries along each execution path. -/

/-! ### 11.1 Path-dependent query counting -/

/-- `SpecQ V post u t`: started after `u` queries, every legal execution of `t` issues only valid
queries, terminates, and returns some `x` after `u'` queries in total with `post x u'`. -/
inductive SpecQ {n : ℕ} (V : Fin n → CakeValuation) {α : Type} (post : α → ℕ → Prop) :
    ℕ → RWTree n α → Prop
  | pure {u : ℕ} {x : α} : post x u → SpecQ V post u (.pure x)
  | eval {u : ℕ} {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ b → b ≤ 1 → SpecQ V post (u + 1) (k ((V i).val (Icc a b))) →
      SpecQ V post u (.eval i a b k)
  | cut {u : ℕ} {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ 1 → 0 ≤ t → t ≤ (V i).val (Icc a 1) →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Icc a b) = t → SpecQ V post (u + 1) (k b)) →
      SpecQ V post u (.cut i a t k)

namespace SpecQ

variable {n : ℕ} {V : Fin n → CakeValuation}

lemma mono {α : Type} {P P' : α → ℕ → Prop} (himp : ∀ x u, P x u → P' x u) {u : ℕ}
    {t : RWTree n α} (h : SpecQ V P u t) : SpecQ V P' u t := by
  induction h with
  | pure hp => exact .pure (himp _ _ hp)
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 ih

lemma bind {α β : Type} {P : α → ℕ → Prop} {P₂ : β → ℕ → Prop} {u : ℕ} {t₁ : RWTree n α}
    {t₂ : α → RWTree n β} (h₁ : SpecQ V P u t₁)
    (h₂ : ∀ x u', P x u' → SpecQ V P₂ u' (t₂ x)) : SpecQ V P₂ u (t₁.bind t₂) := by
  induction h₁ with
  | pure hp => exact h₂ _ _ hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 ih

/-- A uniform budget gives a path count. -/
lemma of_spec {α : Type} {post : α → Prop} {q : ℕ} {t : RWTree n α}
    (h : RWTree.Spec V post q t) : ∀ u, SpecQ V (fun x u' => post x ∧ u' ≤ u + q) u t := by
  induction h with
  | pure hp => intro u; exact .pure ⟨hp, Nat.le_add_right _ _⟩
  | eval ha hab hb _ ih =>
      intro u
      exact .eval ha hab hb ((ih (u + 1)).mono (fun x u' h => ⟨h.1, by omega⟩))
  | cut ha ha1 ht ht1 _ ih =>
      intro u
      exact .cut ha ha1 ht ht1 (fun b h1 h2 h3 => (ih b h1 h2 h3 (u + 1)).mono
        (fun x u' h => ⟨h.1, by omega⟩))

/-- Every `SpecQ` tree has at least one legal execution. -/
lemma exists_leaf {α : Type} {P : α → ℕ → Prop} {u : ℕ} {t : RWTree n α}
    (h : SpecQ V P u t) : ∃ x u', P x u' ∧ u ≤ u' := by
  induction h with
  | pure hp => exact ⟨_, _, hp, le_rfl⟩
  | eval _ _ _ _ ih =>
      obtain ⟨x, u', hP, hu⟩ := ih
      exact ⟨x, u', hP, by omega⟩
  | @cut u i a t k ha ha1 ht ht1 _ ih =>
      obtain ⟨b, ⟨hab, hb1⟩, hval⟩ := (V i).exists_cut_point ha ha1 ht ht1
      obtain ⟨x, u', hP, hu⟩ := ih b hab hb1 hval
      exact ⟨x, u', hP, by omega⟩

/-- A path count that is uniformly bounded gives an `RWTree.Spec` budget. -/
theorem to_spec {α : Type} {post : α → Prop} {q : ℕ} {t : RWTree n α}
    (h : SpecQ V (fun x u' => post x ∧ u' ≤ q) 0 t) : RWTree.Spec V post q t := by
  have key : ∀ {u : ℕ} {t : RWTree n α}, SpecQ V (fun x u' => post x ∧ u' ≤ q) u t →
      RWTree.Spec V post (q - u) t := by
    intro u t h
    induction h with
    | pure hp => exact .pure hp.1
    | @eval u i a b k ha hab hb hk ih =>
        obtain ⟨_, u', hP, hu⟩ := hk.exists_leaf
        have : q - u = (q - (u + 1)) + 1 := by omega
        rw [this]
        exact .eval ha hab hb ih
    | @cut u i a t k ha ha1 ht ht1 hk ih =>
        obtain ⟨b, ⟨hab, hb1⟩, hval⟩ := (V i).exists_cut_point ha ha1 ht ht1
        obtain ⟨_, u', hP, hu⟩ := (hk b hab hb1 hval).exists_leaf
        have : q - u = (q - (u + 1)) + 1 := by omega
        rw [this]
        exact .cut ha ha1 ht ht1 ih
  simpa using key h

end SpecQ

/-! ### 11.2 Subroutine interfaces (Lemmas A.5 and B.1) -/

/-- A step function with finitely many breakpoints: constant on every closed interval that avoids
the breakpoints. -/
def IsStepFn (f : ℝ → ℝ) : Prop :=
  ∃ bp : List ℝ, ∀ x y, x ≤ y → (∀ p ∈ bp, p < x ∨ y < p) → f x = f y

/-- A finite family of charts partitions a set: valid charts, pairwise disjoint, covering it. -/
def ChartPart {ι : Type*} (S : Set ℝ) (P : ι → Chart) : Prop :=
  (∀ j, ChartValid (P j)) ∧ (∀ j j', j ≠ j' → Disjoint (chartSet (P j)) (chartSet (P j'))) ∧
    (⋃ j, chartSet (P j)) = S

section Interfaces

/-- Request to round the reserves of one round (Lemma A.5, line 1609). In the first round the
working bank is the saved account `U`, the refund labels are paid, and the reserve rates are
`λ α, λ ρ` (`scale = λ`); later rounds use the preceding `R`, no refunds, and `scale = 1`. -/
structure ResReq (k : ℕ) where
  bank : Chart
  refundTitles : Finset (Fin k)
  refund : Fin k → ℝ → ℝ
  scale : ℝ
  Q : ℝ → ℝ
  αr : ℝ
  ρr : ℝ
  acc : ℝ

/-- Output of the reserve rounding: refund pieces, `T, R, L`, and their public readings. -/
structure ResOut (k : ℕ) where
  F : Fin k → Chart
  T : Chart
  R : Chart
  L : Chart
  valF : Fin k → Fin k → ℝ
  valT : Fin k → ℝ
  valR : Fin k → ℝ
  qT : Fin k → ℝ
  qR : Fin k → ℝ
  valRsegs : Fin k → List ℝ

variable {k : ℕ}

/-- The reserve family of a rounding output. -/
def resFam (res : ResOut k) : Fin k ⊕ Fin 3 → Chart
  | .inl l => res.F l
  | .inr 0 => res.T
  | .inr 1 => res.R
  | .inr 2 => res.L

/-- Precondition of the reserve rounding: a recorded chart, recorded step rates (refunds and the
constant reserve rates) that leave a nonnegative remainder, and a recorded statistic. -/
def ResPre (V : Fin k → CakeValuation) (req : ResReq k) : Prop :=
  ChartValid req.bank ∧ IsUnitStat req.Q ∧ IsStepFn req.Q ∧ 0 < req.acc ∧ req.acc < 1 ∧
  0 < req.scale ∧ 0 ≤ req.αr ∧ 0 ≤ req.ρr ∧
  (∀ l, Measurable (req.refund l) ∧ IsStepFn (req.refund l) ∧ ∀ x, 0 ≤ req.refund l x) ∧
  (∀ l, l ∉ req.refundTitles → ∀ x, req.refund l x = 0) ∧
  (∀ x ∈ chartSet req.bank, ∑ l, req.refund l x + req.scale * (req.αr + req.ρr) ≤ 1) ∧
  ∀ i, 0 ≤ (V i).val (chartSet req.bank)

/-- Postcondition of the reserve rounding (Lemma A.5 with public readings, lines 1609–1613): the
refund pieces and `T, R, L` partition the bank, the readings are exact, and in every row with unit
`s_i = scale · v_i(bank) > 0` the refunds have total error at most `acc · s_i` while each reserve's
mass and `Q`-integral are within `acc · s_i` of their targets. The new `R` adds at most `segInc`
segments. -/
def ResPost (V : Fin k → CakeValuation) (segInc : ℕ) (req : ResReq k) (out : ResOut k) : Prop :=
  ChartPart (chartSet req.bank) (resFam out) ∧
    (∀ l, l ∉ req.refundTitles → out.F l = []) ∧
    (∀ i l, out.valF i l = (V i).val (chartSet (out.F l))) ∧
    (∀ i, out.valT i = (V i).val (chartSet out.T)) ∧
    (∀ i, out.valR i = (V i).val (chartSet out.R)) ∧
    (∀ i, out.qT i = qInt (V i) req.Q (chartSet out.T)) ∧
    (∀ i, out.qR i = qInt (V i) req.Q (chartSet out.R)) ∧
    (∀ i, out.valRsegs i = segVals (V i) out.R) ∧
    out.R.length ≤ req.bank.length + segInc ∧
    ∀ i, 0 < (V i).val (chartSet req.bank) →
      let s := req.scale * (V i).val (chartSet req.bank)
      (∑ l, |(V i).val (chartSet (out.F l)) -
          ∫ x in chartSet req.bank, req.refund l x ∂(V i).measure| ≤ req.acc * s) ∧
      |(V i).val (chartSet out.T) - req.αr * s| ≤ req.acc * s ∧
      |qInt (V i) req.Q (chartSet out.T) - req.αr * qMean (V i) req.Q (chartSet req.bank) * s| ≤
        req.acc * s ∧
      |(V i).val (chartSet out.R) - req.ρr * s| ≤ req.acc * s ∧
      |qInt (V i) req.Q (chartSet out.R) - req.ρr * qMean (V i) req.Q (chartSet req.bank) * s| ≤
        req.acc * s

/-- Request to make the option arms on `T` (Lemma A.5 with two named readers per pair,
lines 1624–1629). -/
structure OptReq (k : ℕ) where
  T : Chart
  M : ℕ
  rdM : Fin M → Fin k
  rdP : Fin M → Fin k
  mid : Fin M → ℝ
  Q : ℝ → ℝ
  acc : Fin k → ℝ

/-- Output of the option rounding: the two arms of every pair and their public readings. -/
structure OptOut (k M : ℕ) where
  armP : Fin M → Chart
  armM : Fin M → Chart
  valP : Fin M → Fin k → ℝ
  valM : Fin M → Fin k → ℝ

/-- The family of option arms: `(r, true)` is the `+` arm and `(r, false)` the `-` arm of pair `r`. -/
def armFam {M : ℕ} (out : OptOut k M) : Fin M × Bool → Chart :=
  fun j => if j.2 then out.armP j.1 else out.armM j.1

/-- Precondition of the option rounding. -/
def OptPre (req : OptReq k) : Prop :=
  ChartValid req.T ∧ IsUnitStat req.Q ∧ IsStepFn req.Q ∧ 1 ≤ req.M ∧
  (∀ r, 0 ≤ req.mid r ∧ req.mid r ≤ 1) ∧ ∀ r, 0 < req.acc (req.rdM r) ∧ 0 < req.acc (req.rdP r)

/-- Postcondition of the option rounding: the `2M` arms partition `T`, the readings are exact, and
each named reader's value of each arm of her pair is within her accuracy of the arm's rate
integral. -/
def OptPost (V : Fin k → CakeValuation) (req : OptReq k) (out : OptOut k req.M) : Prop :=
  ChartPart (chartSet req.T) (armFam out) ∧
    (∀ r i, out.valP r i = (V i).val (chartSet (out.armP r))) ∧
    (∀ r i, out.valM r i = (V i).val (chartSet (out.armM r))) ∧
    ∀ r, ∀ j ∈ [req.rdM r, req.rdP r],
      |(V j).val (chartSet (out.armP r)) -
          ∫ x in chartSet req.T, ratePlus req.M req.Q (req.mid r) x ∂(V j).measure| ≤ req.acc j ∧
      |(V j).val (chartSet (out.armM r)) -
          ∫ x in chartSet req.T, rateMinus req.M req.Q (req.mid r) x ∂(V j).measure| ≤ req.acc j

/-- Request to allocate a bank around fixed holdings (Lemma B.1, lines 1464–1472). -/
structure B1Req (k : ℕ) where
  bank : Chart
  act : Finset (Fin k)
  G : BipOpenGraph (Fin k) (Fin k)
  M : Fin k ≃ Fin k
  A : Fin k → Fin k → ℝ
  b : ℝ

/-- Output of Lemma B.1: a grant per title, the new matching, and the grants' readings. -/
structure B1Out (k : ℕ) where
  grant : Fin k → Chart
  M' : Fin k ≃ Fin k
  val : Fin k → Fin k → ℝ

/-- Precondition of Lemma B.1: active buyers positive on the recorded bank, an open matching of the
active buyers onto their titles with row shortfall at most `3 (1000k)^{-8} v_i(V)`. -/
def B1Pre (V : Fin k → CakeValuation) (req : B1Req k) : Prop :=
  2 ≤ k ∧ 0 < req.b ∧ ChartValid req.bank ∧ req.act.Nonempty ∧
  (∀ i ∈ req.act, 0 < (V i).val (chartSet req.bank)) ∧
  (∀ i ∈ req.act, (i, req.M i) ∈ req.G.edges) ∧
  (∀ i ∈ req.act, ∀ l, (i, l) ∈ req.G.edges → req.M.symm l ∈ req.act) ∧
  ∀ i ∈ req.act, req.G.rowShortfall req.A req.M i ≤
    3 * ((1000 * (k : ℝ)) ^ 8)⁻¹ * (V i).val (chartSet req.bank)

/-- Postcondition of Lemma B.1: the grants partition the bank and go to active titles, the new
matching moves only active buyers and stays open, the readings are exact, the open shortfall is at
most `k^{-b} v_i(V)`, and every active holder gains at least `v_i(V)/(2k) - k^{-b} v_i(V)` over
her initial assigned value. -/
def B1Post (V : Fin k → CakeValuation) (req : B1Req k) (out : B1Out k) : Prop :=
  ChartPart (chartSet req.bank) out.grant ∧
    (∀ l, req.M.symm l ∉ req.act → out.grant l = []) ∧
    (∀ i, i ∉ req.act → out.M' i = req.M i) ∧
    (∀ i ∈ req.act, (i, out.M' i) ∈ req.G.edges) ∧
    (∀ i l, out.val i l = (V i).val (chartSet (out.grant l))) ∧
    (∀ i ∈ req.act, req.G.rowShortfall (fun i' l => req.A i' l + out.val i' l) out.M' i ≤
      (k : ℝ) ^ (-req.b : ℝ) * (V i).val (chartSet req.bank)) ∧
    ∀ i ∈ req.act, req.A i (req.M i) + (V i).val (chartSet req.bank) / (2 * k) -
      (k : ℝ) ^ (-req.b : ℝ) * (V i).val (chartSet req.bank) ≤ req.A i (out.M' i) + out.val i (out.M' i)

end Interfaces

/-- The subroutine specifications that parameterize the composed procedure: Lemma A.5 for the
reserves (budget `costRes` for a given number of refund labels) and for the option arms (budget
`cOpt · k · (M + 1)`, the log-free bound with public readings), and Lemma B.1 (budget
`costB1 b`). -/
structure Oracles (k : ℕ) where
  res : ResReq k → RWTree k (ResOut k)
  opt : (req : OptReq k) → RWTree k (OptOut k req.M)
  b1 : B1Req k → RWTree k (B1Out k)

/-- The oracles meet the specifications of Lemmas A.5 and B.1. -/
structure OracleSpecs {k : ℕ} (O : Oracles k) (costRes : ℕ → ℕ) (cOpt : ℕ) (costB1 : ℝ → ℕ)
    (segInc : ℕ) : Prop where
  res : ∀ V req, ResPre V req →
    RWTree.Spec V (ResPost V segInc req) (costRes req.refundTitles.card) (O.res req)
  opt : ∀ V req, OptPre req →
    RWTree.Spec V (OptPost V req) (cOpt * k * (req.M + 1)) (O.opt req)
  b1 : ∀ V req, B1Pre V req → RWTree.Spec V (B1Post V req) (costB1 req.b) (O.b1 req)

/-! ### 11.3 The pairing on the open graph (lines 1618–1623) -/

section PairingOnGraph

variable {k : ℕ}

/-- Open positive readers of title `l` on side `σ` (`false` is the `-` side, `true` the `+` side). -/
def readersOn (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (l : Fin k) (σ : Bool) : Finset (Fin k) :=
  pos.filter (fun i => side i = σ ∧ (i, l) ∈ G.edges)

/-- The counting state of title `l`. -/
def tcOf (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (qA qB : Fin k → ℕ) (l : Fin k) : TitleCount :=
  ⟨(readersOn G pos side l false).card, (readersOn G pos side l true).card, qA l, qB l⟩

/-- A finset of buyers listed in increasing order. -/
def srt (s : Finset (Fin k)) : List (Fin k) := s.sort (· ≤ ·)

lemma srt_nodup (s : Finset (Fin k)) : (srt s).Nodup := Finset.sort_nodup _ _

lemma mem_srt {s : Finset (Fin k)} {i : Fin k} : i ∈ srt s ↔ i ∈ s := Finset.mem_sort _

lemma length_srt (s : Finset (Fin k)) : (srt s).length = s.card := Finset.length_sort _

lemma length_filter_srt (s : Finset (Fin k)) (P : Fin k → Prop) [DecidablePred P] :
    ((srt s).filter (fun x => decide (P x))).length = (s.filter P).card := by
  rw [← List.toFinset_card_of_nodup ((srt_nodup s).filter _), List.toFinset_filter]
  unfold srt
  rw [Finset.sort_toFinset]
  simp

/-- The pairs `(− reader, + reader)` formed at title `l` (lines 1619–1622). -/
def pairsAt (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (qA qB : Fin k → ℕ) (l : Fin k) : List (Fin k × Fin k) :=
  if (readersOn G pos side l false).card = 0 ∨ (readersOn G pos side l true).card = 0 then []
  else if (readersOn G pos side l false).card ≤ (readersOn G pos side l true).card then
    blockPairs (srt (readersOn G pos side l false)) (srt (readersOn G pos side l true))
      (pairDeg (qA l) (readersOn G pos side l false).card (readersOn G pos side l true).card)
  else
    (blockPairs (srt (readersOn G pos side l true)) (srt (readersOn G pos side l false))
      (pairDeg (qB l) (readersOn G pos side l true).card
        (readersOn G pos side l false).card)).map Prod.swap

lemma length_pairsAt (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k))
    (side : Fin k → Bool) (qA qB : Fin k → ℕ) (l : Fin k) :
    (pairsAt G pos side qA qB l).length = (tcOf G pos side qA qB l).triples := by
  unfold pairsAt TitleCount.triples tcOf
  dsimp only
  split_ifs with h0 hab
  · rfl
  · rw [length_blockPairs _ _ _ (by rw [length_srt, length_srt]; exact mul_pairDeg_le _ _ _),
      length_srt]
  · rw [List.length_map, length_blockPairs _ _ _
      (by rw [length_srt, length_srt]; exact mul_pairDeg_le _ _ _), length_srt]

lemma mem_pairsAt {G : BipOpenGraph (Fin k) (Fin k)} {pos : Finset (Fin k)}
    {side : Fin k → Bool} {qA qB : Fin k → ℕ} {l : Fin k} {p : Fin k × Fin k}
    (hp : p ∈ pairsAt G pos side qA qB l) :
    p.1 ∈ readersOn G pos side l false ∧ p.2 ∈ readersOn G pos side l true := by
  unfold pairsAt at hp
  split_ifs at hp with h0 hab
  · simp at hp
  · have := mem_blockPairs hp
    exact ⟨mem_srt.mp this.1, mem_srt.mp this.2⟩
  · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have := mem_blockPairs hq
    exact ⟨mem_srt.mp this.2, mem_srt.mp this.1⟩

/-- Updated quota of the `-` side. -/
def newQA (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (qA qB : Fin k → ℕ) (l : Fin k) : ℕ :=
  if (tcOf G pos side qA qB l).a = 0 ∨ (tcOf G pos side qA qB l).b = 0 then qA l
  else if (tcOf G pos side qA qB l).a ≤ (tcOf G pos side qA qB l).b then
    nextQuota (qA l) (tcOf G pos side qA qB l).a (tcOf G pos side qA qB l).b
  else qA l

/-- Updated quota of the `+` side. -/
def newQB (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (qA qB : Fin k → ℕ) (l : Fin k) : ℕ :=
  if (tcOf G pos side qA qB l).a = 0 ∨ (tcOf G pos side qA qB l).b = 0 then qB l
  else if (tcOf G pos side qA qB l).a ≤ (tcOf G pos side qA qB l).b then qB l
  else nextQuota (qB l) (tcOf G pos side qA qB l).b (tcOf G pos side qA qB l).a

/-- **The concrete round is a valid quota-doubling step at every title**: if the readers closed at
`l` form a set `C` that meets every pair at `l`, then the counts move by `ValidStep`. -/
theorem validStep_of_closures (G G' : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k))
    (side : Fin k → Bool) (qA qB : Fin k → ℕ) (l : Fin k) (C : Finset (Fin k))
    (hread : ∀ σ, readersOn G' pos side l σ = readersOn G pos side l σ \ C)
    (hcl : ∀ p ∈ pairsAt G pos side qA qB l, p.1 ∈ C ∨ p.2 ∈ C) :
    ValidStep (tcOf G pos side qA qB l)
      (tcOf G' pos side (newQA G pos side qA qB) (newQB G pos side qA qB) l) := by
  set A := readersOn G pos side l false with hA
  set B := readersOn G pos side l true with hB
  have hA' : readersOn G' pos side l false = A \ C := hread false
  have hB' : readersOn G' pos side l true = B \ C := hread true
  have hAle : (A \ C).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
  have hBle : (B \ C).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
  have hBC : B.card - (B \ C).card = (B.filter (· ∈ C)).card := by
    have := Finset.card_filter_add_card_filter_not (s := B) (· ∈ C)
    have h2 : B.filter (fun x => ¬ x ∈ C) = B \ C := by ext x; simp [Finset.mem_sdiff]
    rw [h2] at this; omega
  have hAC : A.card - (A \ C).card = (A.filter (· ∈ C)).card := by
    have := Finset.card_filter_add_card_filter_not (s := A) (· ∈ C)
    have h2 : A.filter (fun x => ¬ x ∈ C) = A \ C := by ext x; simp [Finset.mem_sdiff]
    rw [h2] at this; omega
  unfold ValidStep tcOf newQA newQB
  simp only [← hA, ← hB, hA', hB']
  unfold tcOf at *
  simp only [← hA, ← hB]
  refine ⟨hAle, hBle, ?_⟩
  split_ifs with h0 hab
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    have hpairs : pairsAt G pos side qA qB l =
        blockPairs (srt A) (srt B) (pairDeg (qA l) A.card B.card) := by
      unfold pairsAt; rw [← hA, ← hB]; simp only [h0, hab, ↓reduceIte]
    have hlen : (srt A).length * pairDeg (qA l) A.card B.card ≤ (srt B).length := by
      rw [length_srt, length_srt]; exact mul_pairDeg_le _ _ _
    have := survivors_mul_le_closed (fun x => x ∈ C) (srt A) (srt B) _ hlen
      (fun p hp => hcl p (hpairs ▸ hp))
    rw [length_filter_srt A (fun x => ¬ x ∈ C), length_filter_srt B (fun x => x ∈ C)] at this
    have h2 : A.filter (fun x => ¬ x ∈ C) = A \ C := by ext x; simp [Finset.mem_sdiff]
    rw [h2] at this
    omega
  · refine ⟨rfl, rfl, ?_⟩
    have hpairs : pairsAt G pos side qA qB l =
        (blockPairs (srt B) (srt A) (pairDeg (qB l) B.card A.card)).map Prod.swap := by
      unfold pairsAt; rw [← hA, ← hB]; simp only [h0, hab, ↓reduceIte]
    have hlen : (srt B).length * pairDeg (qB l) B.card A.card ≤ (srt A).length := by
      rw [length_srt, length_srt]; exact mul_pairDeg_le _ _ _
    have := survivors_mul_le_closed (fun x => x ∈ C) (srt B) (srt A) _ hlen
      (fun p hp => by
        have := hcl p.swap (by rw [hpairs]; exact List.mem_map_of_mem hp)
        exact this.symm)
    rw [length_filter_srt B (fun x => ¬ x ∈ C), length_filter_srt A (fun x => x ∈ C)] at this
    have h2 : B.filter (fun x => ¬ x ∈ C) = B \ C := by ext x; simp [Finset.mem_sdiff]
    rw [h2] at this
    omega

/-- All triples `(title, − reader, + reader)` of a round. -/
def allTriples (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (qA qB : Fin k → ℕ) : List (Fin k × Fin k × Fin k) :=
  (List.finRange k).flatMap (fun l => (pairsAt G pos side qA qB l).map (fun p => (l, p.1, p.2)))

lemma mem_allTriples {G : BipOpenGraph (Fin k) (Fin k)} {pos : Finset (Fin k)}
    {side : Fin k → Bool} {qA qB : Fin k → ℕ} {x : Fin k × Fin k × Fin k} :
    x ∈ allTriples G pos side qA qB ↔ (x.2.1, x.2.2) ∈ pairsAt G pos side qA qB x.1 := by
  unfold allTriples
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨l, p, hp, rfl⟩; exact hp
  · intro h; exact ⟨x.1, (x.2.1, x.2.2), h, rfl⟩

lemma length_allTriples (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k))
    (side : Fin k → Bool) (qA qB : Fin k → ℕ) :
    (allTriples G pos side qA qB).length = ∑ l, (tcOf G pos side qA qB l).triples := by
  unfold allTriples
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [List.length_map, length_pairsAt]

lemma readers_card_add_le (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k))
    (side : Fin k → Bool) (l : Fin k) :
    (readersOn G pos side l false).card + (readersOn G pos side l true).card ≤ k := by
  have hdisj : Disjoint (readersOn G pos side l false) (readersOn G pos side l true) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [readersOn, Finset.mem_filter] at h1 h2
    rw [h1.2.1] at h2; exact absurd h2.2.1 (by simp)
  rw [← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans (by simp)

/-- **`M ≤ k^2` triples per round** for the concrete pairing (line 1622). -/
theorem length_allTriples_le (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k))
    (side : Fin k → Bool) (qA qB : Fin k → ℕ) :
    (allTriples G pos side qA qB).length ≤ k ^ 2 := by
  rw [length_allTriples]
  exact round_triples_le_sq (by simp) _ (fun l => readers_card_add_le G pos side l)

/-- Each triple's readers are open readers of its title on the `-` and `+` sides. -/
lemma allTriples_readers {G : BipOpenGraph (Fin k) (Fin k)} {pos : Finset (Fin k)}
    {side : Fin k → Bool} {qA qB : Fin k → ℕ} {x : Fin k × Fin k × Fin k}
    (hx : x ∈ allTriples G pos side qA qB) :
    x.2.1 ∈ readersOn G pos side x.1 false ∧ x.2.2 ∈ readersOn G pos side x.1 true :=
  mem_pairsAt (mem_allTriples.mp hx)

/-- A round with a mixed title forms at least one triple. -/
lemma allTriples_ne_nil {G : BipOpenGraph (Fin k) (Fin k)} {pos : Finset (Fin k)}
    {side : Fin k → Bool} {qA qB : Fin k → ℕ} (hqA : ∀ l, 1 ≤ qA l) (hqB : ∀ l, 1 ≤ qB l)
    {l : Fin k} (hl : (tcOf G pos side qA qB l).Mixed) :
    1 ≤ (allTriples G pos side qA qB).length := by
  rw [length_allTriples]
  have := TitleCount.triples_pos hl (hqA l) (hqB l)
  exact this.trans (Finset.single_le_sum (f := fun l => (tcOf G pos side qA qB l).triples)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))

/-- Total open readers over all titles is the number of open edges when all edges have positive
buyers. -/
lemma sum_readers_eq_card (G : BipOpenGraph (Fin k) (Fin k)) (pos : Finset (Fin k))
    (side : Fin k → Bool) (hG : ∀ e ∈ G.edges, e.1 ∈ pos) :
    ∑ l, ((readersOn G pos side l false).card + (readersOn G pos side l true).card) =
      G.edges.card := by
  rw [show G.edges.card = G.numEdges from rfl, ← BipOpenGraph.sum_titleDeg]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hdisj : Disjoint (readersOn G pos side l false) (readersOn G pos side l true) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [readersOn, Finset.mem_filter] at h1 h2
    rw [h1.2.1] at h2; exact absurd h2.2.1 (by simp)
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold BipOpenGraph.titleDeg
  congr 1
  ext i
  simp only [readersOn, Finset.mem_union, Finset.mem_filter, BipOpenGraph.mem_readers]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
  · intro h
    have hi : i ∈ pos := hG (i, l) h
    cases hs : side i
    · exact Or.inl ⟨hi, rfl, h⟩
    · exact Or.inr ⟨hi, rfl, h⟩

end PairingOnGraph

/-! ### 11.4 Input, state, and the composed procedure -/

/-- The input of the division (lines 1590–1597): the saved unspent account `U` with its recorded
values, the scores `A₀` of the existing holdings, the entrance matching `M₀` and open comparisons
`G₀` of the positive rows, the positive buyers and their sides of the measured gap, the refunds
still owed by the account, and the statistic `Q` with its gap `Γ`. -/
structure B3Input (k : ℕ) where
  U : Chart
  valU : Fin k → ℝ
  A₀ : Fin k → Fin k → ℝ
  M₀ : Fin k ≃ Fin k
  G₀ : BipOpenGraph (Fin k) (Fin k)
  pos : Finset (Fin k)
  side : Fin k → Bool
  refundTitles : Finset (Fin k)
  refund : Fin k → ℝ → ℝ
  rstar : ℝ
  Q : ℝ → ℝ
  Γ : ℝ
  τnext : ℝ
  e : ℝ

/-- The state between subroutine calls. -/
structure B3St (k : ℕ) where
  G : BipOpenGraph (Fin k) (Fin k)
  M : Fin k ≃ Fin k
  A : Fin k → Fin k → ℝ
  H : Fin k → Chart
  Z : Chart
  T : Chart
  R : Chart
  L : Chart
  valT : Fin k → ℝ
  valR : Fin k → ℝ
  qT : Fin k → ℝ
  valRsegs : Fin k → List ℝ
  valZ : Fin k → ℝ
  unit : Fin k → ℝ
  qA : Fin k → ℕ
  qB : Fin k → ℕ
  rounds : ℕ
  trip : ℕ
  mixedCnt : Fin k → ℕ

/-- The output: final open graph and matching, the new holdings of every title, the two child
banks, the final reserve `S`, the number of rounds `t0`, and the number of triples formed. -/
structure B3Out (k : ℕ) where
  G : BipOpenGraph (Fin k) (Fin k)
  M : Fin k ≃ Fin k
  H : Fin k → Chart
  Cplus : Chart
  Cminus : Chart
  S : Chart
  rounds : ℕ
  trip : ℕ

section Procedure

variable {k : ℕ}

/-- The Lemma B.1 accuracy for `L`: `k^{-b_L} = e λ` (line 1640). -/
noncomputable def bL (inp : B3Input k) : ℝ :=
  Real.log (1 / (inp.e * lamR inp.rstar)) / Real.log k

/-- The Lemma B.1 accuracy for `Z`: `k^{-b_Z} = e λ (ρ/2)^{t0}` (lines 1663–1664). -/
noncomputable def bZ (inp : B3Input k) (t0 : ℕ) : ℝ :=
  Real.log (1 / (inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t0))) / Real.log k

/-- The state before the first round. -/
def initSt (inp : B3Input k) : B3St k where
  G := inp.G₀
  M := inp.M₀
  A := inp.A₀
  H := fun _ => []
  Z := []
  T := []
  R := inp.U
  L := []
  valT := fun _ => 0
  valR := inp.valU
  qT := fun _ => 0
  valRsegs := fun _ => []
  valZ := fun _ => 0
  unit := fun _ => 0
  qA := fun _ => 1
  qB := fun _ => 1
  rounds := 0
  trip := 0
  mixedCnt := fun _ => 0

/-- The first reserve rounding: pay the refunds and round `T, R` at rates `λα, λρ` (lines
1601–1606). -/
noncomputable def prepReq (inp : B3Input k) : ResReq k where
  bank := inp.U
  refundTitles := inp.refundTitles
  refund := inp.refund
  scale := lamR inp.rstar
  Q := inp.Q
  αr := alphaR k
  ρr := rhoR k inp.Γ
  acc := inp.e

/-- A later reserve rounding on the preceding `R` at rates `α, ρ` (lines 1606–1607). -/
noncomputable def laterReq (inp : B3Input k) (st : B3St k) : ResReq k where
  bank := st.R
  refundTitles := ∅
  refund := fun _ _ => 0
  scale := 1
  Q := inp.Q
  αr := alphaR k
  ρr := rhoR k inp.Γ
  acc := inp.e

/-- Install the reserves of a round: refunds go to their titles, and `T, R, L` become the working
reserves with their readings. -/
def withReserves (st : B3St k) (res : ResOut k) (newUnit : Fin k → ℝ) : B3St k :=
  { st with
    H := fun l => st.H l ++ res.F l
    A := fun i l => st.A i l + res.valF i l
    T := res.T
    R := res.R
    L := res.L
    valT := res.valT
    valR := res.valR
    qT := res.qT
    valRsegs := res.valRsegs
    unit := newUnit }

/-- The triples of the current round. -/
def trsOf (inp : B3Input k) (st : B3St k) : List (Fin k × Fin k × Fin k) :=
  allTriples st.G inp.pos inp.side st.qA st.qB

/-- The option request: midpoints of the readers' recorded `Q`-means on `T`, accuracy `h s_i / 4`
(lines 1624–1629). -/
noncomputable def optReqOf (inp : B3Input k) (st : B3St k) : OptReq k where
  T := st.T
  M := (trsOf inp st).length
  rdM := fun r => ((trsOf inp st).get r).2.1
  rdP := fun r => ((trsOf inp st).get r).2.2
  mid := fun r => (st.qT ((trsOf inp st).get r).2.1 / st.valT ((trsOf inp st).get r).2.1 +
    st.qT ((trsOf inp st).get r).2.2 / st.valT ((trsOf inp st).get r).2.2) / 2
  Q := inp.Q
  acc := fun i => hR k inp.Γ * st.unit i / 4

/-- The title of each triple. -/
def ttlOf (inp : B3Input k) (st : B3St k) (r : Fin (optReqOf inp st).M) : Fin k :=
  ((trsOf inp st).get r).1

/-- No options (the round has no mixed title). -/
def emptyOpt (M : ℕ) : OptOut k M := ⟨fun _ => [], fun _ => [], fun _ _ => 0, fun _ _ => 0⟩

/-- Make the option arms, or none if no title is mixed (line 1630). -/
noncomputable def optStep (O : Oracles k) (inp : B3Input k) (st : B3St k) :
    RWTree k (OptOut k (optReqOf inp st).M) :=
  if (optReqOf inp st).M = 0 then .pure (emptyOpt _) else O.opt (optReqOf inp st)

/-- The Lemma B.1 request on `L` with the posted scores (lines 1633 and 1639); without options the
whole of `T` returns to `L` (line 1630). -/
noncomputable def b1ReqOf (inp : B3Input k) (st : B3St k)
    (oo : OptOut k (optReqOf inp st).M) : B1Req k where
  bank := if (optReqOf inp st).M = 0 then st.L ++ st.T else st.L
  act := inp.pos
  G := st.G
  M := st.M
  A := postedScore st.A (ttlOf inp st) oo.valP oo.valM
  b := bL inp

/-- The chart of the arm the holder chooses in pair `r` (line 1641). -/
noncomputable def chosenChart (inp : B3Input k) (st : B3St k) (oo : OptOut k (optReqOf inp st).M)
    (out : B1Out k) (r : Fin (optReqOf inp st).M) : Chart :=
  if choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r then oo.armP r else oo.armM r

/-- The chart of the arm left unchosen in pair `r`, saved for `Z` (line 1645). -/
noncomputable def unchosenChart (inp : B3Input k) (st : B3St k)
    (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) (r : Fin (optReqOf inp st).M) : Chart :=
  if choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r then oo.armM r else oo.armP r

/-- The incidences closed in the round: in every triple, the reader whose preferred arm was lost
(lines 1643–1645). -/
noncomputable def closedSet (inp : B3Input k) (st : B3St k) (oo : OptOut k (optReqOf inp st).M)
    (out : B1Out k) : Finset (Fin k × Fin k) :=
  Finset.univ.image (fun r => (loserOf out.M' (ttlOf inp st) oo.valP oo.valM
    (optReqOf inp st).rdM (optReqOf inp st).rdP r, ttlOf inp st r))

/-- The pure update after the allocation (lines 1640–1645): every holder takes her preferred arm,
the losers' incidences close, the unchosen arms are saved for `Z`, and the quotas, counters, and
recorded scores are updated. -/
noncomputable def afterRound (inp : B3Input k) (st : B3St k)
    (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) : B3St k :=
  { st with
    G := ⟨st.G.edges \ closedSet inp st oo out⟩
    M := out.M'
    A := realizedScore st.A (ttlOf inp st) oo.valP oo.valM out.val out.M'
    H := fun l => st.H l ++
      ((List.finRange (optReqOf inp st).M).filter (fun r => ttlOf inp st r = l)).flatMap
        (chosenChart inp st oo out) ++ out.grant l
    Z := st.Z ++ (List.finRange (optReqOf inp st).M).flatMap (unchosenChart inp st oo out)
    T := []
    L := []
    valT := fun _ => 0
    qT := fun _ => 0
    valZ := fun i => st.valZ i + ∑ r, unchosenVal out.M' (ttlOf inp st) oo.valP oo.valM r i
    qA := newQA st.G inp.pos inp.side st.qA st.qB
    qB := newQB st.G inp.pos inp.side st.qA st.qB
    rounds := st.rounds + 1
    trip := st.trip + (optReqOf inp st).M
    mixedCnt := fun l => if (tcOf st.G inp.pos inp.side st.qA st.qB l).Mixed then
      st.mixedCnt l + 1 else st.mixedCnt l }

/-- One round: options, then Lemma B.1 on `L`, then the pure update. -/
noncomputable def roundTree (O : Oracles k) (inp : B3Input k) (st : B3St k) : RWTree k (B3St k) :=
  (optStep O inp st).bind fun oo =>
    (O.b1 (b1ReqOf inp st oo)).bind fun out => .pure (afterRound inp st oo out)

/-- Some title is still mixed. -/
def AnyMixed (inp : B3Input k) (st : B3St k) : Prop :=
  ∃ l, (tcOf st.G inp.pos inp.side st.qA st.qB l).Mixed

instance (inp : B3Input k) (st : B3St k) : Decidable (AnyMixed inp st) := by
  unfold AnyMixed; infer_instance

/-- The complete open graph on the buyers positive on `Z` and their titles (line 1665). -/
def zGraph (st : B3St k) (PZ : Finset (Fin k)) : BipOpenGraph (Fin k) (Fin k) :=
  ⟨(PZ ×ˢ PZ).image (fun p => (p.1, st.M p.2))⟩

/-- The Lemma B.1 request on `Z` with empty holdings (line 1665). -/
noncomputable def zReq (inp : B3Input k) (st : B3St k) (PZ : Finset (Fin k)) : B1Req k where
  bank := st.Z
  act := PZ
  G := zGraph st PZ
  M := st.M
  A := fun _ _ => 0
  b := bZ inp st.rounds

/-- The title receiving `Z` when every reader is null on `Z` (line 1667). -/
noncomputable def zDefault (inp : B3Input k) (st : B3St k) : Option (Fin k) :=
  if h : inp.pos.Nonempty then some (st.M (inp.pos.min' h)) else none

/-- Allocate `Z` and attach each buyer's grant to her final matched title (lines 1664–1668). -/
noncomputable def zStep (O : Oracles k) (inp : B3Input k) (st : B3St k) :
    RWTree k (Fin k → Chart) :=
  if (inp.pos.filter (fun i => 0 < st.valZ i)).Nonempty then
    (O.b1 (zReq inp st (inp.pos.filter (fun i => 0 < st.valZ i)))).bind fun out =>
      .pure (fun l => out.grant (out.M' (st.M.symm l)))
  else .pure (fun l => if zDefault inp st = some l then st.Z else [])

/-- The output after attaching the `Z` grants and pooling the shares of `S`. -/
def finalOut (inp : B3Input k) (st : B3St k) (zg : Fin k → Chart) (shares : Fin k → Chart) :
    B3Out k where
  G := st.G
  M := st.M
  H := fun l => st.H l ++ zg l
  Cplus := childBank (srt inp.pos) inp.side shares true
  Cminus := childBank (srt inp.pos) inp.side shares false
  S := st.R
  rounds := st.rounds
  trip := st.trip

/-- Finish: allocate `Z`, divide `S = R` proportionally among the positive buyers, and pool the
shares on each side into the child banks (lines 1661–1678). -/
noncomputable def finishTree (O : Oracles k) (inp : B3Input k) (st : B3St k) :
    RWTree k (B3Out k) :=
  (zStep O inp st).bind fun zg =>
    (propDivAux (srt inp.pos).length (srt inp.pos) st.R st.valRsegs).bind fun shares =>
      .pure (finalOut inp st zg shares)

/-- Later rounds, while some title is mixed (lines 1606–1660). -/
noncomputable def loopTree (O : Oracles k) (inp : B3Input k) : ℕ → B3St k → RWTree k (B3Out k)
  | 0, st => finishTree O inp st
  | fuel + 1, st =>
      if AnyMixed inp st then
        (O.res (laterReq inp st)).bind fun res =>
          (roundTree O inp (withReserves st res st.valR)).bind fun st' => loopTree O inp fuel st'
      else finishTree O inp st

/-- **The division of Section B.3**: prepare the reserves and pay the refunds, run the first
round, then later rounds while some title is mixed, and finish. -/
noncomputable def b3Tree (O : Oracles k) (inp : B3Input k) : RWTree k (B3Out k) :=
  (O.res (prepReq inp)).bind fun res =>
    (roundTree O inp (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i))).bind
      fun st1 => loopTree O inp (4 * Nat.log 2 k + 4) st1

end Procedure

/-! ### 11.5 Physical bookkeeping -/

/-- A family of sets partitions `S`: pairwise disjoint with union `S`. -/
def IsPart {ι : Type*} (S : Set ℝ) (P : ι → Set ℝ) : Prop :=
  (∀ j j', j ≠ j' → Disjoint (P j) (P j')) ∧ (⋃ j, P j) = S

lemma IsPart.subset {ι : Type*} {S : Set ℝ} {P : ι → Set ℝ} (h : IsPart S P) (j : ι) :
    P j ⊆ S := h.2 ▸ subset_iUnion P j

lemma ChartPart.isPart {ι : Type*} {S : Set ℝ} {P : ι → Chart} (h : ChartPart S P) :
    IsPart S (fun j => chartSet (P j)) := ⟨h.2.1, h.2.2⟩

lemma IsPart.exists_mem {ι : Type*} {S : Set ℝ} {P : ι → Set ℝ} (h : IsPart S P) {x : ℝ}
    (hx : x ∈ S) : ∃ j, x ∈ P j := by
  rw [← h.2] at hx; exact mem_iUnion.mp hx

/-- **Refining a partition**: remove the pieces in `rem`, partition their union by `Q`, and merge
each sub-piece into its destination piece. -/
theorem isPart_refine {ι κ : Type*} {S : Set ℝ} {P : ι → Set ℝ} (hP : IsPart S P)
    (rem : ι → Prop) [DecidablePred rem] {Q : κ → Set ℝ}
    (hQ : IsPart (⋃ σ, ⋃ (_ : rem σ), P σ) Q) (dest : κ → ι) (P' : ι → Set ℝ)
    (hP' : ∀ τ, P' τ = (if rem τ then ∅ else P τ) ∪ ⋃ j, ⋃ (_ : dest j = τ), Q j) :
    IsPart S P' := by
  have hQsub : ∀ j x, x ∈ Q j → ∃ σ, rem σ ∧ x ∈ P σ := by
    intro j x hx
    have := hQ.subset j hx
    simp only [mem_iUnion, exists_prop] at this
    exact this
  refine ⟨fun τ τ' hne => ?_, ?_⟩
  · rw [hP' τ, hP' τ', Set.disjoint_left]
    intro x hx hx'
    simp only [mem_union, mem_iUnion, exists_prop] at hx hx'
    rcases hx with hx | ⟨j, hj, hxj⟩ <;> rcases hx' with hx' | ⟨j', hj', hxj'⟩
    · by_cases h1 : rem τ
      · simp only [h1, ↓reduceIte] at hx; exact hx.elim
      · by_cases h2 : rem τ'
        · simp only [h2, ↓reduceIte] at hx'; exact hx'.elim
        · simp only [h1, h2, ↓reduceIte] at hx hx'
          exact Set.disjoint_left.mp (hP.1 τ τ' hne) hx hx'
    · by_cases h1 : rem τ
      · simp only [h1, ↓reduceIte] at hx; exact hx.elim
      · simp only [h1, ↓reduceIte] at hx
        obtain ⟨σ, hσ, hxσ⟩ := hQsub j' x hxj'
        exact Set.disjoint_left.mp (hP.1 τ σ (fun h => h1 (h ▸ hσ))) hx hxσ
    · by_cases h1 : rem τ'
      · simp only [h1, ↓reduceIte] at hx'; exact hx'.elim
      · simp only [h1, ↓reduceIte] at hx'
        obtain ⟨σ, hσ, hxσ⟩ := hQsub j x hxj
        exact Set.disjoint_left.mp (hP.1 τ' σ (fun h => h1 (h ▸ hσ))) hx' hxσ
    · have hjj : j ≠ j' := by
        intro h; subst h; exact hne (hj.symm.trans hj')
      exact Set.disjoint_left.mp (hQ.1 j j' hjj) hxj hxj'
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨τ, hx⟩
      rw [hP' τ] at hx
      simp only [mem_union, mem_iUnion, exists_prop] at hx
      rcases hx with hx | ⟨j, _, hxj⟩
      · by_cases h1 : rem τ
        · simp only [h1, ↓reduceIte] at hx; exact hx.elim
        · simp only [h1, ↓reduceIte] at hx; exact hP.subset τ hx
      · obtain ⟨σ, _, hxσ⟩ := hQsub j x hxj
        exact hP.subset σ hxσ
    · intro hx
      obtain ⟨σ, hxσ⟩ := hP.exists_mem hx
      by_cases hσ : rem σ
      · have : x ∈ ⋃ σ, ⋃ (_ : rem σ), P σ := mem_iUnion₂.mpr ⟨σ, hσ, hxσ⟩
        obtain ⟨j, hxj⟩ := hQ.exists_mem this
        refine ⟨dest j, ?_⟩
        rw [hP' (dest j)]
        exact Or.inr (mem_iUnion₂.mpr ⟨j, rfl, hxj⟩)
      · refine ⟨σ, ?_⟩
        rw [hP' σ]
        simp only [hσ, ↓reduceIte]
        exact Or.inl hxσ

/-- Two disjoint partitioned sets give a partition of their union. -/
lemma isPart_sum {κ₁ κ₂ : Type*} {A B : Set ℝ} (hAB : Disjoint A B) {Q₁ : κ₁ → Set ℝ}
    {Q₂ : κ₂ → Set ℝ} (h₁ : IsPart A Q₁) (h₂ : IsPart B Q₂) :
    IsPart (A ∪ B) (Sum.elim Q₁ Q₂) := by
  refine ⟨fun j j' hne => ?_, ?_⟩
  · rcases j with j | j <;> rcases j' with j' | j'
    · exact h₁.1 j j' (fun h => hne (h ▸ rfl))
    · exact hAB.mono (h₁.subset j) (h₂.subset j')
    · exact (hAB.mono (h₁.subset j') (h₂.subset j)).symm
    · exact h₂.1 j j' (fun h => hne (h ▸ rfl))
  · rw [← h₁.2, ← h₂.2]
    ext x; simp

/-- Dropping empty pieces and reindexing injectively keeps a partition. -/
lemma isPart_comp {ι ι' : Type*} {S : Set ℝ} {P : ι → Set ℝ} (hP : IsPart S P) (f : ι' → ι)
    (hf : Function.Injective f) (hrest : ∀ j, (∀ j', f j' ≠ j) → P j = ∅) :
    IsPart S (P ∘ f) := by
  refine ⟨fun j j' hne => hP.1 _ _ (fun h => hne (hf h)), ?_⟩
  rw [← hP.2]
  ext x
  simp only [mem_iUnion, Function.comp]
  constructor
  · rintro ⟨j, hx⟩; exact ⟨f j, hx⟩
  · rintro ⟨j, hx⟩
    by_cases h : ∃ j', f j' = j
    · obtain ⟨j', rfl⟩ := h; exact ⟨j', hx⟩
    · have h' : ∀ j', f j' ≠ j := fun j' hj' => h ⟨j', hj'⟩
      rw [hrest j h'] at hx; exact hx.elim

/-- The slots of the state: the new holdings of every title, `Z`, `T`, `R`, and `L`. -/
def slots {k : ℕ} (st : B3St k) : Fin k ⊕ Fin 4 → Chart
  | .inl l => st.H l
  | .inr 0 => st.Z
  | .inr 1 => st.T
  | .inr 2 => st.R
  | .inr 3 => st.L

/-! ### 11.6 The invariants -/

section Invariants

variable {k : ℕ}

/-- `κ = e/(ρ - e) + e`, the final regret factor. -/
noncomputable def κOf (inp : B3Input k) : ℝ := inp.e / (rhoR k inp.Γ - inp.e) + inp.e

/-- `D = 2e/(ρ - e)`, the per-round drift of conditional means. -/
noncomputable def DOf (inp : B3Input k) : ℝ := 2 * inp.e / (rhoR k inp.Γ - inp.e)

/-- The counting state of title `l`. -/
def tcSt (inp : B3Input k) (st : B3St k) (l : Fin k) : TitleCount :=
  tcOf st.G inp.pos inp.side st.qA st.qB l

/-- The value of the working bank `T ∪ R ∪ L` in row `i`. -/
noncomputable def bankVal (V : Fin k → CakeValuation) (st : B3St k) (i : Fin k) : ℝ :=
  (V i).val (chartSet st.T ∪ chartSet st.R ∪ chartSet st.L)

/-- The ideal table after exact refunds: `Ã_{il} = A₀_{il} + ∫_U φ_l dv_i`. -/
noncomputable def idealTable (V : Fin k → CakeValuation) (inp : B3Input k) (i l : Fin k) : ℝ :=
  inp.A₀ i l + ∫ x in chartSet inp.U, inp.refund l x ∂(V i).measure

/-- The residual value `U_i = ∫_U w dv_i = v_i(U) - ∑_l ∫_U φ_l dv_i`. -/
noncomputable def residualVal (V : Fin k → CakeValuation) (inp : B3Input k) (i : Fin k) : ℝ :=
  (V i).val (chartSet inp.U) - ∑ l, ∫ x in chartSet inp.U, inp.refund l x ∂(V i).measure

/-- The hypotheses of Section B.3 (lines 1590–1597). -/
structure B3Hyp (V : Fin k → CakeValuation) (inp : B3Input k) : Prop where
  k_ge : 2 ≤ k
  adm : AdmissibleTol k inp.Γ inp.τnext inp.e
  U_valid : ChartValid inp.U
  valU : ∀ i, inp.valU i = (V i).val (chartSet inp.U)
  Q_stat : IsUnitStat inp.Q
  Q_step : IsStepFn inp.Q
  rstar_pos : 0 < inp.rstar
  rstar_le : inp.rstar ≤ 1
  refund_ok : ∀ l, Measurable (inp.refund l) ∧ IsStepFn (inp.refund l) ∧ ∀ x, 0 ≤ inp.refund l x
  refund_zero : ∀ l, l ∉ inp.refundTitles → ∀ x, inp.refund l x = 0
  residual : ∀ x ∈ chartSet inp.U, inp.rstar ≤ 1 - ∑ l, inp.refund l x
  pos_iff : ∀ i, i ∈ inp.pos ↔ 0 < (V i).val (chartSet inp.U)
  pos_ne : inp.pos.Nonempty
  gap : ∀ i ∈ inp.pos, ∀ j ∈ inp.pos, inp.side i = false → inp.side j = true →
    inp.Γ ≤ qMean (V j) inp.Q (chartSet inp.U) - qMean (V i) inp.Q (chartSet inp.U)
  G_pos : ∀ e ∈ inp.G₀.edges, e.1 ∈ inp.pos ∧ inp.M₀.symm e.2 ∈ inp.pos
  M_open : ∀ i ∈ inp.pos, (i, inp.M₀ i) ∈ inp.G₀.edges
  entry : ∀ i ∈ inp.pos, inp.G₀.rowShortfall (idealTable V inp) inp.M₀ i ≤
    ((bigN k : ℝ) ^ 8)⁻¹ * residualVal V inp i
  frozen_entry : ∀ i ∈ inp.pos, ∀ f, inp.M₀.symm f ∉ inp.pos →
    idealTable V inp i f ≤ idealTable V inp i (inp.M₀ i) + ((bigN k : ℝ) ^ 8)⁻¹ * residualVal V inp i

/-- Bookkeeping facts at every stage: the slots partition `U`, the readings are exact, the open
graph and matching are consistent, and the ghost counters satisfy the charging and termination
potentials of Section 7. -/
structure Common (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k) : Prop where
  phys : ChartPart (chartSet inp.U) (slots st)
  A_eq : ∀ i l, st.A i l = inp.A₀ i l + (V i).val (chartSet (st.H l))
  valT : ∀ i, st.valT i = (V i).val (chartSet st.T)
  valR : ∀ i, st.valR i = (V i).val (chartSet st.R)
  qT : ∀ i, st.qT i = qInt (V i) inp.Q (chartSet st.T)
  valZ : ∀ i, st.valZ i = (V i).val (chartSet st.Z)
  G_sub : st.G.edges ⊆ inp.G₀.edges
  M_open : ∀ i ∈ inp.pos, (i, st.M i) ∈ st.G.edges
  M_fix : ∀ i, i ∉ inp.pos → st.M i = inp.M₀ i
  qA_pos : ∀ l, 1 ≤ st.qA l
  qB_pos : ∀ l, 1 ≤ st.qB l
  charge : st.trip + ∑ l, chargePot (tcSt inp st l) + 2 * st.G.edges.card ≤
    2 * inp.G₀.edges.card
  term : ∀ l, termPot (Nat.log 2 k) (tcSt inp st l) + st.mixedCnt l ≤ 4 * Nat.log 2 k + 4
  mixedCnt : ∀ l, (tcSt inp st l).Mixed → st.mixedCnt l = st.rounds
  rounds_log : st.rounds ≤ 4 * Nat.log 2 k + 4
  edges : st.G.edges.card + st.rounds ≤ inp.G₀.edges.card + 1

/-- Row facts before a round (after its reserves are prepared). -/
structure RowB (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k) (i : Fin k) : Prop where
  unit_pos : 0 < st.unit i
  T_lo : (alphaR k - inp.e) * st.unit i ≤ (V i).val (chartSet st.T)
  T_hi : (V i).val (chartSet st.T) ≤ (alphaR k + inp.e) * st.unit i
  R_lo : (rhoR k inp.Γ - inp.e) * st.unit i ≤ (V i).val (chartSet st.R)
  R_hi : (V i).val (chartSet st.R) ≤ (rhoR k inp.Γ + inp.e) * st.unit i
  entrance : st.G.rowShortfall st.A st.M i + (V i).val (chartSet st.T) <
    3 * ((bigN k : ℝ) ^ 8)⁻¹ * (V i).val (chartSet st.L)
  lamL : lamR inp.rstar * ((V i).val (chartSet st.T) + (V i).val (chartSet st.L)) ≤ st.unit i
  driftT : |qMean (V i) inp.Q (chartSet st.T) - qMean (V i) inp.Q (chartSet inp.U)| ≤
    (st.rounds + 1 : ℕ) * DOf inp
  driftR : |qMean (V i) inp.Q (chartSet st.R) - qMean (V i) inp.Q (chartSet inp.U)| ≤
    (st.rounds + 1 : ℕ) * DOf inp
  lowR : lamR inp.rstar * (rhoR k inp.Γ / 2) ^ (st.rounds + 1) * (V i).val (chartSet inp.U) ≤
    (V i).val (chartSet st.R)
  closedW : ∀ l, (i, l) ∈ inp.G₀.edges → (i, l) ∉ st.G.edges →
    ∃ w, (i, w) ∈ inp.G₀.edges ∧ st.A i l + (1 + κOf inp) * bankVal V st i < st.A i w
  later_frozen : 1 ≤ st.rounds → ∀ f, inp.M₀.symm f ∉ inp.pos →
    st.A i f + (1 + κOf inp + 2 * inp.e) * bankVal V st i < st.A i (st.M i)
  later_bank : 1 ≤ st.rounds → bankVal V st i = st.unit i
  first_frozen : st.rounds = 0 → ∃ U : ℝ, 8 * st.unit i ≤ U ∧ 3 / 4 * U ≤ (V i).val (chartSet st.L) ∧
    ∀ f, inp.M₀.symm f ∉ inp.pos →
      st.A i f ≤ st.A i (st.M i) + ((bigN k : ℝ) ^ 8)⁻¹ * U + inp.e * st.unit i

/-- The invariant before a round. -/
structure InvB (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k) : Prop where
  common : Common V inp st
  valRsegs : ∀ i, st.valRsegs i = segVals (V i) st.R
  rows : ∀ i ∈ inp.pos, RowB V inp st i
  rounds_sq : st.rounds + 1 ≤ k ^ 2
  later_mixed : 1 ≤ st.rounds → AnyMixed inp st
  first_graph : st.rounds = 0 → st.G = inp.G₀

/-- Row facts after a round (the reserves `T, L` have been spent). -/
structure RowA (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k) (i : Fin k) : Prop where
  R_pos : 0 < (V i).val (chartSet st.R)
  regret : st.G.rowShortfall st.A st.M i ≤
    inp.e / (rhoR k inp.Γ - inp.e) * (V i).val (chartSet st.R)
  driftR : |qMean (V i) inp.Q (chartSet st.R) - qMean (V i) inp.Q (chartSet inp.U)| ≤
    st.rounds * DOf inp
  lowR : lamR inp.rstar * (rhoR k inp.Γ / 2) ^ st.rounds * (V i).val (chartSet inp.U) ≤
    (V i).val (chartSet st.R)
  closedW : ∀ l, (i, l) ∈ inp.G₀.edges → (i, l) ∉ st.G.edges →
    ∃ w, (i, w) ∈ inp.G₀.edges ∧ st.A i l + (1 + κOf inp) * (V i).val (chartSet st.R) < st.A i w
  frozen : ∀ f, inp.M₀.symm f ∉ inp.pos →
    st.A i f + (1 + κOf inp + 2 * inp.e) * (V i).val (chartSet st.R) < st.A i (st.M i)

/-- The invariant after a round. -/
structure InvA (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k) : Prop where
  common : Common V inp st
  valRsegs : ∀ i, st.valRsegs i = segVals (V i) st.R
  rows : ∀ i ∈ inp.pos, RowA V inp st i
  T_nil : st.T = []
  L_nil : st.L = []
  rounds_pos : 1 ≤ st.rounds
  rounds_sq : st.rounds ≤ k ^ 2

end Invariants

/-! ### 11.7 Preparing the reserves (lines 1599–1617) -/

section ReserveSteps

variable {k : ℕ}

lemma val_eq_sum_of_isPart {ι : Type*} [Fintype ι] (v : CakeValuation) {S : Set ℝ}
    {P : ι → Set ℝ} (hP : IsPart S P) (hm : ∀ j, MeasurableSet (P j)) :
    v.val S = ∑ j, v.val (P j) := by
  rw [← hP.2]
  exact measureReal_iUnion_fintype (fun j j' hne => hP.1 j j' hne) hm
    (fun j => measure_ne_top _ _)

/-- Destinations of the reserve family in the state's slots. -/
def resDest : Fin k ⊕ Fin 3 → Fin k ⊕ Fin 4
  | .inl l => .inl l
  | .inr j => .inr j.succ

lemma iUnion_resDest_inl {α : Type*} (Q : Fin k ⊕ Fin 3 → Set α) (l : Fin k) :
    (⋃ j, ⋃ (_ : resDest j = (Sum.inl l : Fin k ⊕ Fin 4)), Q j) = Q (.inl l) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases j with l' | j
    · simp only [resDest, Sum.inl.injEq] at hj; subst hj; exact hx
    · simp [resDest] at hj
  · intro hx; exact ⟨.inl l, rfl, hx⟩

lemma iUnion_resDest_zero {α : Type*} (Q : Fin k ⊕ Fin 3 → Set α) :
    (⋃ j, ⋃ (_ : resDest j = (Sum.inr 0 : Fin k ⊕ Fin 4)), Q j) = ∅ := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro j hj
  rcases j with l' | j
  · simp [resDest] at hj
  · simp only [resDest, Sum.inr.injEq] at hj; exact absurd hj (Fin.succ_ne_zero j)

lemma iUnion_resDest_succ {α : Type*} (Q : Fin k ⊕ Fin 3 → Set α) (j : Fin 3) :
    (⋃ j', ⋃ (_ : resDest j' = (Sum.inr j.succ : Fin k ⊕ Fin 4)), Q j') = Q (.inr j) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j', hj', hx⟩
    rcases j' with l' | j'
    · simp [resDest] at hj'
    · simp only [resDest, Sum.inr.injEq] at hj'
      rw [Fin.succ_inj] at hj'; subst hj'; exact hx
  · intro hx; exact ⟨.inr j, rfl, hx⟩

lemma withReserves_phys {inp : B3Input k} {st : B3St k}
    (hph : ChartPart (chartSet inp.U) (slots st)) (hT : st.T = []) (hL : st.L = [])
    {res : ResOut k} (hres : ChartPart (chartSet st.R) (resFam res)) (u : Fin k → ℝ) :
    ChartPart (chartSet inp.U) (slots (withReserves st res u)) := by
  have hdisjHR : ∀ l, Disjoint (chartSet (st.H l)) (chartSet st.R) := fun l =>
    hph.2.1 (.inl l) (.inr 2) (by simp)
  refine ⟨?_, ?_⟩
  · intro τ
    rcases τ with l | j
    · exact chartValid_append (hph.1 (.inl l)) (hres.1 (.inl l))
        ((hdisjHR l).mono_right ((hres.isPart).subset (.inl l)))
    · fin_cases j
      · exact hph.1 (.inr 0)
      · exact hres.1 (.inr 0)
      · exact hres.1 (.inr 1)
      · exact hres.1 (.inr 2)
  · have hQ : IsPart (⋃ σ, ⋃ (_ : σ = (Sum.inr 2 : Fin k ⊕ Fin 4)),
        (fun j => chartSet (slots st j)) σ) (fun j => chartSet (resFam res j)) := by
      have : (⋃ σ, ⋃ (_ : σ = (Sum.inr 2 : Fin k ⊕ Fin 4)),
          (fun j => chartSet (slots st j)) σ) = chartSet st.R := by
        ext x; simp [slots]
      rw [this]; exact hres.isPart
    have key := isPart_refine hph.isPart (fun σ => σ = (Sum.inr 2 : Fin k ⊕ Fin 4)) hQ resDest
      (fun j => chartSet (slots (withReserves st res u) j)) (fun τ => by
        rcases τ with l | j
        · rw [iUnion_resDest_inl (fun j => chartSet (resFam res j)) l]
          simp [slots, withReserves, chartSet_append, resFam]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · rw [iUnion_resDest_zero (fun j => chartSet (resFam res j))]
            simp [slots, withReserves]
          · rw [iUnion_resDest_succ (fun j => chartSet (resFam res j)) j']
            fin_cases j' <;> simp [slots, withReserves, resFam, hT, hL])
    exact ⟨key.1, key.2⟩

end ReserveSteps

/-! ### 11.8 The reserve steps establish the pre-round invariant (lines 1599–1617) -/

section ReserveInv

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}

lemma B3Hyp.k_pos (hyp : B3Hyp V inp) : 1 ≤ k := by have := hyp.k_ge; omega

lemma B3Hyp.lam_pos (hyp : B3Hyp V inp) : 0 < lamR inp.rstar := by
  unfold lamR; have := hyp.rstar_pos; positivity

lemma B3Hyp.lam_le (hyp : B3Hyp V inp) : lamR inp.rstar ≤ 1 / 8 := by
  unfold lamR; have := hyp.rstar_le; linarith

lemma B3Hyp.small_rates (hyp : B3Hyp V inp) :
    alphaR k + rhoR k inp.Γ + 3 * inp.e ≤ 1 / 10 := by
  have h1 := alphaR_le_inv_pow hyp.k_pos (a := 1) (by norm_num)
  have h2 := rhoR_le_alpha hyp.k_pos hyp.adm.Γ_pos hyp.adm.Γ_le_one
  have h3 := hyp.adm.e_lt_alpha_div
  have h4 : ((bigN k : ℝ) ^ 1)⁻¹ ≤ 1 / 1000 := by
    rw [pow_one, one_div]
    exact inv_anti₀ (by norm_num) (bigN_ge hyp.k_pos)
  linarith

lemma refund_le_one (hyp : B3Hyp V inp) (l : Fin k) {x : ℝ} (hx : x ∈ chartSet inp.U) :
    inp.refund l x ≤ 1 := by
  have h1 := hyp.residual x hx
  have h2 : inp.refund l x ≤ ∑ l', inp.refund l' x :=
    Finset.single_le_sum (f := fun l' => inp.refund l' x) (fun l' _ => (hyp.refund_ok l').2.2 x)
      (Finset.mem_univ l)
  have := hyp.rstar_pos
  linarith

lemma refund_integrableOn (hyp : B3Hyp V inp) (i l : Fin k) :
    IntegrableOn (inp.refund l) (chartSet inp.U) (V i).measure := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (hyp.refund_ok l).1.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_chartSet _) (fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((hyp.refund_ok l).2.2 x)]
  exact refund_le_one hyp l hx

/-- `U_i ≥ r_* v_i(U)`: the residual density is at least `r_*` (line 1605). -/
lemma residualVal_ge (hyp : B3Hyp V inp) (i : Fin k) :
    inp.rstar * (V i).val (chartSet inp.U) ≤ residualVal V inp i := by
  unfold residualVal
  have hsum : ∑ l, ∫ x in chartSet inp.U, inp.refund l x ∂(V i).measure =
      ∫ x in chartSet inp.U, ∑ l, inp.refund l x ∂(V i).measure :=
    (integral_finsetSum _ (fun l _ => refund_integrableOn hyp i l)).symm
  have hle : ∫ x in chartSet inp.U, ∑ l, inp.refund l x ∂(V i).measure ≤
      ∫ _x in chartSet inp.U, (1 - inp.rstar) ∂(V i).measure :=
    setIntegral_mono_on (integrable_finsetSum _ (fun l _ => refund_integrableOn hyp i l))
      (integrable_const _) (measurableSet_chartSet _)
      (fun x hx => by linarith [hyp.residual x hx])
  have hconst : ∫ _x in chartSet inp.U, (1 - inp.rstar) ∂(V i).measure =
      (V i).val (chartSet inp.U) * (1 - inp.rstar) := by
    rw [setIntegral_const, smul_eq_mul]; rfl
  rw [hsum]
  nlinarith

lemma prep_pre (hyp : B3Hyp V inp) : ResPre V (prepReq inp) := by
  have he := hyp.adm.e_lt_alpha_div
  have hα1 := alphaR_le_one hyp.k_pos
  have hρα := rhoR_le_alpha hyp.k_pos hyp.adm.Γ_pos hyp.adm.Γ_le_one
  refine ⟨hyp.U_valid, hyp.Q_stat, hyp.Q_step, hyp.adm.e_pos, by simp only [prepReq]; linarith,
    hyp.lam_pos, (alphaR_pos hyp.k_pos).le, (rhoR_pos hyp.k_pos hyp.adm.Γ_pos).le,
    hyp.refund_ok, hyp.refund_zero, ?_, fun i => (V i).val_nonneg _⟩
  intro x hx
  have h1 := hyp.residual x hx
  have h2 : lamR inp.rstar * (alphaR k + rhoR k inp.Γ) ≤ inp.rstar := by
    unfold lamR; have := hyp.rstar_pos; nlinarith
  simp only [prepReq]
  linarith

lemma isStepFn_zero : IsStepFn (fun _ : ℝ => (0 : ℝ)) := ⟨[], fun _ _ _ _ => rfl⟩

lemma later_pre (hyp : B3Hyp V inp) {st : B3St k} (hC : Common V inp st) :
    ResPre V (laterReq inp st) := by
  have he := hyp.adm.e_lt_alpha_div
  have hα1 := alphaR_le_one hyp.k_pos
  have hsm := hyp.small_rates
  refine ⟨hC.phys.1 (.inr 2), hyp.Q_stat, hyp.Q_step, hyp.adm.e_pos,
    by simp only [laterReq]; linarith, by simp [laterReq], (alphaR_pos hyp.k_pos).le,
    (rhoR_pos hyp.k_pos hyp.adm.Γ_pos).le,
    fun _ => ⟨measurable_const, isStepFn_zero, fun _ => le_rfl⟩, fun _ _ _ => rfl, ?_,
    fun i => (V i).val_nonneg _⟩
  intro x _
  simp only [laterReq, Finset.sum_const_zero, zero_add, one_mul]
  have := hyp.adm.e_pos
  linarith

/-- The initial state satisfies the bookkeeping invariant. -/
lemma init_common (hyp : B3Hyp V inp) : Common V inp (initSt inp) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    rcases τ with l | j
    · exact chartValid_nil
    · fin_cases j
      · exact chartValid_nil
      · exact chartValid_nil
      · exact hyp.U_valid
      · exact chartValid_nil
  · intro τ τ' hne
    rcases τ with l | j <;> rcases τ' with l' | j'
    · simp [slots, initSt]
    · simp [slots, initSt]
    · simp [slots, initSt]
    · fin_cases j <;> fin_cases j' <;> simp_all [slots, initSt]
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨τ, hx⟩
      rcases τ with l | j
      · simp [slots, initSt] at hx
      · fin_cases j <;> simp_all [slots, initSt]
    · intro hx
      exact ⟨.inr 2, by simpa [slots, initSt] using hx⟩
  · intro i l; simp [initSt]
  · intro i; simp [initSt]
  · intro i; simp [initSt, hyp.valU]
  · intro i; simp [initSt, qInt]
  · intro i; simp [initSt]
  · intro e he; exact he
  · exact hyp.M_open
  · intro i _; rfl
  · intro l; simp [initSt]
  · intro l; simp [initSt]
  · simp [initSt, chargePot, tcSt, tcOf]
  · intro l
    have := termPot_init_le (k := k) (L := Nat.log 2 k) rfl (st := tcSt inp (initSt inp) l)
      ((Finset.card_le_univ _).trans (by simp)) ((Finset.card_le_univ _).trans (by simp))
      rfl rfl
    simpa [initSt] using this
  · intro l _; rfl
  · simp [initSt]
  · simp [initSt]

/-- `withReserves` keeps the bookkeeping invariant. -/
lemma withReserves_common {segInc : ℕ} {st : B3St k} (hC : Common V inp st) (hT : st.T = [])
    (hL : st.L = []) {req : ResReq k} (hbank : req.bank = st.R) (hQ : req.Q = inp.Q)
    {res : ResOut k}
    (hpost : ResPost V segInc req res) (u : Fin k → ℝ) :
    Common V inp (withReserves st res u) := by
  have hpart : ChartPart (chartSet st.R) (resFam res) := hbank ▸ hpost.1
  have hdisjHR : ∀ l, Disjoint (chartSet (st.H l)) (chartSet st.R) := fun l =>
    hC.phys.2.1 (.inl l) (.inr 2) (by simp)
  have hqT : ∀ i, (withReserves st res u).qT i =
      qInt (V i) inp.Q (chartSet (withReserves st res u).T) := by
    intro i; rw [← hQ]; exact hpost.2.2.2.2.2.1 i
  refine ⟨withReserves_phys hC.phys hT hL hpart u, ?_, hpost.2.2.2.1, hpost.2.2.2.2.1,
    hqT, hC.valZ, hC.G_sub, hC.M_open, hC.M_fix, hC.qA_pos, hC.qB_pos,
    hC.charge, hC.term, hC.mixedCnt, hC.rounds_log, hC.edges⟩
  intro i l
  have hdj : Disjoint (chartSet (st.H l)) (chartSet (res.F l)) :=
    (hdisjHR l).mono_right (hpart.isPart.subset (.inl l))
  simp only [withReserves, chartSet_append]
  rw [hC.A_eq, hpost.2.2.1, (V i).val_union_disjoint hdj (measurableSet_chartSet _)]
  ring

/-- The values of the reserve family sum to the value of the bank. -/
lemma resFam_val_sum {S : Set ℝ} {res : ResOut k} (hpart : ChartPart S (resFam res))
    (v : CakeValuation) :
    v.val S = ∑ l, v.val (chartSet (res.F l)) + v.val (chartSet res.T) + v.val (chartSet res.R) +
      v.val (chartSet res.L) := by
  rw [val_eq_sum_of_isPart v hpart.isPart (fun j => measurableSet_chartSet _),
    Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [resFam]
  ring

/-- **The first reserves** (lines 1601–1617, 1633–1636): after paying the refunds and rounding
`T, R`, every positive row satisfies the pre-round invariant of round 1. -/
lemma prep_rowB {segInc : ℕ} (hyp : B3Hyp V inp) {res : ResOut k}
    (hpost : ResPost V segInc (prepReq inp) res) {i : Fin k} (hi : i ∈ inp.pos) :
    RowB V inp (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)) i := by
  have hk := hyp.k_pos
  have hUpos : 0 < (V i).val (chartSet inp.U) := (hyp.pos_iff i).mp hi
  obtain ⟨hF, hTm, hTq, hRm, hRq⟩ := hpost.2.2.2.2.2.2.2.2.2 i hUpos
  simp only [prepReq] at hF hTm hTq hRm hRq
  set s := lamR inp.rstar * (V i).val (chartSet inp.U) with hs_def
  have hs : 0 < s := mul_pos hyp.lam_pos hUpos
  have he0 := hyp.adm.e_pos.le
  have heρ := hyp.adm.e_lt_rho_div
  have heα := hyp.adm.e_lt_alpha_div
  have hρα := rhoR_le_alpha hk hyp.adm.Γ_pos hyp.adm.Γ_le_one
  have hρ := rhoR_pos hk hyp.adm.Γ_pos
  have hunit : (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)).unit i = s := by
    simp [withReserves, hs_def, hyp.valU]
  have hsum := resFam_val_sum hpost.1 (V i)
  simp only [prepReq] at hsum
  have hTnn := (V i).val_nonneg (chartSet res.T)
  have hRnn := (V i).val_nonneg (chartSet res.R)
  have hLnn := (V i).val_nonneg (chartSet res.L)
  have hFnn : 0 ≤ ∑ l, (V i).val (chartSet (res.F l)) :=
    Finset.sum_nonneg (fun l _ => (V i).val_nonneg _)
  -- refund errors
  set err : Fin k → ℝ := fun l => (V i).val (chartSet (res.F l)) -
    ∫ x in chartSet inp.U, inp.refund l x ∂(V i).measure with herr_def
  have herr : ∑ l, |err l| ≤ inp.e * s := hF
  have hA1 : ∀ l, (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)).A i l =
      idealTable V inp i l + err l := by
    intro l
    simp only [withReserves, initSt, idealTable, herr_def, hpost.2.2.1]
    ring
  have hdiff : ∀ l m, (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)).A i l -
      (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)).A i m ≤
      idealTable V inp i l - idealTable V inp i m + inp.e * s :=
    fun l m => diff_le_of_errors hA1 herr l m
  -- the residual value
  set Ui := residualVal V inp i with hUi_def
  have hU8 : 8 * s ≤ Ui := by
    have := residualVal_ge hyp i
    rw [hs_def]; unfold lamR; linarith
  have hsumF : ∑ l, (V i).val (chartSet (res.F l)) ≤ (V i).val (chartSet inp.U) - Ui + inp.e * s := by
    have h1 : ∑ l, (V i).val (chartSet (res.F l)) ≤
        ∑ l, ∫ x in chartSet inp.U, inp.refund l x ∂(V i).measure + ∑ l, |err l| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun l _ => by
        have := le_abs_self (err l); simp only [herr_def] at this ⊢; linarith)
    have h2 : ∑ l, ∫ x in chartSet inp.U, inp.refund l x ∂(V i).measure =
        (V i).val (chartSet inp.U) - Ui := by rw [hUi_def]; unfold residualVal; ring
    linarith
  have hTlo := (abs_le.mp hTm).1
  have hThi := (abs_le.mp hTm).2
  have hRlo := (abs_le.mp hRm).1
  have hRhi := (abs_le.mp hRm).2
  have hL34 : 3 / 4 * Ui ≤ (V i).val (chartSet res.L) :=
    round1_L_large (vU := (V i).val (chartSet inp.U))
      (sumF := ∑ l, (V i).val (chartSet (res.F l))) (vT := (V i).val (chartSet res.T))
      (vR := (V i).val (chartSet res.R)) (vL := (V i).val (chartSet res.L))
      (e := inp.e) (α := alphaR k) (ρ := rhoR k inp.Γ)
      hs hU8 (by linarith) hsumF (by linarith) (by linarith)
      (by have := hyp.small_rates; linarith)
  have hold : inp.G₀.rowShortfall
      (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)).A
      inp.M₀ i ≤ ((bigN k : ℝ) ^ 8)⁻¹ * Ui + inp.e * s := by
    have h1 := rowShortfall_le_add_of_diff inp.G₀ (idealTable V inp)
      (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)).A inp.M₀ i
      (mul_nonneg he0 hs.le) (fun l _ => hdiff l (inp.M₀ i))
    have h2 := hyp.entry i hi
    rw [← hUi_def] at h2
    linarith
  have hD : 2 * inp.e / (alphaR k - inp.e) ≤ DOf inp :=
    two_e_div_anti he0 (by linarith) hρα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hunit]; exact hs
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hunit]; simp only [withReserves]; linarith
  · simp only [withReserves]
    exact round1_entrance_regret hk he0 heα hs hU8 hL34 hold (by linarith)
  · rw [hunit]; simp only [withReserves]
    have : (V i).val (chartSet res.T) + (V i).val (chartSet res.L) ≤ (V i).val (chartSet inp.U) := by
      linarith
    have := mul_le_mul_of_nonneg_left this hyp.lam_pos.le
    linarith
  · simp only [withReserves, initSt, zero_add, Nat.cast_one, one_mul]
    have := (qMean_perturb hyp.Q_stat (V i) hs he0 (by linarith) hTm hTq).2
    exact this.trans hD
  · simp only [withReserves, initSt, zero_add, Nat.cast_one, one_mul]
    exact (qMean_perturb hyp.Q_stat (V i) hs he0 (by linarith) hRm hRq).2
  · simp only [withReserves, initSt, zero_add, pow_one]
    have : rhoR k inp.Γ / 2 * s ≤ (rhoR k inp.Γ - inp.e) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    rw [hs_def] at this hRlo
    nlinarith
  · intro l hl hl'; exact absurd hl hl'
  · intro h; simp [withReserves, initSt] at h
  · intro h; simp [withReserves, initSt] at h
  · intro _
    refine ⟨Ui, by rw [hunit]; exact hU8, by simpa [withReserves] using hL34, fun f hf => ?_⟩
    rw [hunit]
    have h1 := hdiff f (inp.M₀ i)
    have h2 := hyp.frozen_entry i hi f hf
    simp only [withReserves, initSt] at h1 ⊢
    linarith

lemma prep_invB {segInc : ℕ} (hyp : B3Hyp V inp) {res : ResOut k}
    (hpost : ResPost V segInc (prepReq inp) res) :
    InvB V inp (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i)) := by
  have hk := hyp.k_pos
  refine ⟨withReserves_common (init_common hyp) rfl rfl rfl rfl hpost _, hpost.2.2.2.2.2.2.2.1,
    fun i hi => prep_rowB hyp hpost hi, ?_, ?_, ?_⟩
  · simp only [withReserves, initSt, zero_add]
    have := k_sq_ge_one hk
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) ^ 2 from this)
  · intro h; simp [withReserves, initSt] at h
  · intro _; rfl

/-- With a mixed title, the open graph has an incidence beyond the matched ones. -/
lemma card_pos_add_one_le {st : B3St k} (hC : Common V inp st) (hmix : AnyMixed inp st) :
    inp.pos.card + 1 ≤ st.G.edges.card := by
  obtain ⟨l, ha, hb⟩ := hmix
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (readersOn st.G inp.pos inp.side l false).card
    from ha)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (readersOn st.G inp.pos inp.side l true).card
    from hb)
  simp only [readersOn, Finset.mem_filter] at hi hj
  have hij : i ≠ j := by intro h; subst h; rw [hi.2.1] at hj; exact absurd hj.2.1 (by simp)
  -- one of `i, j` does not hold `l`
  obtain ⟨x, hxpos, hxl, hxM⟩ : ∃ x, x ∈ inp.pos ∧ (x, l) ∈ st.G.edges ∧ st.M x ≠ l := by
    by_cases hMi : st.M i = l
    · refine ⟨j, hj.1, hj.2.2, fun hMj => hij (st.M.injective (hMi.trans hMj.symm))⟩
    · exact ⟨i, hi.1, hi.2.2, hMi⟩
  set matched := inp.pos.image (fun y => (y, st.M y)) with hmatched
  have hcard : matched.card = inp.pos.card :=
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  have hsub : insert (x, l) matched ⊆ st.G.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hxl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact hC.M_open y hy
  have hnot : (x, l) ∉ matched := by
    intro h
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    have h1 := (Prod.mk.inj hy).1
    have h2 := (Prod.mk.inj hy).2
    subst h1; exact hxM h2
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, hcard] at this
  exact this

lemma rounds_succ_le_sq (hyp : B3Hyp V inp) {st : B3St k} (hC : Common V inp st)
    (hmix : AnyMixed inp st) : st.rounds + 1 ≤ k ^ 2 := by
  have h1 := card_pos_add_one_le hC hmix
  have h2 := hC.edges
  have h3 : inp.G₀.edges.card ≤ k ^ 2 := by
    have := Finset.card_le_univ inp.G₀.edges
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    nlinarith
  have h4 : 1 ≤ inp.pos.card := Finset.card_pos.mpr hyp.pos_ne
  omega

/-- **A later reserve step** (lines 1606–1617, 1637–1638): from the invariant after a round with a
mixed title, rounding `T, R, L` from `R` establishes the pre-round invariant. -/
lemma later_rowB {segInc : ℕ} (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st)
    {res : ResOut k} (hpost : ResPost V segInc (laterReq inp st) res) {i : Fin k}
    (hi : i ∈ inp.pos) : RowB V inp (withReserves st res st.valR) i := by
  have hk := hyp.k_pos
  have hrow := hA.rows i hi
  have hRpos := hrow.R_pos
  obtain ⟨hF, hTm, hTq, hRm, hRq⟩ := hpost.2.2.2.2.2.2.2.2.2 i hRpos
  simp only [laterReq, one_mul] at hF hTm hTq hRm hRq
  set s := (V i).val (chartSet st.R) with hs_def
  have hs := hRpos
  have he0 := hyp.adm.e_pos.le
  have heρ := hyp.adm.e_lt_rho_div
  have heα := hyp.adm.e_lt_alpha_div
  have hρα := rhoR_le_alpha hk hyp.adm.Γ_pos hyp.adm.Γ_le_one
  have hρ := rhoR_pos hk hyp.adm.Γ_pos
  have hunit : (withReserves st res st.valR).unit i = s := by
    simp [withReserves, hA.common.valR i, hs_def]
  have hFnil : ∀ l, res.F l = [] := fun l => hpost.2.1 l (by simp [laterReq])
  have hsum := resFam_val_sum hpost.1 (V i)
  simp only [laterReq, hFnil, chartSet_nil, CakeValuation.val_empty, Finset.sum_const_zero,
    zero_add] at hsum
  have hAeq : ∀ l, (withReserves st res st.valR).A i l = st.A i l := by
    intro l; simp [withReserves, hpost.2.2.1, hFnil]
  have hAeq' : (withReserves st res st.valR).A = st.A := by
    funext i' l; simp [withReserves, hpost.2.2.1, hFnil]
  have hbank : chartSet res.T ∪ chartSet res.R ∪ chartSet res.L = chartSet st.R := by
    have := hpost.1.2.2
    simp only [laterReq] at this
    rw [← this]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨.inr 0, h⟩
      · exact ⟨.inr 1, h⟩
      · exact ⟨.inr 2, h⟩
    · rintro ⟨j, hj⟩
      rcases j with l | j
      · simp [resFam, hFnil] at hj
      · fin_cases j
        · exact Or.inl (Or.inl hj)
        · exact Or.inl (Or.inr hj)
        · exact Or.inr hj
  have hbankVal : bankVal V (withReserves st res st.valR) i = s := by
    simp only [bankVal, withReserves, hbank, hs_def]
  have hTlo := (abs_le.mp hTm).1
  have hThi := (abs_le.mp hTm).2
  have hRlo := (abs_le.mp hRm).1
  have hRhi := (abs_le.mp hRm).2
  have hTnn := (V i).val_nonneg (chartSet res.T)
  have hLnn := (V i).val_nonneg (chartSet res.L)
  have hRnn := (V i).val_nonneg (chartSet res.R)
  rw [← hs_def] at hsum
  have hD : 2 * inp.e / (alphaR k - inp.e) ≤ DOf inp := two_e_div_anti he0 (by linarith) hρα
  have hregret : st.G.rowShortfall st.A st.M i < ((bigN k : ℝ) ^ 12)⁻¹ * s := by
    have := hyp.adm.e_div_lt_N12
    calc _ ≤ inp.e / (rhoR k inp.Γ - inp.e) * s := hrow.regret
      _ < ((bigN k : ℝ) ^ 12)⁻¹ * s := mul_lt_mul_of_pos_right this hs
  have hL9 : 9 / 10 * s ≤ (V i).val (chartSet res.L) :=
    later_L_large (vT := (V i).val (chartSet res.T)) (vR := (V i).val (chartSet res.R))
      (vL := (V i).val (chartSet res.L)) (e := inp.e) (α := alphaR k) (ρ := rhoR k inp.Γ)
      hs (by linarith) (by linarith) (by linarith)
      (by have := hyp.small_rates; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hunit]; exact hs
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hunit]; simp only [withReserves]; linarith
  · rw [hAeq']
    simp only [withReserves]
    exact later_entrance_regret hk he0 heα hs hregret (by linarith) hL9
  · rw [hunit]; simp only [withReserves]
    have : (V i).val (chartSet res.T) + (V i).val (chartSet res.L) ≤ s := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hyp.lam_pos.le
    have h3 := hyp.lam_le
    nlinarith
  · simp only [withReserves]
    have h1 := (qMean_perturb hyp.Q_stat (V i) hs he0 (by linarith) hTm hTq).2
    have h2 := hrow.driftR
    have h3 : |qMean (V i) inp.Q (chartSet res.T) - qMean (V i) inp.Q (chartSet inp.U)| ≤
        |qMean (V i) inp.Q (chartSet res.T) - qMean (V i) inp.Q (chartSet st.R)| +
        |qMean (V i) inp.Q (chartSet st.R) - qMean (V i) inp.Q (chartSet inp.U)| :=
      abs_sub_le _ _ _
    push_cast
    linarith
  · simp only [withReserves]
    have h1 := (qMean_perturb hyp.Q_stat (V i) hs he0 (by linarith) hRm hRq).2
    have h2 := hrow.driftR
    have h3 : |qMean (V i) inp.Q (chartSet res.R) - qMean (V i) inp.Q (chartSet inp.U)| ≤
        |qMean (V i) inp.Q (chartSet res.R) - qMean (V i) inp.Q (chartSet st.R)| +
        |qMean (V i) inp.Q (chartSet st.R) - qMean (V i) inp.Q (chartSet inp.U)| :=
      abs_sub_le _ _ _
    push_cast
    unfold DOf at h2 ⊢
    linarith
  · simp only [withReserves]
    have h1 := hrow.lowR
    have h2 : rhoR k inp.Γ / 2 * s ≤ (V i).val (chartSet res.R) := by
      have : rhoR k inp.Γ / 2 * s ≤ (rhoR k inp.Γ - inp.e) * s :=
        mul_le_mul_of_nonneg_right (by linarith) hs.le
      linarith
    have h3 : 0 ≤ rhoR k inp.Γ / 2 := by linarith
    calc lamR inp.rstar * (rhoR k inp.Γ / 2) ^ (st.rounds + 1) * (V i).val (chartSet inp.U) =
        rhoR k inp.Γ / 2 * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ st.rounds *
          (V i).val (chartSet inp.U)) := by ring
      _ ≤ rhoR k inp.Γ / 2 * s := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ _ := h2
  · intro l hl hl'
    obtain ⟨w, hw, hlt⟩ := hrow.closedW l hl hl'
    refine ⟨w, hw, ?_⟩
    rw [hAeq, hAeq, hbankVal]; exact hlt
  · intro _ f hf
    have h1 := hrow.frozen f hf
    have h2 : (withReserves st res st.valR).A i ((withReserves st res st.valR).M i) =
        st.A i (st.M i) := hAeq (st.M i)
    rw [hAeq f, h2, hbankVal]
    exact h1
  · intro _; rw [hbankVal, hunit]
  · intro h; simp only [withReserves] at h; have := hA.rounds_pos; omega

lemma later_invB {segInc : ℕ} (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st)
    (hmix : AnyMixed inp st) {res : ResOut k} (hpost : ResPost V segInc (laterReq inp st) res) :
    InvB V inp (withReserves st res st.valR) := by
  refine ⟨withReserves_common hA.common hA.T_nil hA.L_nil rfl rfl hpost _, hpost.2.2.2.2.2.2.2.1,
    fun i hi => later_rowB hyp hA hpost hi, ?_, fun _ => hmix, ?_⟩
  · show st.rounds + 1 ≤ k ^ 2
    exact rounds_succ_le_sq hyp hA.common hmix
  · intro h; simp only [withReserves] at h; have := hA.rounds_pos; omega

end ReserveInv

/-! ### 11.9 One round (lines 1618–1650) -/

section RoundStep

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}

/-- The options are absent when no title is mixed and satisfy Lemma A.5 otherwise. -/
def OptOK (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k)
    (oo : OptOut k (optReqOf inp st).M) : Prop :=
  ((optReqOf inp st).M = 0 → oo = emptyOpt _) ∧
    ((optReqOf inp st).M ≠ 0 → OptPost V (optReqOf inp st) oo)

/-- The chart divided into option arms (empty without options). -/
noncomputable def Topt (inp : B3Input k) (st : B3St k) : Chart :=
  if (optReqOf inp st).M = 0 then [] else st.T

lemma rpow_neg_logb {x : ℝ} (hk : 2 ≤ k) (hx : 0 < x) :
    (k : ℝ) ^ (-(Real.log (1 / x) / Real.log k)) = x := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log k := Real.log_pos hk1
  rw [Real.rpow_def_of_pos (by linarith)]
  have : Real.log k * -(Real.log (1 / x) / Real.log k) = Real.log x := by
    rw [one_div, Real.log_inv]; field_simp
  rw [this, Real.exp_log hx]

lemma B3Hyp.e_lam_lt_one (hyp : B3Hyp V inp) : inp.e * lamR inp.rstar < 1 := by
  have h1 := hyp.adm.e_lt_alpha_div
  have h2 := alphaR_le_one hyp.k_pos
  have h3 := hyp.lam_le
  have h4 := hyp.lam_pos
  have h5 := hyp.adm.e_pos
  nlinarith

lemma kpow_bL (hyp : B3Hyp V inp) : (k : ℝ) ^ (-bL inp) = inp.e * lamR inp.rstar := by
  unfold bL
  exact rpow_neg_logb hyp.k_ge (mul_pos hyp.adm.e_pos hyp.lam_pos)

lemma bL_pos (hyp : B3Hyp V inp) : 0 < bL inp := by
  unfold bL
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hyp.k_ge
  apply div_pos _ (Real.log_pos hk1)
  apply Real.log_pos
  rw [one_div]
  exact one_lt_inv₀ (mul_pos hyp.adm.e_pos hyp.lam_pos) |>.mpr hyp.e_lam_lt_one

lemma symm_mem_pos_iff {st : B3St k} (hC : Common V inp st) (l : Fin k) :
    st.M.symm l ∈ inp.pos ↔ inp.M₀.symm l ∈ inp.pos := by
  constructor
  · intro h
    by_contra h'
    have h1 := hC.M_fix (inp.M₀.symm l) h'
    rw [Equiv.apply_symm_apply] at h1
    have : st.M.symm l = inp.M₀.symm l := (Equiv.symm_apply_eq _).mpr h1.symm
    exact h' (this ▸ h)
  · intro h
    by_contra h'
    have h1 := hC.M_fix (st.M.symm l) h'
    rw [Equiv.apply_symm_apply] at h1
    have : inp.M₀.symm l = st.M.symm l := (Equiv.symm_apply_eq _).mpr h1
    exact h' (this ▸ h)

lemma edge_pos (hyp : B3Hyp V inp) {st : B3St k} (hC : Common V inp st) {i l : Fin k}
    (h : (i, l) ∈ st.G.edges) : i ∈ inp.pos ∧ st.M.symm l ∈ inp.pos := by
  have := hyp.G_pos _ (hC.G_sub h)
  exact ⟨this.1, (symm_mem_pos_iff hC l).mpr this.2⟩

lemma optStep_specQ (O : Oracles k) {costRes : ℕ → ℕ} {cOpt : ℕ} {costB1 : ℝ → ℕ} {segInc : ℕ}
    (hO : OracleSpecs O costRes cOpt costB1 segInc) (hyp : B3Hyp V inp) {st : B3St k}
    (hB : InvB V inp st) (u : ℕ) :
    SpecQ V (fun oo u' => OptOK V inp st oo ∧ u' ≤ u + cOpt * k * ((optReqOf inp st).M + 1)) u
      (optStep O inp st) := by
  unfold optStep
  split_ifs with hM
  · exact .pure ⟨⟨fun _ => rfl, fun h => absurd hM h⟩, Nat.le_add_right _ _⟩
  · have hpre : OptPre (optReqOf inp st) := by
      refine ⟨hB.common.phys.1 (.inr 1), hyp.Q_stat, hyp.Q_step, Nat.one_le_iff_ne_zero.mpr hM,
        fun r => ?_, fun r => ?_⟩
      · have hmem := List.get_mem (trsOf inp st) r
        have hrd := allTriples_readers hmem
        simp only [readersOn, Finset.mem_filter] at hrd
        simp only [optReqOf]
        rw [hB.common.qT, hB.common.valT, hB.common.qT, hB.common.valT]
        have h1 := qMean_nonneg hyp.Q_stat (V ((trsOf inp st).get r).2.1) (chartSet st.T)
        have h2 := qMean_le_one hyp.Q_stat (V ((trsOf inp st).get r).2.1) (chartSet st.T)
        have h3 := qMean_nonneg hyp.Q_stat (V ((trsOf inp st).get r).2.2) (chartSet st.T)
        have h4 := qMean_le_one hyp.Q_stat (V ((trsOf inp st).get r).2.2) (chartSet st.T)
        unfold qMean at h1 h2 h3 h4
        constructor <;> linarith
      · have hmem := List.get_mem (trsOf inp st) r
        have hrd := allTriples_readers hmem
        simp only [readersOn, Finset.mem_filter] at hrd
        have hh := hR_pos hyp.k_pos hyp.adm.Γ_pos
        simp only [optReqOf]
        exact ⟨by have := (hB.rows _ hrd.1.1).unit_pos; positivity,
          by have := (hB.rows _ hrd.2.1).unit_pos; positivity⟩
    exact ((SpecQ.of_spec (hO.opt V _ hpre) u).mono fun oo u' h =>
      ⟨⟨fun h' => absurd h' hM, fun _ => h.1⟩, h.2⟩)

/-- The arms partition the option chart. -/
lemma opt_part {st : B3St k} {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) : ChartPart (chartSet (Topt inp st)) (armFam oo) := by
  by_cases hM : (optReqOf inp st).M = 0
  · have hoo := hopt.1 hM
    have hempty : ∀ j : Fin (optReqOf inp st).M × Bool, False := fun j => by
      have := j.1.isLt; omega
    refine ⟨fun j => (hempty j).elim, fun j => (hempty j).elim, ?_⟩
    unfold Topt; simp only [hM, ↓reduceIte]
    ext x; simp only [mem_iUnion, chartSet_nil, mem_empty_iff_false, iff_false, not_exists]
    exact fun j => (hempty j).elim
  · have := (hopt.2 hM).1
    unfold Topt; simp only [hM, ↓reduceIte]; exact this

lemma opt_valP {st : B3St k} {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo)
    (r : Fin (optReqOf inp st).M) (i : Fin k) :
    oo.valP r i = (V i).val (chartSet (oo.armP r)) := by
  by_cases hM : (optReqOf inp st).M = 0
  · have := r.isLt; omega
  · exact (hopt.2 hM).2.1 r i

lemma opt_valM {st : B3St k} {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo)
    (r : Fin (optReqOf inp st).M) (i : Fin k) :
    oo.valM r i = (V i).val (chartSet (oo.armM r)) := by
  by_cases hM : (optReqOf inp st).M = 0
  · have := r.isLt; omega
  · exact (hopt.2 hM).2.2.1 r i

/-- The arms' values in a row sum to the value of the option chart. -/
lemma opt_sum {st : B3St k} {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) (i : Fin k) :
    ∑ r, (oo.valP r i + oo.valM r i) = (V i).val (chartSet (Topt inp st)) := by
  rw [val_eq_sum_of_isPart (V i) (opt_part hopt).isPart (fun j => measurableSet_chartSet _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Fintype.sum_bool, opt_valP hopt, opt_valM hopt]
  simp [armFam]

lemma topt_union_bank {st : B3St k} (oo : OptOut k (optReqOf inp st).M) :
    chartSet (Topt inp st) ∪ chartSet (b1ReqOf inp st oo).bank = chartSet st.T ∪ chartSet st.L := by
  unfold Topt
  simp only [b1ReqOf]
  split_ifs
  · rw [chartSet_append]; simp [union_comm]
  · exact rfl

lemma topt_disjoint_bank {st : B3St k} (hC : Common V inp st)
    (oo : OptOut k (optReqOf inp st).M) :
    Disjoint (chartSet (Topt inp st)) (chartSet (b1ReqOf inp st oo).bank) := by
  unfold Topt
  simp only [b1ReqOf]
  split_ifs
  · simp
  · exact hC.phys.2.1 (.inr 1) (.inr 3) (by simp)

lemma bank_valid {st : B3St k} (hC : Common V inp st) (oo : OptOut k (optReqOf inp st).M) :
    ChartValid (b1ReqOf inp st oo).bank := by
  simp only [b1ReqOf]
  split_ifs
  · exact chartValid_append (hC.phys.1 (.inr 3)) (hC.phys.1 (.inr 1))
      (hC.phys.2.1 (.inr 3) (.inr 1) (by simp))
  · exact hC.phys.1 (.inr 3)

lemma val_T_L {st : B3St k} (hC : Common V inp st) (i : Fin k) :
    (V i).val (chartSet st.T ∪ chartSet st.L) = (V i).val (chartSet st.T) + (V i).val (chartSet st.L) :=
  (V i).val_union_disjoint (hC.phys.2.1 (.inr 1) (.inr 3) (by simp)) (measurableSet_chartSet _)

lemma val_topt_bank {st : B3St k} (hC : Common V inp st) (oo : OptOut k (optReqOf inp st).M)
    (i : Fin k) :
    (V i).val (chartSet (Topt inp st)) + (V i).val (chartSet (b1ReqOf inp st oo).bank) =
      (V i).val (chartSet st.T) + (V i).val (chartSet st.L) := by
  rw [← (V i).val_union_disjoint (topt_disjoint_bank hC oo) (measurableSet_chartSet _),
    topt_union_bank, val_T_L hC]

lemma val_L_le_bank {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (i : Fin k) :
    (V i).val (chartSet st.L) ≤ (V i).val (chartSet (b1ReqOf inp st oo).bank) := by
  simp only [b1ReqOf]
  split_ifs
  · exact (V i).val_mono (by rw [chartSet_append]; exact subset_union_left)
  · exact le_rfl

lemma val_topt_le {st : B3St k} (i : Fin k) :
    (V i).val (chartSet (Topt inp st)) ≤ (V i).val (chartSet st.T) := by
  unfold Topt; split_ifs
  · simp; exact (V i).val_nonneg _
  · exact le_rfl

lemma B3Hyp.bigN_eq_pow (k : ℕ) : ((1000 * (k : ℝ)) ^ 8)⁻¹ = ((bigN k : ℝ) ^ 8)⁻¹ := by
  rw [bigN_eq]

/-- The posted regret is below `3 N^{-8} v_i(bank)`. -/
lemma posted_regret {st : B3St k} (hB : InvB V inp st) {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) {i : Fin k} (hi : i ∈ inp.pos) :
    st.G.rowShortfall (postedScore st.A (ttlOf inp st) oo.valP oo.valM) st.M i <
      3 * ((bigN k : ℝ) ^ 8)⁻¹ * (V i).val (chartSet (b1ReqOf inp st oo).bank) := by
  have hrow := hB.rows i hi
  have hP : ∀ r, 0 ≤ oo.valP r i := fun r => by rw [opt_valP hopt]; exact (V i).val_nonneg _
  have hM : ∀ r, 0 ≤ oo.valM r i := fun r => by rw [opt_valM hopt]; exact (V i).val_nonneg _
  have h1 := rowShortfall_postedScore_le st.G st.A (ttlOf inp st) st.M i hP hM
    (le_of_eq (opt_sum hopt i))
  have h2 := val_topt_le (V := V) (inp := inp) (st := st) i
  have h3 := hrow.entrance
  have h4 := val_L_le_bank (V := V) oo i
  have h5 : 0 ≤ ((bigN k : ℝ) ^ 8)⁻¹ :=
    (inv_pow_bigN_pos (k := k) (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') 8).le
  have h6 : 3 * ((bigN k : ℝ) ^ 8)⁻¹ * (V i).val (chartSet st.L) ≤
      3 * ((bigN k : ℝ) ^ 8)⁻¹ * (V i).val (chartSet (b1ReqOf inp st oo).bank) := by gcongr
  linarith

lemma b1_pre (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st)
    {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo) :
    B1Pre V (b1ReqOf inp st oo) := by
  refine ⟨hyp.k_ge, bL_pos hyp, bank_valid hB.common oo, hyp.pos_ne, fun i hi => ?_,
    hB.common.M_open, fun i _ l hl => (edge_pos hyp hB.common hl).2, fun i hi => ?_⟩
  · have h1 := posted_regret hB hopt hi
    have h2 : 0 ≤ st.G.rowShortfall (postedScore st.A (ttlOf inp st) oo.valP oo.valM) st.M i :=
      st.G.rowShortfall_nonneg_of_mem _ (hB.common.M_open i hi)
    have h3 : 0 < 3 * ((bigN k : ℝ) ^ 8)⁻¹ := by
      have := inv_pow_bigN_pos hyp.k_pos 8; positivity
    by_contra hneg
    have : (V i).val (chartSet (b1ReqOf inp st oo).bank) ≤ 0 := not_lt.mp hneg
    nlinarith
  · simp only [b1ReqOf]
    rw [B3Hyp.bigN_eq_pow]
    exact (posted_regret hB hopt hi).le

end RoundStep

/-! ### 11.10 The round's bookkeeping -/

section RoundCommon

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}

/-- **The two readers of every triple strictly prefer opposite arms by more than `h s`**
(lines 1624–1632): their `Q`-means on `T` are more than `Γ/2` apart, so the unrounded preferences
are at least `(α - e) Γ s / (4M)`, and rounding to accuracy `h s / 4` keeps more than `h s`. -/
lemma round_prefs (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st)
    {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo)
    (r : Fin (optReqOf inp st).M) :
    hR k inp.Γ * st.unit ((optReqOf inp st).rdP r) <
        oo.valP r ((optReqOf inp st).rdP r) - oo.valM r ((optReqOf inp st).rdP r) ∧
      hR k inp.Γ * st.unit ((optReqOf inp st).rdM r) <
        oo.valM r ((optReqOf inp st).rdM r) - oo.valP r ((optReqOf inp st).rdM r) := by
  have hk := hyp.k_pos
  have hM : (optReqOf inp st).M ≠ 0 := by have := r.isLt; omega
  have hM1 : 1 ≤ (optReqOf inp st).M := Nat.one_le_iff_ne_zero.mpr hM
  have hMk : (optReqOf inp st).M ≤ k ^ 2 := length_allTriples_le _ _ _ _ _
  have hpost := hopt.2 hM
  have hmem := List.get_mem (trsOf inp st) r
  have hrd := allTriples_readers hmem
  simp only [readersOn, Finset.mem_filter] at hrd
  set im := (optReqOf inp st).rdM r with him
  set ip := (optReqOf inp st).rdP r with hip
  have him' : im = ((trsOf inp st).get r).2.1 := rfl
  have hip' : ip = ((trsOf inp st).get r).2.2 := rfl
  have hm_pos : im ∈ inp.pos := him' ▸ hrd.1.1
  have hp_pos : ip ∈ inp.pos := hip' ▸ hrd.2.1
  have hm_side : inp.side im = false := him' ▸ hrd.1.2.1
  have hp_side : inp.side ip = true := hip' ▸ hrd.2.2.1
  have rm := hB.rows im hm_pos
  have rp := hB.rows ip hp_pos
  have he0 := hyp.adm.e_pos.le
  have heα := hyp.adm.e_lt_alpha_div
  have hΓ := hyp.adm.Γ_pos
  -- positivity of `T` in both rows
  have hα := alphaR_pos hk
  have hTm : 0 < (V im).val (chartSet st.T) := by
    have := rm.T_lo; have := rm.unit_pos
    have : 0 < (alphaR k - inp.e) * st.unit im := mul_pos (by linarith) rm.unit_pos
    linarith
  have hTp : 0 < (V ip).val (chartSet st.T) := by
    have := rp.T_lo
    have : 0 < (alphaR k - inp.e) * st.unit ip := mul_pos (by linarith) rp.unit_pos
    linarith
  -- the means and their gap
  set qm := qMean (V im) inp.Q (chartSet st.T) with hqm
  set qp := qMean (V ip) inp.Q (chartSet st.T) with hqp
  have hmid : (optReqOf inp st).mid r = (qm + qp) / 2 := by
    show (st.qT ((trsOf inp st).get r).2.1 / st.valT ((trsOf inp st).get r).2.1 +
      st.qT ((trsOf inp st).get r).2.2 / st.valT ((trsOf inp st).get r).2.2) / 2 = _
    rw [← him', ← hip', hB.common.qT, hB.common.valT, hB.common.qT, hB.common.valT]
    rfl
  have hgap : inp.Γ / 2 ≤ qp - qm := by
    obtain ⟨_, hbud⟩ := drift_budget hΓ hyp.adm.Γ_le_one (rhoR_pos hk hΓ) he0 hyp.adm.e_le_spec
    have hrs : ((st.rounds + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hB.rounds_sq
    have hD0 : 0 ≤ DOf inp := by
      unfold DOf; have := hyp.adm.e_lt_rho; exact div_nonneg (by linarith) (by linarith)
    have hsmall : ((st.rounds + 1 : ℕ) : ℝ) * DOf inp < inp.Γ / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrs hD0) hbud
    have := gap_of_close (hyp.gap im hm_pos ip hp_pos hm_side hp_side)
      (lt_of_le_of_lt rm.driftT hsmall) (lt_of_le_of_lt rp.driftT hsmall)
    linarith
  -- accuracies
  have hacc_p : |(V ip).val (chartSet (oo.armP r)) - ∫ x in chartSet st.T,
        ratePlus (optReqOf inp st).M inp.Q ((qm + qp) / 2) x ∂(V ip).measure| ≤
        hR k inp.Γ * st.unit ip / 4 ∧
      |(V ip).val (chartSet (oo.armM r)) - ∫ x in chartSet st.T,
        rateMinus (optReqOf inp st).M inp.Q ((qm + qp) / 2) x ∂(V ip).measure| ≤
        hR k inp.Γ * st.unit ip / 4 := by
    have h := hpost.2.2.2 r ip (by simp [hip])
    rw [hmid] at h
    exact h
  have hacc_m : |(V im).val (chartSet (oo.armP r)) - ∫ x in chartSet st.T,
        ratePlus (optReqOf inp st).M inp.Q ((qm + qp) / 2) x ∂(V im).measure| ≤
        hR k inp.Γ * st.unit im / 4 ∧
      |(V im).val (chartSet (oo.armM r)) - ∫ x in chartSet st.T,
        rateMinus (optReqOf inp st).M inp.Q ((qm + qp) / 2) x ∂(V im).measure| ≤
        hR k inp.Γ * st.unit im / 4 := by
    have h := hpost.2.2.2 r im (by simp [him])
    rw [hmid] at h
    exact h
  have hvalP : ∀ j, oo.valP r j = (V j).val (chartSet (oo.armP r)) := fun j => opt_valP hopt r j
  have hvalM : ∀ j, oo.valM r j = (V j).val (chartSet (oo.armM r)) := fun j => opt_valM hopt r j
  constructor
  · -- the `+` reader
    obtain ⟨_, hpref⟩ := plus_reader_prefers hyp.Q_stat hM1 (V ip) hTp (qm := qm) rfl hgap
    have hu := pref_units hM1 hΓ rp.T_lo hpref
    obtain ⟨h1, h2⟩ := rounded_pref_margin hk hM1 hMk hΓ he0 heα rp.unit_pos hu
      hacc_p.1 hacc_p.2
    rw [hvalP, hvalM]
    linarith
  · -- the `-` reader
    obtain ⟨_, hpref⟩ := minus_reader_prefers hyp.Q_stat hM1 (V im) hTm (qp := qp) rfl hgap
    have hu := pref_units hM1 hΓ rm.T_lo hpref
    obtain ⟨h1, h2⟩ := rounded_pref_margin hk hM1 hMk hΓ he0 heα rm.unit_pos hu
      hacc_m.2 hacc_m.1
    rw [hvalP, hvalM]
    linarith

end RoundCommon

/-! ### 11.11 Physical and combinatorial bookkeeping of a round -/

section RoundPhys

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}

/-- Destinations of the arms and grants of a round: a chosen arm goes to its title, an unchosen arm
to `Z`, and each grant to its title. -/
noncomputable def roundDest (inp : B3Input k) (st : B3St k) (oo : OptOut k (optReqOf inp st).M)
    (out : B1Out k) : (Fin (optReqOf inp st).M × Bool) ⊕ Fin k → Fin k ⊕ Fin 4
  | .inl j => if j.2 = decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM j.1) then
      .inl (ttlOf inp st j.1) else .inr 0
  | .inr l => .inl l

/-- The pieces of a round: arms and grants. -/
noncomputable def roundQ {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) :
    (Fin (optReqOf inp st).M × Bool) ⊕ Fin k → Set ℝ :=
  Sum.elim (fun j => chartSet (armFam oo j)) (fun l => chartSet (out.grant l))

lemma armFam_chosen {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (r : Fin (optReqOf inp st).M) :
    armFam oo (r, decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r)) =
      chosenChart inp st oo out r := by
  unfold armFam chosenChart; by_cases h : choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r <;>
    simp [h]

lemma armFam_unchosen {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (r : Fin (optReqOf inp st).M) :
    armFam oo (r, !decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r)) =
      unchosenChart inp st oo out r := by
  unfold armFam unchosenChart; by_cases h : choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r <;>
    simp [h]

lemma chartSet_chosenFlat {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (l : Fin k) :
    chartSet (((List.finRange (optReqOf inp st).M).filter (fun r => ttlOf inp st r = l)).flatMap
      (chosenChart inp st oo out)) =
      ⋃ r, ⋃ (_ : ttlOf inp st r = l), chartSet (chosenChart inp st oo out r) := by
  rw [chartSet_flatMap]
  ext x; simp

lemma chartSet_unchosenFlat {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) :
    chartSet ((List.finRange (optReqOf inp st).M).flatMap (unchosenChart inp st oo out)) =
      ⋃ r, chartSet (unchosenChart inp st oo out r) := by
  rw [chartSet_flatMap]
  ext x; simp

lemma iUnion_roundDest_inl {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (l : Fin k) :
    (⋃ j, ⋃ (_ : roundDest inp st oo out j = .inl l), roundQ oo out j) =
      (⋃ r, ⋃ (_ : ttlOf inp st r = l), chartSet (chosenChart inp st oo out r)) ∪
        chartSet (out.grant l) := by
  ext x
  simp only [mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases j with ⟨r, b⟩ | l'
    · simp only [roundDest] at hj
      split_ifs at hj with hb
      simp only [Sum.inl.injEq] at hj
      refine Or.inl ⟨r, hj, ?_⟩
      rw [← armFam_chosen oo out r, ← hb]; exact hx
    · simp only [roundDest, Sum.inl.injEq] at hj
      subst hj; exact Or.inr hx
  · rintro (⟨r, hr, hx⟩ | hx)
    · refine ⟨.inl (r, decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r)),
        by simp [roundDest, hr], ?_⟩
      show x ∈ chartSet (armFam oo _)
      rw [armFam_chosen]; exact hx
    · exact ⟨.inr l, rfl, hx⟩

lemma iUnion_roundDest_zero {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) :
    (⋃ j, ⋃ (_ : roundDest inp st oo out j = .inr 0), roundQ oo out j) =
      ⋃ r, chartSet (unchosenChart inp st oo out r) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases j with ⟨r, b⟩ | l'
    · simp only [roundDest] at hj
      split_ifs at hj with hb
      refine ⟨r, ?_⟩
      have hb' : b = !decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r) := by
        cases b <;> cases h : decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r) <;>
          simp_all
      rw [← armFam_unchosen oo out r, ← hb']; exact hx
    · simp [roundDest] at hj
  · rintro ⟨r, hx⟩
    refine ⟨.inl (r, !decide (choosesPlus out.M' (ttlOf inp st) oo.valP oo.valM r)),
      by simp [roundDest], ?_⟩
    show x ∈ chartSet (armFam oo _)
    rw [armFam_unchosen]; exact hx

lemma iUnion_roundDest_succ {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (j : Fin 3) :
    (⋃ j', ⋃ (_ : roundDest inp st oo out j' = .inr j.succ), roundQ oo out j') = ∅ := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro j' hj'
  rcases j' with ⟨r, b⟩ | l'
  · simp only [roundDest] at hj'
    split_ifs at hj' with hb
    simp only [Sum.inr.injEq] at hj'; exact absurd hj'.symm (Fin.succ_ne_zero j)
  · simp [roundDest] at hj'

lemma afterRound_phys {st : B3St k} (hC : Common V inp st) {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) {out : B1Out k} (hb1 : B1Post V (b1ReqOf inp st oo) out) :
    ChartPart (chartSet inp.U) (slots (afterRound inp st oo out)) := by
  have hpo := opt_part hopt
  have hgr := hb1.1
  have hTsub : chartSet (Topt inp st) ⊆ chartSet st.T := by
    unfold Topt; split_ifs
    · simp
    · exact subset_rfl
  have hbank : chartSet (b1ReqOf inp st oo).bank ⊆ chartSet st.T ∪ chartSet st.L := by
    rw [← topt_union_bank oo]; exact subset_union_right
  have hchosen_sub : ∀ r, chartSet (chosenChart inp st oo out r) ⊆ chartSet (Topt inp st) :=
    fun r => by rw [← armFam_chosen]; exact hpo.isPart.subset _
  have hunchosen_sub : ∀ r, chartSet (unchosenChart inp st oo out r) ⊆ chartSet (Topt inp st) :=
    fun r => by rw [← armFam_unchosen]; exact hpo.isPart.subset _
  have hchosen_valid : ∀ r, ChartValid (chosenChart inp st oo out r) :=
    fun r => by rw [← armFam_chosen]; exact hpo.1 _
  have hunchosen_valid : ∀ r, ChartValid (unchosenChart inp st oo out r) :=
    fun r => by rw [← armFam_unchosen]; exact hpo.1 _
  have hchosen_disj : ∀ r r', r ≠ r' → Disjoint (chartSet (chosenChart inp st oo out r))
      (chartSet (chosenChart inp st oo out r')) := fun r r' h => by
    rw [← armFam_chosen, ← armFam_chosen]
    exact hpo.2.1 _ _ (fun he => h (congrArg Prod.fst he))
  have hunchosen_disj : ∀ r r', r ≠ r' → Disjoint (chartSet (unchosenChart inp st oo out r))
      (chartSet (unchosenChart inp st oo out r')) := fun r r' h => by
    rw [← armFam_unchosen, ← armFam_unchosen]
    exact hpo.2.1 _ _ (fun he => h (congrArg Prod.fst he))
  have hslotdisj : ∀ σ τ : Fin k ⊕ Fin 4, σ ≠ τ →
      Disjoint (chartSet (slots st σ)) (chartSet (slots st τ)) := hC.phys.2.1
  refine ⟨?_, ?_⟩
  · intro τ
    rcases τ with l | j
    · have hflat : ChartValid (((List.finRange (optReqOf inp st).M).filter
          (fun r => ttlOf inp st r = l)).flatMap (chosenChart inp st oo out)) :=
        chartValid_flatMap _ _ ((List.nodup_finRange _).filter _) (fun r _ => hchosen_valid r)
          (fun r _ r' _ h => hchosen_disj r r' h)
      have hflat_sub : chartSet (((List.finRange (optReqOf inp st).M).filter
          (fun r => ttlOf inp st r = l)).flatMap (chosenChart inp st oo out)) ⊆
          chartSet (Topt inp st) := by
        rw [chartSet_flatMap]
        exact iUnion₂_subset (fun r _ => hchosen_sub r)
      have hHT : Disjoint (chartSet (st.H l)) (chartSet st.T) :=
        hslotdisj (.inl l) (.inr 1) (by simp)
      have hHL : Disjoint (chartSet (st.H l)) (chartSet st.L) :=
        hslotdisj (.inl l) (.inr 3) (by simp)
      refine chartValid_append (chartValid_append (hC.phys.1 (.inl l)) hflat
        (hHT.mono_right (hflat_sub.trans hTsub))) (hgr.1 l) ?_
      rw [chartSet_append]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (Set.disjoint_union_right.mpr ⟨hHT, hHL⟩).mono_right
          ((hgr.isPart.subset l).trans hbank)
      · exact ((topt_disjoint_bank hC oo).mono hflat_sub (hgr.isPart.subset l))
    · fin_cases j
      · have hflat : ChartValid ((List.finRange (optReqOf inp st).M).flatMap
            (unchosenChart inp st oo out)) :=
          chartValid_flatMap _ _ (List.nodup_finRange _) (fun r _ => hunchosen_valid r)
            (fun r _ r' _ h => hunchosen_disj r r' h)
        refine chartValid_append (hC.phys.1 (.inr 0)) hflat ?_
        rw [chartSet_flatMap]
        rw [Set.disjoint_iUnion₂_right]
        intro r _
        exact (hslotdisj (.inr 0) (.inr 1) (by simp)).mono_right
          ((hunchosen_sub r).trans hTsub)
      · exact chartValid_nil
      · exact hC.phys.1 (.inr 2)
      · exact chartValid_nil
  · have hQ : IsPart (⋃ σ, ⋃ (_ : σ = (Sum.inr 1 : Fin k ⊕ Fin 4) ∨ σ = Sum.inr 3),
        (fun j => chartSet (slots st j)) σ) (roundQ oo out) := by
      have : (⋃ σ, ⋃ (_ : σ = (Sum.inr 1 : Fin k ⊕ Fin 4) ∨ σ = Sum.inr 3),
          (fun j => chartSet (slots st j)) σ) =
          chartSet (Topt inp st) ∪ chartSet (b1ReqOf inp st oo).bank := by
        rw [topt_union_bank]
        ext x; simp [slots]
      rw [this]
      exact isPart_sum (topt_disjoint_bank hC oo) hpo.isPart hgr.isPart
    have key := isPart_refine hC.phys.isPart
      (fun σ => σ = (Sum.inr 1 : Fin k ⊕ Fin 4) ∨ σ = Sum.inr 3) hQ (roundDest inp st oo out)
      (fun j => chartSet (slots (afterRound inp st oo out) j)) (fun τ => by
        rcases τ with l | j
        · rw [iUnion_roundDest_inl oo out l]
          simp only [slots, afterRound, chartSet_append, chartSet_chosenFlat]
          simp [union_assoc]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · rw [iUnion_roundDest_zero oo out]
            simp only [slots, afterRound, chartSet_append, chartSet_unchosenFlat]
            simp
          · rw [iUnion_roundDest_succ oo out j']
            fin_cases j' <;> simp [slots, afterRound])
    exact ⟨key.1, key.2⟩

end RoundPhys

/-! ### 11.12 The bookkeeping invariant after a round -/

section RoundCommon2

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}

lemma ValidStep.termPot_le_of_not_mixed {L : ℕ} {st st' : TitleCount} (h : ValidStep st st')
    (hm : ¬ st.Mixed) : termPot L st' ≤ termPot L st := by
  rcases h with ⟨ha, hb, hrest⟩
  have h0 : st.a = 0 ∨ st.b = 0 := by
    unfold TitleCount.Mixed at hm; omega
  simp only [h0, ↓reduceIte] at hrest
  unfold termPot
  rw [hrest.1, hrest.2]
  have : Nat.log 2 (2 * (st'.a * st'.b)) ≤ Nat.log 2 (2 * (st.a * st.b)) :=
    Nat.log_mono_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hb))
  omega

lemma termPot_pos_of_mixed {L : ℕ} {st : TitleCount} (h : st.Mixed) : 1 ≤ termPot L st := by
  unfold termPot
  have : 1 ≤ Nat.log 2 (2 * (st.a * st.b)) :=
    Nat.log_pos (by norm_num) (by have := Nat.mul_le_mul h.1 h.2; omega)
  omega

lemma titleInv_tcSt {st : B3St k} (hC : Common V inp st) (l : Fin k) :
    TitleInv k (tcSt inp st l) :=
  ⟨(Finset.card_le_univ _).trans (by simp), (Finset.card_le_univ _).trans (by simp),
    hC.qA_pos l, hC.qB_pos l⟩

lemma chosenVal_eq {st : B3St k} {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) (out : B1Out k) (r : Fin (optReqOf inp st).M) (i : Fin k) :
    chosenVal out.M' (ttlOf inp st) oo.valP oo.valM r i =
      (V i).val (chartSet (chosenChart inp st oo out r)) := by
  unfold chosenVal chosenChart; split_ifs
  · exact opt_valP hopt r i
  · exact opt_valM hopt r i

lemma unchosenVal_eq {st : B3St k} {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) (out : B1Out k) (r : Fin (optReqOf inp st).M) (i : Fin k) :
    unchosenVal out.M' (ttlOf inp st) oo.valP oo.valM r i =
      (V i).val (chartSet (unchosenChart inp st oo out r)) := by
  unfold unchosenVal unchosenChart; split_ifs
  · exact opt_valM hopt r i
  · exact opt_valP hopt r i

/-- The loser of a triple is one of its two open readers. -/
lemma loser_mem {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (r : Fin (optReqOf inp st).M) :
    (loserOf out.M' (ttlOf inp st) oo.valP oo.valM (optReqOf inp st).rdM (optReqOf inp st).rdP r,
      ttlOf inp st r) ∈ st.G.edges ∧
    (loserOf out.M' (ttlOf inp st) oo.valP oo.valM (optReqOf inp st).rdM (optReqOf inp st).rdP r) ∈
      inp.pos := by
  have hrd := allTriples_readers (List.get_mem (trsOf inp st) r)
  simp only [readersOn, Finset.mem_filter] at hrd
  unfold loserOf; split_ifs
  · exact ⟨hrd.1.2.2, hrd.1.1⟩
  · exact ⟨hrd.2.2.2, hrd.2.1⟩

lemma closedSet_sub {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) :
    closedSet inp st oo out ⊆ st.G.edges := by
  intro e he
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
  exact (loser_mem oo out r).1

/-- The readers closed at title `l`. -/
noncomputable def closedAt (inp : B3Input k) (st : B3St k) (oo : OptOut k (optReqOf inp st).M)
    (out : B1Out k) (l : Fin k) : Finset (Fin k) :=
  (Finset.univ.filter (fun r => ttlOf inp st r = l)).image
    (loserOf out.M' (ttlOf inp st) oo.valP oo.valM (optReqOf inp st).rdM (optReqOf inp st).rdP)

/-- **The round is a valid quota-doubling step at every title.** -/
lemma round_validStep {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k)
    (l : Fin k) : ValidStep (tcSt inp st l) (tcSt inp (afterRound inp st oo out) l) := by
  refine validStep_of_closures st.G (afterRound inp st oo out).G inp.pos inp.side st.qA st.qB l
    (closedAt inp st oo out l) (fun σ => ?_) (fun p hp => ?_)
  · ext i
    simp only [readersOn, afterRound, closedSet, closedAt, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, not_exists, not_and]
    constructor
    · rintro ⟨hi, hs, he, hn⟩
      exact ⟨⟨hi, hs, he⟩, fun r hr hli => hn r hli hr⟩
    · rintro ⟨⟨hi, hs, he⟩, hn⟩
      exact ⟨hi, hs, he, fun r hli hr => hn r hr hli⟩
  · have hmem : (l, p.1, p.2) ∈ trsOf inp st := mem_allTriples.mpr hp
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
    have httl : ttlOf inp st r = l := by unfold ttlOf; rw [hr]
    have hrdM : (optReqOf inp st).rdM r = p.1 := by
      show ((trsOf inp st).get r).2.1 = p.1; rw [hr]
    have hrdP : (optReqOf inp st).rdP r = p.2 := by
      show ((trsOf inp st).get r).2.2 = p.2; rw [hr]
    have hin : loserOf out.M' (ttlOf inp st) oo.valP oo.valM (optReqOf inp st).rdM
        (optReqOf inp st).rdP r ∈ closedAt inp st oo out l :=
      Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, httl⟩, rfl⟩
    unfold loserOf at hin
    split_ifs at hin
    · rw [hrdM] at hin; exact Or.inl hin
    · rw [hrdP] at hin; exact Or.inr hin

lemma val_chosenFlat {st : B3St k} {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) (out : B1Out k) (l : Fin k) (i : Fin k) :
    (V i).val (chartSet (((List.finRange (optReqOf inp st).M).filter
      (fun r => ttlOf inp st r = l)).flatMap (chosenChart inp st oo out))) =
      ∑ r ∈ Finset.univ.filter (fun r => ttlOf inp st r = l),
        (V i).val (chartSet (chosenChart inp st oo out r)) := by
  have hpo := opt_part hopt
  rw [chartSet_chosenFlat]
  have hset : (⋃ r, ⋃ (_ : ttlOf inp st r = l), chartSet (chosenChart inp st oo out r)) =
      ⋃ r ∈ Finset.univ.filter (fun r => ttlOf inp st r = l),
        chartSet (chosenChart inp st oo out r) := by
    ext x; simp
  rw [hset]
  refine measureReal_biUnion_finset (fun r _ r' _ h => ?_) (fun r _ => measurableSet_chartSet _)
    (fun r _ => measure_ne_top _ _)
  show Disjoint (chartSet (chosenChart inp st oo out r)) (chartSet (chosenChart inp st oo out r'))
  rw [← armFam_chosen, ← armFam_chosen]
  exact hpo.2.1 _ _ (fun he => h (congrArg Prod.fst he))

lemma val_unchosenFlat {st : B3St k} {oo : OptOut k (optReqOf inp st).M}
    (hopt : OptOK V inp st oo) (out : B1Out k) (i : Fin k) :
    (V i).val (chartSet ((List.finRange (optReqOf inp st).M).flatMap
      (unchosenChart inp st oo out))) =
      ∑ r, (V i).val (chartSet (unchosenChart inp st oo out r)) := by
  have hpo := opt_part hopt
  rw [chartSet_unchosenFlat]
  have hset : (⋃ r, chartSet (unchosenChart inp st oo out r)) =
      ⋃ r ∈ (Finset.univ : Finset (Fin (optReqOf inp st).M)),
        chartSet (unchosenChart inp st oo out r) := by
    ext x; simp
  rw [hset]
  refine measureReal_biUnion_finset (fun r _ r' _ h => ?_) (fun r _ => measurableSet_chartSet _)
    (fun r _ => measure_ne_top _ _)
  show Disjoint (chartSet (unchosenChart inp st oo out r))
    (chartSet (unchosenChart inp st oo out r'))
  rw [← armFam_unchosen, ← armFam_unchosen]
  exact hpo.2.1 _ _ (fun he => h (congrArg Prod.fst he))

/-- **The bookkeeping invariant after a round.** -/
lemma afterRound_common (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st)
    {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo) {out : B1Out k}
    (hb1 : B1Post V (b1ReqOf inp st oo) out) : Common V inp (afterRound inp st oo out) := by
  have hC := hB.common
  have hph := afterRound_phys hC hopt hb1
  -- the matched incidences stay open
  set sU : Fin k → ℝ := fun j => if j ∈ inp.pos then st.unit j else 0 with hsU_def
  have hsU : ∀ j, 0 ≤ sU j := fun j => by
    simp only [hsU_def]; split_ifs with h
    · exact (hB.rows j h).unit_pos.le
    · exact le_rfl
  have hreaders : ∀ r : Fin (optReqOf inp st).M,
      (optReqOf inp st).rdM r ∈ inp.pos ∧ (optReqOf inp st).rdP r ∈ inp.pos := fun r => by
    have hrd := allTriples_readers (List.get_mem (trsOf inp st) r)
    simp only [readersOn, Finset.mem_filter] at hrd
    exact ⟨hrd.1.1, hrd.2.1⟩
  have hpP : ∀ r, hR k inp.Γ * sU ((optReqOf inp st).rdP r) <
      oo.valP r ((optReqOf inp st).rdP r) - oo.valM r ((optReqOf inp st).rdP r) := fun r => by
    simp only [hsU_def, (hreaders r).2, ↓reduceIte]; exact (round_prefs hyp hB hopt r).1
  have hpM : ∀ r, hR k inp.Γ * sU ((optReqOf inp st).rdM r) <
      oo.valM r ((optReqOf inp st).rdM r) - oo.valP r ((optReqOf inp st).rdM r) := fun r => by
    simp only [hsU_def, (hreaders r).1, ↓reduceIte]; exact (round_prefs hyp hB hopt r).2
  have hnot := loserOf_ne_holder out.M' (ttlOf inp st) oo.valP oo.valM (optReqOf inp st).rdM
    (optReqOf inp st).rdP sU hsU (hR_pos hyp.k_pos hyp.adm.Γ_pos).le hpP hpM
  have hM'open : ∀ i ∈ inp.pos, (i, out.M' i) ∈ (afterRound inp st oo out).G.edges := by
    intro i hi
    simp only [afterRound, Finset.mem_sdiff]
    refine ⟨hb1.2.2.2.1 i hi, fun hc => ?_⟩
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
    have h1 := (Prod.mk.inj hr).1
    have h2 := (Prod.mk.inj hr).2
    exact hnot r (by rw [h1, h2])
  have hvs := round_validStep (inp := inp) oo out
  have hG'sub : (afterRound inp st oo out).G.edges ⊆ st.G.edges := Finset.sdiff_subset
  refine ⟨hph, ?_, ?_, hC.valR, ?_, ?_, hG'sub.trans hC.G_sub, hM'open, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- recorded scores
    intro i l
    have hdisjHT : Disjoint (chartSet (st.H l)) (chartSet st.T) :=
      hC.phys.2.1 (.inl l) (.inr 1) (by simp)
    have hdisjHL : Disjoint (chartSet (st.H l)) (chartSet st.L) :=
      hC.phys.2.1 (.inl l) (.inr 3) (by simp)
    have hflat_sub : chartSet (((List.finRange (optReqOf inp st).M).filter
        (fun r => ttlOf inp st r = l)).flatMap (chosenChart inp st oo out)) ⊆
        chartSet (Topt inp st) := by
      rw [chartSet_flatMap]
      exact iUnion₂_subset (fun r _ => by
        rw [← armFam_chosen]; exact (opt_part hopt).isPart.subset _)
    have hTsub : chartSet (Topt inp st) ⊆ chartSet st.T := by
      unfold Topt; split_ifs
      · simp
      · exact subset_rfl
    have hbank : chartSet (b1ReqOf inp st oo).bank ⊆ chartSet st.T ∪ chartSet st.L := by
      rw [← topt_union_bank oo]; exact subset_union_right
    have hgsub := hb1.1.isPart.subset l
    simp only [afterRound, realizedScore, chartSet_append]
    rw [(V i).val_union_disjoint (Set.disjoint_union_left.mpr
        ⟨(Set.disjoint_union_right.mpr ⟨hdisjHT, hdisjHL⟩).mono_right (hgsub.trans hbank),
          (topt_disjoint_bank hC oo).mono hflat_sub hgsub⟩) (measurableSet_chartSet _),
      (V i).val_union_disjoint (hdisjHT.mono_right (hflat_sub.trans hTsub))
        (measurableSet_chartSet _),
      val_chosenFlat hopt out l i, hC.A_eq, hb1.2.2.2.2.1]
    simp_rw [chosenVal_eq hopt out]
    ring
  · intro i; simp [afterRound]
  · intro i; simp [afterRound, qInt]
  · -- recorded values of `Z`
    intro i
    have hdisj : Disjoint (chartSet st.Z) (chartSet ((List.finRange (optReqOf inp st).M).flatMap
        (unchosenChart inp st oo out))) := by
      rw [chartSet_flatMap, Set.disjoint_iUnion₂_right]
      intro r _
      have hsub : chartSet (unchosenChart inp st oo out r) ⊆ chartSet st.T := by
        rw [← armFam_unchosen]
        refine ((opt_part hopt).isPart.subset _).trans ?_
        unfold Topt; split_ifs
        · simp
        · exact subset_rfl
      exact (hC.phys.2.1 (.inr 0) (.inr 1) (by simp)).mono_right hsub
    simp only [afterRound, chartSet_append]
    rw [(V i).val_union_disjoint hdisj (measurableSet_chartSet _), val_unchosenFlat hopt out i,
      hC.valZ]
    simp_rw [unchosenVal_eq hopt out]
  · intro i hi
    show out.M' i = inp.M₀ i
    rw [hb1.2.2.1 i hi]; exact hC.M_fix i hi
  · intro l
    show 1 ≤ newQA st.G inp.pos inp.side st.qA st.qB l
    unfold newQA nextQuota; have := hC.qA_pos l
    split_ifs <;> omega
  · intro l
    show 1 ≤ newQB st.G inp.pos inp.side st.qA st.qB l
    unfold newQB nextQuota; have := hC.qB_pos l
    split_ifs <;> omega
  · -- charging potential
    have hstep_ch : ∀ l, (tcSt inp st l).triples +
        chargePot (tcSt inp (afterRound inp st oo out) l) +
        2 * ((tcSt inp (afterRound inp st oo out) l).a + (tcSt inp (afterRound inp st oo out) l).b) ≤
        2 * ((tcSt inp st l).a + (tcSt inp st l).b) + chargePot (tcSt inp st l) := by
      intro l
      have h1 := (hvs l).charge (hC.qA_pos l) (hC.qB_pos l)
      have h2 := (hvs l).1
      have h3 := (hvs l).2.1
      omega
    have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hstep_ch l)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcard : ∑ l, ((tcSt inp st l).a + (tcSt inp st l).b) = st.G.edges.card :=
      sum_readers_eq_card st.G inp.pos inp.side (fun e he => (hyp.G_pos e (hC.G_sub he)).1)
    have hcard' : ∑ l, ((tcSt inp (afterRound inp st oo out) l).a +
        (tcSt inp (afterRound inp st oo out) l).b) = (afterRound inp st oo out).G.edges.card :=
      sum_readers_eq_card _ inp.pos inp.side
        (fun e he => (hyp.G_pos e (hC.G_sub (hG'sub he))).1)
    have htr : ∑ l, (tcSt inp st l).triples = (optReqOf inp st).M :=
      (length_allTriples _ _ _ _ _).symm
    rw [Finset.sum_add_distrib] at hcard hcard'
    have := hC.charge
    show st.trip + (optReqOf inp st).M + _ + _ ≤ _
    omega
  · -- termination potential
    intro l
    by_cases hm : (tcSt inp st l).Mixed
    · have h1 := (hvs l).termPot_drop rfl (titleInv_tcSt hC l) hm
      have h2 := hC.term l
      have h3 : (afterRound inp st oo out).mixedCnt l = st.mixedCnt l + 1 := by
        simp only [afterRound]; split_ifs with h
        · rfl
        · exact absurd hm h
      rw [h3]; omega
    · have h1 := (hvs l).termPot_le_of_not_mixed (L := Nat.log 2 k) hm
      have h2 := hC.term l
      have h3 : (afterRound inp st oo out).mixedCnt l = st.mixedCnt l := by
        simp only [afterRound]; split_ifs with h
        · exact absurd h hm
        · rfl
      rw [h3]; omega
  · -- mixed titles were mixed in every round so far
    intro l hm'
    have hm : (tcSt inp st l).Mixed :=
      ⟨le_trans hm'.1 (hvs l).1, le_trans hm'.2 (hvs l).2.1⟩
    have h3 : (afterRound inp st oo out).mixedCnt l = st.mixedCnt l + 1 := by
      simp only [afterRound]; split_ifs with h
      · rfl
      · exact absurd hm h
    rw [h3, hC.mixedCnt l hm]; rfl
  · -- rounds bound
    show st.rounds + 1 ≤ 4 * Nat.log 2 k + 4
    by_cases h0 : st.rounds = 0
    · omega
    · obtain ⟨l, hm⟩ := hB.later_mixed (by omega)
      have h1 := hC.mixedCnt l hm
      have h2 := hC.term l
      have h3 : 1 ≤ termPot (Nat.log 2 k) (tcSt inp st l) := termPot_pos_of_mixed hm
      omega
  · -- edges
    show (afterRound inp st oo out).G.edges.card + (st.rounds + 1) ≤ inp.G₀.edges.card + 1
    by_cases hM : (optReqOf inp st).M = 0
    · have hnm : ¬ AnyMixed inp st := by
        rintro ⟨l, hl⟩
        have := allTriples_ne_nil (G := st.G) (pos := inp.pos) (side := inp.side)
          hC.qA_pos hC.qB_pos hl
        have h' : (optReqOf inp st).M = (allTriples st.G inp.pos inp.side st.qA st.qB).length :=
          rfl
        omega
      have hr0 : st.rounds = 0 := by
        by_contra h; exact hnm (hB.later_mixed (by omega))
      have hG := hB.first_graph hr0
      have := Finset.card_le_card hG'sub
      rw [hG] at this
      omega
    · have hsub := closedSet_sub (inp := inp) oo out
      have hne : (closedSet inp st oo out).Nonempty := by
        have : (Finset.univ : Finset (Fin (optReqOf inp st).M)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
        exact this.image _
      have hcard : (afterRound inp st oo out).G.edges.card =
          st.G.edges.card - (closedSet inp st oo out).card := by
        show (st.G.edges \ closedSet inp st oo out).card = _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have h1 := Finset.card_le_card hsub
      have h2 := hne.card_pos
      have h3 := hC.edges
      omega

end RoundCommon2

/-! ### 11.13 The row invariant after a round (lines 1639–1650, 1668–1669) -/

section RoundRows

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}

lemma κOf_nonneg (hyp : B3Hyp V inp) : 0 ≤ κOf inp := by
  unfold κOf
  have := hyp.adm.e_lt_rho; have := hyp.adm.e_pos
  exact add_nonneg (div_nonneg this.le (by linarith)) this.le

lemma κOf_le (hyp : B3Hyp V inp) : κOf inp ≤ 1 + inp.e := by
  unfold κOf
  have h1 := hyp.adm.e_lt_rho_div; have h2 := hyp.adm.e_pos
  have h3 : inp.e / (rhoR k inp.Γ - inp.e) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

lemma new_H_sub {st : B3St k} (oo : OptOut k (optReqOf inp st).M) {out : B1Out k}
    (hopt : OptOK V inp st oo) (hb1 : B1Post V (b1ReqOf inp st oo) out) (l : Fin k) :
    chartSet ((afterRound inp st oo out).H l) ⊆
      chartSet (st.H l) ∪ (chartSet st.T ∪ chartSet st.L) := by
  have hTsub : chartSet (Topt inp st) ⊆ chartSet st.T := by
    unfold Topt; split_ifs
    · simp
    · exact subset_rfl
  have hbank : chartSet (b1ReqOf inp st oo).bank ⊆ chartSet st.T ∪ chartSet st.L := by
    rw [← topt_union_bank oo]; exact subset_union_right
  simp only [afterRound, chartSet_append]
  refine union_subset (union_subset subset_union_left ?_) ?_
  · rw [chartSet_flatMap]
    exact iUnion₂_subset (fun r _ => by
      rw [← armFam_chosen]
      exact (((opt_part hopt).isPart.subset _).trans hTsub).trans
        (subset_union_left.trans subset_union_right))
  · exact (hb1.1.isPart.subset l).trans (hbank.trans subset_union_right)

lemma old_H_sub {st : B3St k} (oo : OptOut k (optReqOf inp st).M) (out : B1Out k) (l : Fin k) :
    chartSet (st.H l) ⊆ chartSet ((afterRound inp st oo out).H l) := by
  simp only [afterRound, chartSet_append]
  exact subset_union_left.trans subset_union_left

/-- Scores change by at most the value of `T ∪ L` in a round, and never decrease. -/
lemma score_change {st : B3St k} (hB : InvB V inp st) (oo : OptOut k (optReqOf inp st).M)
    {out : B1Out k} (hC' : Common V inp (afterRound inp st oo out))
    (hopt : OptOK V inp st oo) (hb1 : B1Post V (b1ReqOf inp st oo) out) (i l : Fin k) :
    st.A i l ≤ (afterRound inp st oo out).A i l ∧
      (afterRound inp st oo out).A i l ≤ st.A i l + (V i).val (chartSet st.T ∪ chartSet st.L) := by
  have hC := hB.common
  rw [hC'.A_eq, hC.A_eq]
  constructor
  · have := (V i).val_mono (old_H_sub oo out l); linarith
  · have h1 := (V i).val_mono (new_H_sub oo hopt hb1 l)
    have hdisj : Disjoint (chartSet (st.H l)) (chartSet st.T ∪ chartSet st.L) :=
      Set.disjoint_union_right.mpr ⟨hC.phys.2.1 (.inl l) (.inr 1) (by simp),
        hC.phys.2.1 (.inl l) (.inr 3) (by simp)⟩
    rw [(V i).val_union_disjoint hdisj ((measurableSet_chartSet _).union
      (measurableSet_chartSet _))] at h1
    linarith

/-- Frozen titles receive nothing in a round. -/
lemma frozen_unchanged (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st)
    {oo : OptOut k (optReqOf inp st).M} {out : B1Out k}
    (hb1 : B1Post V (b1ReqOf inp st oo) out) {f : Fin k} (hf : inp.M₀.symm f ∉ inp.pos)
    (i : Fin k) : (afterRound inp st oo out).A i f = st.A i f := by
  have hC := hB.common
  have hnoPair : ∀ r : Fin (optReqOf inp st).M, ttlOf inp st r ≠ f := by
    intro r hr
    have hrd := allTriples_readers (List.get_mem (trsOf inp st) r)
    simp only [readersOn, Finset.mem_filter] at hrd
    have h := (edge_pos hyp hC hrd.1.2.2).2
    rw [symm_mem_pos_iff hC] at h
    exact hf (by rw [← hr]; exact h)
  have hgrant : out.grant f = [] :=
    hb1.2.1 f (fun h => hf ((symm_mem_pos_iff hC f).mp h))
  simp only [afterRound, realizedScore]
  rw [hb1.2.2.2.2.1, hgrant]
  have : Finset.univ.filter (fun r => ttlOf inp st r = f) = ∅ := by
    ext r; simp [hnoPair r]
  rw [this]
  simp

/-- **The row invariant after a round.** -/
lemma afterRound_rowA (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st)
    {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo) {out : B1Out k}
    (hb1 : B1Post V (b1ReqOf inp st oo) out) {i : Fin k} (hi : i ∈ inp.pos) :
    RowA V inp (afterRound inp st oo out) i := by
  have hk := hyp.k_pos
  have hC := hB.common
  have hC' := afterRound_common hyp hB hopt hb1
  have hrow := hB.rows i hi
  set u := st.unit i with hu
  have hu0 := hrow.unit_pos
  have he0 := hyp.adm.e_pos.le
  have heρ := hyp.adm.e_lt_rho_div
  have heα := hyp.adm.e_lt_alpha_div
  have hρ := rhoR_pos hk hyp.adm.Γ_pos
  have hκ0 := κOf_nonneg hyp
  have hκ1 := κOf_le hyp
  have hRlo := hrow.R_lo
  have hRhi := hrow.R_hi
  have hRnn := (V i).val_nonneg (chartSet st.R)
  have hTLnn := (V i).val_nonneg (chartSet st.T ∪ chartSet st.L)
  -- the accuracy of Lemma B.1 in units
  have hbankle : lamR inp.rstar * (V i).val (chartSet (b1ReqOf inp st oo).bank) ≤ u := by
    have h1 := val_topt_bank hC oo i
    have h2 := (V i).val_nonneg (chartSet (Topt inp st))
    have h3 := hrow.lamL
    have h4 := hyp.lam_pos
    nlinarith
  have hkb : (k : ℝ) ^ (-bL inp) * (V i).val (chartSet (b1ReqOf inp st oo).bank) ≤ inp.e * u := by
    rw [kpow_bL hyp]
    have := mul_le_mul_of_nonneg_left hbankle he0
    linarith
  have hB1row : ∀ j ∈ inp.pos, st.G.rowShortfall
      (finalPosted st.A (ttlOf inp st) oo.valP oo.valM out.val) out.M' j ≤ inp.e * st.unit j := by
    intro j hj
    have hrowj := hB.rows j hj
    have hbankle' : lamR inp.rstar * (V j).val (chartSet (b1ReqOf inp st oo).bank) ≤ st.unit j := by
      have h1 := val_topt_bank hC oo j
      have h2 := (V j).val_nonneg (chartSet (Topt inp st))
      have h3 := hrowj.lamL
      have h4 := hyp.lam_pos
      nlinarith
    have hkb' : (k : ℝ) ^ (-bL inp) * (V j).val (chartSet (b1ReqOf inp st oo).bank) ≤
        inp.e * st.unit j := by
      rw [kpow_bL hyp]
      have := mul_le_mul_of_nonneg_left hbankle' he0
      linarith
    exact (hb1.2.2.2.2.2.1 j hj).trans hkb'
  have hreal : st.G.rowShortfall (afterRound inp st oo out).A out.M' i ≤ inp.e * u :=
    realized_rowShortfall_le st.G st.A (ttlOf inp st) oo.valP oo.valM out.val out.M' i
      (hB1row i hi)
  have hM'G : (i, out.M' i) ∈ st.G.edges := hb1.2.2.2.1 i hi
  have hreal' : (afterRound inp st oo out).G.rowShortfall (afterRound inp st oo out).A out.M' i ≤
      inp.e * u :=
    (rowShortfall_mono_graph Finset.sdiff_subset _ _ i hM'G).trans hreal
  have hbankVal : bankVal V st i =
      (V i).val (chartSet st.T ∪ chartSet st.L) + (V i).val (chartSet st.R) := by
    unfold bankVal
    have hset : chartSet st.T ∪ chartSet st.R ∪ chartSet st.L =
        (chartSet st.T ∪ chartSet st.L) ∪ chartSet st.R := by
      ext x; simp only [mem_union]; tauto
    have hdj : Disjoint (chartSet st.T ∪ chartSet st.L) (chartSet st.R) :=
      Set.disjoint_union_left.mpr
        ⟨hC.phys.2.1 (.inr 1) (.inr 2) (by simp), hC.phys.2.1 (.inr 3) (.inr 2) (by simp)⟩
    rw [hset, (V i).val_union_disjoint hdj (measurableSet_chartSet _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `R` keeps positive value
    show 0 < (V i).val (chartSet st.R)
    have : 0 < (rhoR k inp.Γ - inp.e) * u := mul_pos (by linarith) hu0
    linarith
  · -- regret in `R`-units
    show _ ≤ inp.e / (rhoR k inp.Γ - inp.e) * (V i).val (chartSet st.R)
    exact hreal'.trans (regret_in_R_units he0 (by linarith) hRlo)
  · show _ ≤ ((st.rounds + 1 : ℕ) : ℝ) * DOf inp
    exact hrow.driftR
  · show _ ≤ (V i).val (chartSet st.R)
    exact hrow.lowR
  · -- every closed rival keeps trailing a witness
    intro l hl hl'
    by_cases hlG : (i, l) ∈ st.G.edges
    · -- newly closed in this round
      have hc : (i, l) ∈ closedSet inp st oo out := by
        by_contra h
        exact hl' (Finset.mem_sdiff.mpr ⟨hlG, h⟩)
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
      have hli : loserOf out.M' (ttlOf inp st) oo.valP oo.valM (optReqOf inp st).rdM
          (optReqOf inp st).rdP r = i := (Prod.mk.inj hr).1
      have hlt : ttlOf inp st r = l := (Prod.mk.inj hr).2
      set sU : Fin k → ℝ := fun j => if j ∈ inp.pos then st.unit j else 0 with hsU_def
      have hreaders : ∀ r : Fin (optReqOf inp st).M,
          (optReqOf inp st).rdM r ∈ inp.pos ∧ (optReqOf inp st).rdP r ∈ inp.pos := fun r => by
        have hrd := allTriples_readers (List.get_mem (trsOf inp st) r)
        simp only [readersOn, Finset.mem_filter] at hrd
        exact ⟨hrd.1.1, hrd.2.1⟩
      have htrail := loser_trails st.G st.A (ttlOf inp st) oo.valP oo.valM out.val out.M'
        (optReqOf inp st).rdM (optReqOf inp st).rdP sU (h := hR k inp.Γ) (e := inp.e)
        (fun r => by simp only [hsU_def, (hreaders r).2, ↓reduceIte];
                     exact (round_prefs hyp hB hopt r).1)
        (fun r => by simp only [hsU_def, (hreaders r).1, ↓reduceIte];
                     exact (round_prefs hyp hB hopt r).2)
        (fun r => by
          have hrd := allTriples_readers (List.get_mem (trsOf inp st) r)
          simp only [readersOn, Finset.mem_filter] at hrd
          exact ⟨hrd.1.2.2, hrd.2.2.2⟩)
        (fun r => by
          simp only [hsU_def, (hreaders r).1, (hreaders r).2, ↓reduceIte]
          exact ⟨hB1row _ (hreaders r).1, hB1row _ (hreaders r).2⟩) r
      rw [hli, hlt] at htrail
      have hsUi : sU i = u := by simp [hsU_def, hi, hu]
      rw [hsUi] at htrail
      refine ⟨out.M' i, hC.G_sub hM'G, ?_⟩
      show (afterRound inp st oo out).A i l + (1 + κOf inp) * (V i).val (chartSet st.R) <
        (afterRound inp st oo out).A i (out.M' i)
      have hparam := final_margin_param hρ he0 heρ (rhoR_le_h_div hk hyp.adm.Γ_pos)
        (by have := hyp.adm.e_lt_alpha_div; have := alphaR_le_one hk; linarith)
      have h1 : (1 + κOf inp) * (V i).val (chartSet st.R) ≤
          (1 + κOf inp) * ((rhoR k inp.Γ + inp.e) * u) :=
        mul_le_mul_of_nonneg_left hRhi (by linarith)
      have h2 : (1 + κOf inp) * (rhoR k inp.Γ + inp.e) < hR k inp.Γ - inp.e := by
        unfold κOf at h1 ⊢; linarith
      have h3 : (1 + κOf inp) * ((rhoR k inp.Γ + inp.e) * u) < (hR k inp.Γ - inp.e) * u := by
        have := mul_lt_mul_of_pos_right h2 hu0; linarith
      have h4 : (afterRound inp st oo out).A i l ≤
          (afterRound inp st oo out).A i (out.M' i) - (hR k inp.Γ - inp.e) * u := htrail
      linarith
    · -- closed before this round
      obtain ⟨w, hw, hlt⟩ := hrow.closedW l hl hlG
      refine ⟨w, hw, ?_⟩
      have hsl := score_change hB oo hC' hopt hb1 i l
      have hsw := score_change hB oo hC' hopt hb1 i w
      rw [hbankVal] at hlt
      show (afterRound inp st oo out).A i l + (1 + κOf inp) * (V i).val (chartSet st.R) <
        (afterRound inp st oo out).A i w
      have : (V i).val (chartSet st.T ∪ chartSet st.L) ≤
          (1 + κOf inp) * (V i).val (chartSet st.T ∪ chartSet st.L) := by nlinarith
      nlinarith
  · -- frozen titles
    intro f hf
    show (afterRound inp st oo out).A i f + (1 + κOf inp + 2 * inp.e) * (V i).val (chartSet st.R) <
      (afterRound inp st oo out).A i (out.M' i)
    rw [frozen_unchanged hyp hB hb1 hf i]
    have hMi : (i, st.M i) ∈ st.G.edges := hC.M_open i hi
    have hregM := le_of_rowShortfall_le hMi hreal
    have hsM := (score_change hB oo hC' hopt hb1 i (st.M i)).1
    have hcoef : 1 + κOf inp + 2 * inp.e ≤ 3 := by
      have := hyp.small_rates; have := alphaR_pos hk; linarith [hκ1]
    by_cases h0 : st.rounds = 0
    · obtain ⟨U, hU8, hUL, hfro⟩ := hrow.first_frozen h0
      -- the round-1 gain covers the frozen title with margin `N^{-9} s`
      have hgain : postedScore st.A (ttlOf inp st) oo.valP oo.valM i (st.M i) +
          (V i).val (chartSet (b1ReqOf inp st oo).bank) / (2 * k) -
          (k : ℝ) ^ (-bL inp) * (V i).val (chartSet (b1ReqOf inp st oo).bank) ≤
          postedScore st.A (ttlOf inp st) oo.valP oo.valM i (out.M' i) + out.val i (out.M' i) :=
        hb1.2.2.2.2.2.2 i hi
      have hP : ∀ r, 0 ≤ oo.valP r i := fun r => by rw [opt_valP hopt]; exact (V i).val_nonneg _
      have hposted := le_postedScore st.A (ttlOf inp st) (aM := oo.valM) hP (st.M i)
      have hhold := realizedScore_holder st.A (ttlOf inp st) oo.valP oo.valM out.val out.M' i
      have hfp : finalPosted st.A (ttlOf inp st) oo.valP oo.valM out.val i (out.M' i) =
          postedScore st.A (ttlOf inp st) oo.valP oo.valM i (out.M' i) + out.val i (out.M' i) := rfl
      have hL := val_L_le_bank (V := V) oo i
      have hgain' : st.A i (st.M i) + (V i).val (chartSet (b1ReqOf inp st oo).bank) / (2 * k) -
          inp.e * u ≤ (afterRound inp st oo out).A i (out.M' i) := by
        show _ ≤ realizedScore st.A (ttlOf inp st) oo.valP oo.valM out.val out.M' i (out.M' i)
        rw [hhold, hfp]
        linarith
      have hmargin := frozen_margin hk heα hu0 hU8 (le_trans hUL hL) (hfro f hf) hgain'
      have hsmall : (1 + κOf inp + 2 * inp.e) * (V i).val (chartSet st.R) ≤
          ((bigN k : ℝ) ^ 9)⁻¹ * u := by
        have hρ40 := rhoR_le_inv_pow hk hyp.adm.Γ_pos hyp.adm.Γ_le_one
        have h409 : ((bigN k : ℝ) ^ 40)⁻¹ ≤ ((bigN k : ℝ) ^ 10)⁻¹ :=
          inv_pow_bigN_anti hk (by norm_num)
        have h109 : ((bigN k : ℝ) ^ 10)⁻¹ ≤ ((bigN k : ℝ) ^ 9)⁻¹ / 1000 :=
          inv_pow_bigN_succ_le hk 9
        have hN9 := inv_pow_bigN_pos hk 9
        have h1 : (V i).val (chartSet st.R) ≤ 2 * rhoR k inp.Γ * u := by
          have : (rhoR k inp.Γ + inp.e) * u ≤ (2 * rhoR k inp.Γ) * u :=
            mul_le_mul_of_nonneg_right (by linarith) hu0.le
          linarith
        have h2 : (1 + κOf inp + 2 * inp.e) * (V i).val (chartSet st.R) ≤
            3 * (2 * rhoR k inp.Γ * u) :=
          mul_le_mul hcoef h1 hRnn (by norm_num)
        have h3 : (6 * rhoR k inp.Γ) * u ≤ ((bigN k : ℝ) ^ 9)⁻¹ * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu0.le
        linarith
      linarith
    · have hfro := hrow.later_frozen (by omega) f hf
      rw [hrow.later_bank (by omega)] at hfro
      have hR2 : (V i).val (chartSet st.R) ≤ u / 2 := by
        have h' : rhoR k inp.Γ + inp.e ≤ 1 / 2 := by
          have := rhoR_le_alpha hk hyp.adm.Γ_pos hyp.adm.Γ_le_one
          have := hyp.small_rates; linarith
        have : (rhoR k inp.Γ + inp.e) * u ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right h' hu0.le
        linarith
      have he2 : inp.e ≤ 1 / 2 := by have := hyp.small_rates; have := alphaR_pos hk; linarith
      have hA1 : 1 * (u - (V i).val (chartSet st.R)) ≤
          (1 + κOf inp + 2 * inp.e) * (u - (V i).val (chartSet st.R)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hA2 : inp.e * u ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right he2 hu0.le
      have hA3 : (1 + κOf inp + 2 * inp.e) * (u - (V i).val (chartSet st.R)) =
          (1 + κOf inp + 2 * inp.e) * u - (1 + κOf inp + 2 * inp.e) * (V i).val (chartSet st.R) := by
        ring
      linarith

/-- **The invariant after a round.** -/
lemma afterRound_invA (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st)
    {oo : OptOut k (optReqOf inp st).M} (hopt : OptOK V inp st oo) {out : B1Out k}
    (hb1 : B1Post V (b1ReqOf inp st oo) out) : InvA V inp (afterRound inp st oo out) :=
  ⟨afterRound_common hyp hB hopt hb1, hB.valRsegs, fun _ hi => afterRound_rowA hyp hB hopt hb1 hi,
    rfl, rfl, Nat.succ_pos _, hB.rounds_sq⟩

end RoundRows

/-! ### 11.14 One round as an `RWTree`, and the allocation of `Z` (lines 1661–1668) -/

section RoundTreeSpec

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}
variable {costRes : ℕ → ℕ} {cOpt : ℕ} {costB1 : ℝ → ℕ} {segInc : ℕ}

/-- **One round** (options, Lemma B.1 on `L`, arm choice and closures) as an `RWTree`. -/
lemma roundTree_specQ (O : Oracles k) (hO : OracleSpecs O costRes cOpt costB1 segInc)
    (hyp : B3Hyp V inp) {st : B3St k} (hB : InvB V inp st) (u : ℕ) :
    SpecQ V (fun st' u' => InvA V inp st' ∧ st'.rounds = st.rounds + 1 ∧
      st'.trip = st.trip + (optReqOf inp st).M ∧
      u' ≤ u + cOpt * k * ((optReqOf inp st).M + 1) + costB1 (bL inp)) u (roundTree O inp st) := by
  unfold roundTree
  refine (optStep_specQ O hO hyp hB u).bind (fun oo u1 h1 => ?_)
  refine ((SpecQ.of_spec (hO.b1 V _ (b1_pre hyp hB h1.1)) u1).bind (fun out u2 h2 => ?_))
  refine .pure ⟨afterRound_invA hyp hB h1.1 h2.1, rfl, rfl, ?_⟩
  have := h1.2; have := h2.2
  simp only [b1ReqOf] at *
  omega

/-- The allocation of `Z` satisfies: its pieces partition `Z`, frozen titles get nothing, and every
positive buyer values her own attached grant within `e v_i(S)` of every other grant. -/
def ZFacts (V : Fin k → CakeValuation) (inp : B3Input k) (st : B3St k) (zg : Fin k → Chart) :
    Prop :=
  ChartPart (chartSet st.Z) zg ∧ (∀ f, inp.M₀.symm f ∉ inp.pos → zg f = []) ∧
    ∀ i ∈ inp.pos, ∀ l, (V i).val (chartSet (zg l)) ≤
      (V i).val (chartSet (zg (st.M i))) + inp.e * (V i).val (chartSet st.R)

lemma kpow_bZ (hyp : B3Hyp V inp) (t0 : ℕ) :
    (k : ℝ) ^ (-bZ inp t0) = inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t0) := by
  unfold bZ
  have hρ := rhoR_pos hyp.k_pos hyp.adm.Γ_pos
  exact rpow_neg_logb hyp.k_ge (mul_pos hyp.adm.e_pos (mul_pos hyp.lam_pos (by positivity)))

lemma bZ_pos (hyp : B3Hyp V inp) (t0 : ℕ) : 0 < bZ inp t0 := by
  unfold bZ
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hyp.k_ge
  have hρ := rhoR_pos hyp.k_pos hyp.adm.Γ_pos
  have hρ1 := rhoR_le_one hyp.k_pos hyp.adm.Γ_pos hyp.adm.Γ_le_one
  have hx : 0 < inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t0) :=
    mul_pos hyp.adm.e_pos (mul_pos hyp.lam_pos (by positivity))
  have hx1 : inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t0) < 1 := by
    have h1 : (rhoR k inp.Γ / 2) ^ t0 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 := hyp.e_lam_lt_one
    have h3 : lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t0 ≤ lamR inp.rstar :=
      mul_le_of_le_one_right hyp.lam_pos.le h1
    have := mul_le_mul_of_nonneg_left h3 hyp.adm.e_pos.le
    linarith
  apply div_pos _ (Real.log_pos hk1)
  apply Real.log_pos
  rw [one_div]
  exact (one_lt_inv₀ hx).mpr hx1

lemma rowShortfall_zero_le {G : BipOpenGraph (Fin k) (Fin k)} (M : Fin k ≃ Fin k) (i : Fin k) :
    G.rowShortfall (fun _ _ => (0 : ℝ)) M i ≤ 0 := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_le _ _ (fun l _ => by simp)
  · exact le_rfl

lemma z_pre (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st)
    (hPZ : (inp.pos.filter (fun i => 0 < st.valZ i)).Nonempty) :
    B1Pre V (zReq inp st (inp.pos.filter (fun i => 0 < st.valZ i))) := by
  have hC := hA.common
  refine ⟨hyp.k_ge, bZ_pos hyp _, hC.phys.1 (.inr 0), hPZ, fun i hi => ?_, fun i hi => ?_,
    fun i _ l hl => ?_, fun i hi => ?_⟩
  · have := (Finset.mem_filter.mp hi).2
    rw [hC.valZ] at this; exact this
  · exact Finset.mem_image.mpr ⟨(i, i), Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩
  · obtain ⟨p, hp, hpl⟩ := Finset.mem_image.mp hl
    have hp2 := (Finset.mem_product.mp hp).2
    simp only [zReq, Prod.mk.injEq] at hpl ⊢
    rw [← hpl.2, Equiv.symm_apply_apply]; exact hp2
  · simp only [zReq]
    refine (rowShortfall_zero_le _ _).trans ?_
    have := inv_pow_bigN_pos hyp.k_pos 8
    have h2 := (V i).val_nonneg (chartSet st.Z)
    have h3 : (0 : ℝ) ≤ ((1000 * (k : ℝ)) ^ 8)⁻¹ := by positivity
    positivity

/-- `k^{-b_Z} v_i(Z) ≤ e v_i(S)` (lines 1663–1664). -/
lemma z_accuracy_units (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st) {i : Fin k}
    (hi : i ∈ inp.pos) :
    (k : ℝ) ^ (-bZ inp st.rounds) * (V i).val (chartSet st.Z) ≤
      inp.e * (V i).val (chartSet st.R) := by
  have hC := hA.common
  rw [kpow_bZ hyp]
  have hρ := rhoR_pos hyp.k_pos hyp.adm.Γ_pos
  have hZU : (V i).val (chartSet st.Z) ≤ (V i).val (chartSet inp.U) :=
    (V i).val_mono (hC.phys.isPart.subset (.inr 0))
  have hkb0 : 0 ≤ inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ st.rounds) := by
    have := hyp.adm.e_pos; have := hyp.lam_pos; positivity
  exact Z_accuracy hkb0 hyp.adm.e_pos.le le_rfl hZU ((V i).val_nonneg _) (hA.rows i hi).lowR

lemma zStep_specQ (O : Oracles k) (hO : OracleSpecs O costRes cOpt costB1 segInc)
    (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st) (u : ℕ) :
    SpecQ V (fun zg u' => ZFacts V inp st zg ∧ u' ≤ u + costB1 (bZ inp st.rounds)) u
      (zStep O inp st) := by
  have hC := hA.common
  unfold zStep
  split_ifs with hPZ
  · refine (SpecQ.of_spec (hO.b1 V _ (z_pre hyp hA hPZ)) u).bind (fun out u' h => ?_)
    obtain ⟨hb, hu'⟩ := h
    refine .pure ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · -- reindex the grants along the bijection `l ↦ M'(M⁻¹ l)`
      have hpart := hb.1
      simp only [zReq] at hpart
      let σ : Fin k ≃ Fin k := st.M.symm.trans out.M'
      refine ⟨fun l => hpart.1 _, fun l l' hne => hpart.2.1 _ _ (fun h => hne (σ.injective h)),
        ?_⟩
      rw [← hpart.2.2]
      ext x; simp only [mem_iUnion]
      constructor
      · rintro ⟨l, hx⟩; exact ⟨_, hx⟩
      · rintro ⟨l', hx⟩
        refine ⟨σ.symm l', ?_⟩
        show x ∈ chartSet (out.grant (σ (σ.symm l')))
        rw [Equiv.apply_symm_apply]; exact hx
    · intro f hf
      have hj : st.M.symm f ∉ inp.pos.filter (fun i => 0 < st.valZ i) := fun h =>
        hf ((symm_mem_pos_iff hC f).mp (Finset.mem_filter.mp h).1)
      have hM' : out.M' (st.M.symm f) = f := by
        rw [hb.2.2.1 _ hj]; simp [zReq]
      show out.grant (out.M' (st.M.symm f)) = []
      rw [hM']
      exact hb.2.1 f (by simpa [zReq] using hj)
    · intro i hi l
      by_cases hiZ : i ∈ inp.pos.filter (fun i => 0 < st.valZ i)
      · have hacc := z_accuracy_units hyp hA hi
        have hsf := hb.2.2.2.2.2.1 i hiZ
        simp only [zReq] at hsf
        show (V i).val (chartSet (out.grant (out.M' (st.M.symm l)))) ≤
          (V i).val (chartSet (out.grant (out.M' (st.M.symm (st.M i))))) + _
        rw [Equiv.symm_apply_apply]
        by_cases hjZ : st.M.symm l ∈ inp.pos.filter (fun i => 0 < st.valZ i)
        · -- a rival grant read in the complete graph on the positive readers of `Z`
          have hedge := hb.2.2.2.1 _ hjZ
          simp only [zReq, zGraph] at hedge
          obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hedge
          have hp2 := (Finset.mem_product.mp hp).2
          have hopen : (i, out.M' (st.M.symm l)) ∈ (zGraph st (inp.pos.filter
              (fun i => 0 < st.valZ i))).edges := by
            refine Finset.mem_image.mpr ⟨(i, p.2), Finset.mem_product.mpr ⟨hiZ, hp2⟩, ?_⟩
            show (i, st.M p.2) = (i, out.M' (st.M.symm l))
            rw [show st.M p.2 = out.M' (st.M.symm l) from congrArg Prod.snd hpe]
          have h1 := BipOpenGraph.sub_le_rowShortfall
            (fun i' l' => (0 : ℝ) + out.val i' l') out.M' hopen
          simp only [zero_add] at h1 hsf
          rw [hb.2.2.2.2.1, hb.2.2.2.2.1] at h1
          have h2 : (zGraph st (inp.pos.filter (fun i => 0 < st.valZ i))).rowShortfall
              (fun i' l' => out.val i' l') out.M' i ≤
              (k : ℝ) ^ (-bZ inp st.rounds) * (V i).val (chartSet st.Z) := hsf
          linarith
        · have hM' : out.M' (st.M.symm l) = l := by
            rw [hb.2.2.1 _ hjZ]; simp [zReq]
          rw [hM', hb.2.1 l (by simpa [zReq] using hjZ)]
          simp only [chartSet_nil, CakeValuation.val_empty]
          have := (V i).val_nonneg (chartSet (out.grant (out.M' i)))
          have := (V i).val_nonneg (chartSet st.R)
          have := hyp.adm.e_pos
          positivity
      · have hZ0 : (V i).val (chartSet st.Z) = 0 := by
          have h1 : ¬ 0 < st.valZ i := fun h => hiZ (Finset.mem_filter.mpr ⟨hi, h⟩)
          rw [hC.valZ] at h1
          exact le_antisymm (not_lt.mp h1) ((V i).val_nonneg _)
        have hsub : ∀ l', chartSet (out.grant l') ⊆ chartSet st.Z := fun l' => by
          have := hb.1.isPart.subset l'; simpa [zReq] using this
        have h1 := (V i).val_mono (hsub (out.M' (st.M.symm l)))
        have h2 := (V i).val_nonneg (chartSet (out.grant (out.M' (st.M.symm (st.M i)))))
        have h3 := mul_nonneg hyp.adm.e_pos.le ((V i).val_nonneg (chartSet st.R))
        show (V i).val (chartSet (out.grant (out.M' (st.M.symm l)))) ≤ _
        linarith
    · exact hu'
  · -- every positive reader is null on `Z`
    have hnull : ∀ i ∈ inp.pos, (V i).val (chartSet st.Z) = 0 := by
      intro i hi
      have h1 : ¬ 0 < st.valZ i := fun h => hPZ ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      rw [hC.valZ] at h1
      exact le_antisymm (not_lt.mp h1) ((V i).val_nonneg _)
    obtain ⟨i₀, hi₀⟩ := hyp.pos_ne
    have hdef : zDefault inp st = some (st.M (inp.pos.min' hyp.pos_ne)) := by
      simp [zDefault, hyp.pos_ne]
    refine .pure ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, Nat.le_add_right _ _⟩
    · intro l; dsimp only; split_ifs
      · exact hC.phys.1 (.inr 0)
      · exact chartValid_nil
    · intro l l' hne
      dsimp only
      split_ifs with h1 h2
      · rw [h1] at h2; exact absurd (Option.some.inj h2) hne
      · simp
      · simp
      · simp
    · ext x; simp only [mem_iUnion]
      constructor
      · rintro ⟨l, hx⟩
        split_ifs at hx
        · exact hx
        · simp at hx
      · intro hx
        refine ⟨st.M (inp.pos.min' hyp.pos_ne), ?_⟩
        simp only [hdef, ite_true]; exact hx
    · intro f hf
      dsimp only
      rw [hdef]
      have hne : st.M (inp.pos.min' hyp.pos_ne) ≠ f := by
        intro h
        apply hf
        rw [← symm_mem_pos_iff hC f, ← h, Equiv.symm_apply_apply]
        exact Finset.min'_mem _ _
      simp [hne]
    · intro i hi l
      have hsub : ∀ l', chartSet (if zDefault inp st = some l' then st.Z else []) ⊆
          chartSet st.Z := fun l' => by split_ifs <;> simp
      have h1 := (V i).val_mono (hsub l)
      have h2 := (V i).val_nonneg (chartSet (if zDefault inp st = some (st.M i) then st.Z else []))
      have h3 := mul_nonneg hyp.adm.e_pos.le ((V i).val_nonneg (chartSet st.R))
      rw [hnull i hi] at h1
      linarith

end RoundTreeSpec

/-! ### 11.15 Finishing and the final guarantees (lines 1661–1682) -/

section Finish

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}
variable {costRes : ℕ → ℕ} {cOpt : ℕ} {costB1 : ℝ → ℕ} {segInc : ℕ}

/-- The pieces of the output: the new holdings of the titles and the two child banks. -/
def outFam (out : B3Out k) : Fin k ⊕ Bool → Chart
  | .inl l => out.H l
  | .inr true => out.Cplus
  | .inr false => out.Cminus

/-- The child bank of side `σ`. -/
def childOf (out : B3Out k) (σ : Bool) : Chart := if σ then out.Cplus else out.Cminus

/-- The final score of title `l` in row `i`: its old holding plus everything it received. -/
noncomputable def finalScore (V : Fin k → CakeValuation) (inp : B3Input k) (out : B3Out k)
    (i l : Fin k) : ℝ :=
  inp.A₀ i l + (V i).val (chartSet (out.H l))

/-- **The guarantees in a positive row** (lines 1668–1678): the final matched title is within
`[e/(ρ - e) + e] v_i(S)` of every open title, beats every comparison closed in the division and every
frozen title by more than `v_i(S)` (so these guards cover the whole opposite child bank), the own child
bank is worth at least `v_i(S)/k` and the final regret meets the next entrance tolerance, and every
title received only cake of `U \ S`. -/
structure B3RowPost (V : Fin k → CakeValuation) (inp : B3Input k) (out : B3Out k) (i : Fin k) :
    Prop where
  open_regret : ∀ l, (i, l) ∈ out.G.edges →
    finalScore V inp out i l ≤
      finalScore V inp out i (out.M i) + κOf inp * (V i).val (chartSet out.S)
  closed_margin : ∀ l, (i, l) ∈ inp.G₀.edges → (i, l) ∉ out.G.edges →
    finalScore V inp out i l + (V i).val (chartSet out.S) < finalScore V inp out i (out.M i)
  frozen_margin : ∀ f, inp.M₀.symm f ∉ inp.pos →
    finalScore V inp out i f + (V i).val (chartSet out.S) < finalScore V inp out i (out.M i)
  child_value : (V i).val (chartSet out.S) / k ≤ (V i).val (chartSet (childOf out (inp.side i)))
  child_regret : κOf inp * (V i).val (chartSet out.S) ≤
    inp.τnext * (V i).val (chartSet (childOf out (inp.side i)))
  cross_guard : ∀ l, (i, l) ∈ inp.G₀.edges →
    (∃ j ∈ inp.pos, (j, l) ∈ out.G.edges ∧ inp.side j ≠ inp.side i) →
    finalScore V inp out i l + (V i).val (chartSet (childOf out (!inp.side i))) <
      finalScore V inp out i (out.M i)
  new_cake : ∀ l, inp.A₀ i l ≤ finalScore V inp out i l ∧
    finalScore V inp out i l + (V i).val (chartSet out.S) ≤
      inp.A₀ i l + (V i).val (chartSet inp.U)

/-- **The postcondition of the division of Section B.3.** -/
structure B3Post (V : Fin k → CakeValuation) (inp : B3Input k) (costRes : ℕ → ℕ) (cOpt : ℕ)
    (costB1 : ℝ → ℕ) (out : B3Out k) (u : ℕ) : Prop where
  phys : ChartPart (chartSet inp.U) (outFam out)
  S_eq : chartSet out.S = chartSet out.Cplus ∪ chartSet out.Cminus
  M_fix : ∀ i, i ∉ inp.pos → out.M i = inp.M₀ i
  M_open : ∀ i ∈ inp.pos, (i, out.M i) ∈ out.G.edges
  G_sub : out.G.edges ⊆ inp.G₀.edges
  not_mixed : ∀ l, ∀ i ∈ inp.pos, ∀ j ∈ inp.pos, (i, l) ∈ out.G.edges → (j, l) ∈ out.G.edges →
    inp.side i = inp.side j
  rows : ∀ i ∈ inp.pos, B3RowPost V inp out i
  null_rows : ∀ i, i ∉ inp.pos → ∀ l, (V i).val (chartSet (out.H l)) = 0
  rounds_sq : out.rounds ≤ k ^ 2
  rounds_log : out.rounds ≤ 4 * Nat.log 2 k + 4
  triples : out.trip + 2 * out.G.edges.card ≤ 2 * inp.G₀.edges.card
  queries : u ≤ costRes inp.refundTitles.card + (out.rounds - 1) * costRes 0 +
    out.rounds * costB1 (bL inp) + cOpt * k * (out.trip + out.rounds) +
    costB1 (bZ inp out.rounds) + k * k

lemma not_mixed_of {st : B3St k} (hnm : ¬ AnyMixed inp st) (l : Fin k) {i j : Fin k}
    (hi : i ∈ inp.pos) (hj : j ∈ inp.pos) (hil : (i, l) ∈ st.G.edges) (hjl : (j, l) ∈ st.G.edges) :
    inp.side i = inp.side j := by
  by_contra hne
  apply hnm
  refine ⟨l, ?_, ?_⟩
  · cases hsi : inp.side i
    · exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hsi, hil⟩⟩
    · have hsj : inp.side j = false := by
        cases h : inp.side j
        · rfl
        · exact absurd (hsi.trans h.symm) hne
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hsj, hjl⟩⟩
  · cases hsi : inp.side i
    · have hsj : inp.side j = true := by
        cases h : inp.side j
        · exact absurd (hsi.trans h.symm) hne
        · rfl
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hsj, hjl⟩⟩
    · exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hsi, hil⟩⟩

lemma childOf_finalOut (st : B3St k) (zg shares : Fin k → Chart) (σ : Bool) :
    childOf (finalOut inp st zg shares) σ = childBank (srt inp.pos) inp.side shares σ := by
  cases σ <;> rfl

lemma finish_post (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st)
    (hnm : ¬ AnyMixed inp st) {zg : Fin k → Chart} (hz : ZFacts V inp st zg)
    {shares : Fin k → Chart}
    (hsh : PropPost V (srt inp.pos) st.R
      (fun i => (V i).val (chartSet st.R) / (srt inp.pos).length) shares)
    {u : ℕ} (hu : u ≤ costRes inp.refundTitles.card + (st.rounds - 1) * costRes 0 +
      st.rounds * costB1 (bL inp) + cOpt * k * (st.trip + st.rounds) +
      costB1 (bZ inp st.rounds) + k * k) :
    B3Post V inp costRes cOpt costB1 (finalOut inp st zg shares) u := by
  have hC := hA.common
  have hslot := hC.phys
  have hT : chartSet st.T = ∅ := by rw [hA.T_nil, chartSet_nil]
  have hL : chartSet st.L = ∅ := by rw [hA.L_nil, chartSet_nil]
  have hzsubZ : ∀ l, chartSet (zg l) ⊆ chartSet st.Z := fun l => hz.1.isPart.subset l
  have hcb := childBanks_partition hsh inp.side
  have hcbsub : ∀ σ, chartSet (childBank (srt inp.pos) inp.side shares σ) ⊆ chartSet st.R :=
    fun σ => by rw [← hcb.2]; cases σ
                · exact subset_union_right
                · exact subset_union_left
  have hHZ : ∀ l l', Disjoint (chartSet (st.H l)) (chartSet (zg l')) := fun l l' =>
    (hslot.2.1 (.inl l) (.inr 0) (by simp)).mono_right (hzsubZ l')
  have hHR : ∀ l, Disjoint (chartSet (st.H l)) (chartSet st.R) := fun l =>
    hslot.2.1 (.inl l) (.inr 2) (by simp)
  have hZR : Disjoint (chartSet st.Z) (chartSet st.R) := hslot.2.1 (.inr 0) (.inr 2) (by simp)
  have hpos_len : (srt inp.pos).length = inp.pos.card := length_srt _
  have hpos1 : 1 ≤ inp.pos.card := Finset.card_pos.mpr hyp.pos_ne
  have hposk : inp.pos.card ≤ k := (Finset.card_le_univ _).trans (by simp)
  -- the final scores
  have hF : ∀ i l, finalScore V inp (finalOut inp st zg shares) i l =
      st.A i l + (V i).val (chartSet (zg l)) := by
    intro i l
    simp only [finalScore, finalOut, chartSet_append]
    rw [(V i).val_union_disjoint (hHZ l l) (measurableSet_chartSet _), hC.A_eq]
    ring
  have hHZU : ∀ l, chartSet (st.H l) ∪ chartSet (zg l) ⊆ chartSet inp.U := fun l =>
    union_subset (hslot.isPart.subset (.inl l)) ((hzsubZ l).trans (hslot.isPart.subset (.inr 0)))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun i hi => hC.M_fix i hi, hC.M_open, hC.G_sub,
    fun l i hi j hj hil hjl => not_mixed_of hnm l hi hj hil hjl, ?_, ?_, hA.rounds_sq,
    hC.rounds_log, ?_, hu⟩
  · -- validity of the output pieces
    intro τ
    rcases τ with l | σ
    · exact chartValid_append (hslot.1 (.inl l)) (hz.1.1 l) (hHZ l l)
    · cases σ
      · exact childBank_valid (srt_nodup _) hsh inp.side false
      · exact childBank_valid (srt_nodup _) hsh inp.side true
  · -- disjointness of the output pieces
    intro τ τ' hne
    rcases τ with l | σ <;> rcases τ' with l' | σ'
    · have hll : l ≠ l' := fun h => hne (h ▸ rfl)
      simp only [outFam, finalOut, chartSet_append]
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
        ⟨hslot.2.1 (.inl l) (.inl l') (by simpa using hll), hHZ l l'⟩,
        Set.disjoint_union_right.mpr ⟨(hHZ l' l).symm, hz.1.2.1 l l' hll⟩⟩
    · simp only [outFam, finalOut, chartSet_append]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · cases σ' <;> exact (hHR l).mono_right (hcbsub _)
      · cases σ' <;> exact (hZR.mono (hzsubZ l) (hcbsub _))
    · simp only [outFam, finalOut, chartSet_append]
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · cases σ <;> exact ((hHR l').mono_right (hcbsub _)).symm
      · cases σ <;> exact (hZR.mono (hzsubZ l') (hcbsub _)).symm
    · have hσ : σ ≠ σ' := fun h => hne (h ▸ rfl)
      cases σ <;> cases σ'
      · exact absurd rfl hσ
      · exact hcb.1.symm
      · exact hcb.1
      · exact absurd rfl hσ
  · -- the output pieces cover `U`
    rw [← hslot.2.2]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨τ, hx⟩
      rcases τ with l | σ
      · simp only [outFam, finalOut, chartSet_append, mem_union] at hx
        rcases hx with hx | hx
        · exact ⟨.inl l, hx⟩
        · exact ⟨.inr 0, hzsubZ l hx⟩
      · refine ⟨.inr 2, ?_⟩
        cases σ
        · exact hcbsub false hx
        · exact hcbsub true hx
    · rintro ⟨τ, hx⟩
      rcases τ with l | j
      · exact ⟨.inl l, by simp only [outFam, finalOut, chartSet_append]; exact Or.inl hx⟩
      · fin_cases j
        · have : x ∈ ⋃ l, chartSet (zg l) := by rw [hz.1.2.2]; exact hx
          obtain ⟨l, hl⟩ := mem_iUnion.mp this
          exact ⟨.inl l, by simp only [outFam, finalOut, chartSet_append]; exact Or.inr hl⟩
        · simp only [slots, hT] at hx; exact hx.elim
        · have : x ∈ chartSet (childBank (srt inp.pos) inp.side shares true) ∪
              chartSet (childBank (srt inp.pos) inp.side shares false) := by
            rw [hcb.2]; exact hx
          rcases this with h | h
          · exact ⟨.inr true, h⟩
          · exact ⟨.inr false, h⟩
        · simp only [slots, hL] at hx; exact hx.elim
  · -- `S` is the union of the child banks
    exact hcb.2.symm
  · -- the rows
    intro i hi
    have hrow := hA.rows i hi
    have hRnn0 : 0 ≤ (V i).val (chartSet st.R) := (V i).val_nonneg _
    have hκ0 := κOf_nonneg hyp
    have he0 := hyp.adm.e_pos.le
    have hzacc : ∀ l, (V i).val (chartSet (zg l)) ≤
        (V i).val (chartSet (zg (st.M i))) + inp.e * (V i).val (chartSet st.R) := hz.2.2 i hi
    have hz0 : ∀ l, 0 ≤ (V i).val (chartSet (zg l)) := fun l => (V i).val_nonneg _
    have hregret : ∀ l, (i, l) ∈ st.G.edges →
        st.A i l ≤ st.A i (st.M i) + inp.e / (rhoR k inp.Γ - inp.e) * (V i).val (chartSet st.R) :=
      fun l hl => le_of_rowShortfall_le hl hrow.regret
    have hclosed : ∀ l, (i, l) ∈ inp.G₀.edges → (i, l) ∉ st.G.edges →
        st.A i l + (V i).val (chartSet (zg l)) + (V i).val (chartSet st.R) <
          st.A i (st.M i) + (V i).val (chartSet (zg (st.M i))) := by
      intro l hl hl'
      -- a maximum among the initially open titles is still open
      set O := inp.G₀.neighbors i with hO
      set Cl := O.filter (fun w => (i, w) ∉ st.G.edges) with hCl
      have hwit : ∀ w ∈ Cl, ∃ w', (i, w') ∈ inp.G₀.edges ∧
          st.A i w + (1 + κOf inp) * (V i).val (chartSet st.R) < st.A i w' := fun w hw => by
        have := Finset.mem_filter.mp hw
        exact hrow.closedW w (BipOpenGraph.mem_neighbors.mp this.1) this.2
      let wf : Fin k → Fin k := fun w => if h : w ∈ Cl then Classical.choose (hwit w h) else w
      have hwf : ∀ w ∈ Cl, wf w ∈ O ∧ st.A i w < st.A i (wf w) := by
        intro w hw
        have hspec := Classical.choose_spec (hwit w hw)
        simp only [wf, hw, ↓reduceDIte]
        refine ⟨BipOpenGraph.mem_neighbors.mpr hspec.1, ?_⟩
        nlinarith [hspec.2]
      have hOne : O.Nonempty := ⟨st.M i, BipOpenGraph.mem_neighbors.mpr (hC.G_sub (hC.M_open i hi))⟩
      obtain ⟨lstar, hlO, hlCl, hmax⟩ := max_open_remains_open O Cl (st.A i) wf hwf hOne
      have hlopen : (i, lstar) ∈ st.G.edges := by
        by_contra h
        exact hlCl (Finset.mem_filter.mpr ⟨hlO, h⟩)
      obtain ⟨w, hw, hlt⟩ := hrow.closedW l hl hl'
      have h1 := hmax w (BipOpenGraph.mem_neighbors.mpr hw)
      have h2 := hregret lstar hlopen
      have h3 := hzacc l
      unfold κOf at hlt
      nlinarith
    refine ⟨fun l hl => ?_, fun l hl hl' => ?_, fun f hf => ?_, ?_, ?_, fun l hl hj => ?_,
      fun l => ?_⟩
    · -- open titles
      rw [hF, hF]
      dsimp only [finalOut]
      have h1 := hregret l hl
      have h2 := hzacc l
      show _ ≤ _ + κOf inp * (V i).val (chartSet st.R)
      unfold κOf
      nlinarith
    · rw [hF, hF]; dsimp only [finalOut]; exact hclosed l hl hl'
    · -- frozen titles
      rw [hF, hF, hz.2.1 f hf]
      dsimp only [finalOut]
      simp only [chartSet_nil, CakeValuation.val_empty, add_zero]
      have h1 := hrow.frozen f hf
      have h2 : (V i).val (chartSet st.R) ≤ (1 + κOf inp + 2 * inp.e) * (V i).val (chartSet st.R) := by nlinarith
      have h3 := hz0 (st.M i)
      show st.A i f + (V i).val (chartSet st.R) < st.A i (st.M i) + _
      linarith
    · -- the own child bank
      rw [childOf_finalOut]
      have := childBank_value (k := k) hsh (by rw [hpos_len]; exact hpos1)
        (by rw [hpos_len]; exact hposk) inp.side (mem_srt.mpr hi)
      exact this
    · rw [childOf_finalOut]
      have hcv := childBank_value (k := k) hsh (by rw [hpos_len]; exact hpos1)
        (by rw [hpos_len]; exact hposk) inp.side (mem_srt.mpr hi)
      exact child_entrance_regret hyp.adm hRnn0 hcv
    · -- cross-side guards
      obtain ⟨j, hj, hjl, hside⟩ := hj
      have hil : (i, l) ∉ st.G.edges := fun h => hside (not_mixed_of hnm l hj hi hjl h)
      have h1 := hclosed l hl hil
      have h2 : (V i).val (chartSet (childOf (finalOut inp st zg shares) (!inp.side i))) ≤
          (V i).val (chartSet st.R) := by
        rw [childOf_finalOut]; exact (V i).val_mono (hcbsub _)
      rw [hF, hF]
      dsimp only [finalOut] at h2 ⊢
      linarith
    · -- only cake of `U \ S` reached the titles
      refine ⟨?_, ?_⟩
      · simp only [finalScore]; have := (V i).val_nonneg (chartSet ((finalOut inp st zg shares).H l))
        linarith
      · simp only [finalScore, finalOut, chartSet_append]
        have hdisj : Disjoint (chartSet (st.H l) ∪ chartSet (zg l)) (chartSet st.R) :=
          Set.disjoint_union_left.mpr ⟨hHR l, hZR.mono_left (hzsubZ l)⟩
        have hRU : chartSet st.R ⊆ chartSet inp.U := hslot.isPart.subset (.inr 2)
        have h1 := (V i).val_mono (union_subset (hHZU l) hRU)
        rw [(V i).val_union_disjoint hdisj (measurableSet_chartSet _)] at h1
        show _ + (V i).val (chartSet st.R) ≤ _
        linarith
  · -- null rows
    intro i hi l
    have hU0 : (V i).val (chartSet inp.U) = 0 :=
      le_antisymm (not_lt.mp (fun h => hi ((hyp.pos_iff i).mpr h))) ((V i).val_nonneg _)
    have := (V i).val_mono (show chartSet ((finalOut inp st zg shares).H l) ⊆ chartSet inp.U by
      simp only [finalOut, chartSet_append]; exact hHZU l)
    exact le_antisymm (hU0 ▸ this) ((V i).val_nonneg _)
  · -- triples
    have := hC.charge
    show st.trip + 2 * st.G.edges.card ≤ 2 * inp.G₀.edges.card
    omega

lemma finish_specQ (O : Oracles k) (hO : OracleSpecs O costRes cOpt costB1 segInc)
    (hyp : B3Hyp V inp) {st : B3St k} (hA : InvA V inp st) (hnm : ¬ AnyMixed inp st) (u : ℕ)
    (hu : u ≤ costRes inp.refundTitles.card + (st.rounds - 1) * costRes 0 +
      st.rounds * costB1 (bL inp) + cOpt * k * (st.trip + st.rounds)) :
    SpecQ V (B3Post V inp costRes cOpt costB1) u (finishTree O inp st) := by
  unfold finishTree
  refine (zStep_specQ O hO hyp hA u).bind (fun zg u1 h1 => ?_)
  have hR : ChartValid st.R := hA.common.phys.1 (.inr 2)
  have hne : srt inp.pos ≠ [] := by
    intro h
    have h1 := length_srt inp.pos
    rw [h, List.length_nil] at h1
    have h2 := Finset.card_pos.mpr hyp.pos_ne
    omega
  have hspec := propDivAux_spec V (srt inp.pos).length (srt inp.pos) st.R st.valRsegs
    (fun i => (V i).val (chartSet st.R) / (srt inp.pos).length) le_rfl (srt_nodup _) hne hR
    (fun i _ => hA.valRsegs i) (fun i _ => by
      have hpos : (0 : ℝ) < (srt inp.pos).length := by
        have := List.length_pos_of_ne_nil hne; exact_mod_cast this
      rw [mul_div_cancel₀ _ hpos.ne'])
  refine (SpecQ.of_spec hspec u1).bind (fun shares u2 h2 => .pure (finish_post hyp hA hnm h1.1 h2.1 ?_))
  have hlen : (srt inp.pos).length ≤ k := by
    rw [length_srt]; exact (Finset.card_le_univ _).trans (by simp)
  have : (srt inp.pos).length * (srt inp.pos).length ≤ k * k := Nat.mul_le_mul hlen hlen
  have := h1.2; have := h2.2
  omega

end Finish

/-! ### 11.16 The full division of Section B.3 -/

section MainTheorem

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}
variable {costRes : ℕ → ℕ} {cOpt : ℕ} {costB1 : ℝ → ℕ} {segInc : ℕ}

lemma loop_specQ (O : Oracles k) (hO : OracleSpecs O costRes cOpt costB1 segInc)
    (hyp : B3Hyp V inp) :
    ∀ (fuel : ℕ) (st : B3St k) (u : ℕ), InvA V inp st →
      st.rounds + fuel = 4 * Nat.log 2 k + 5 →
      u ≤ costRes inp.refundTitles.card + (st.rounds - 1) * costRes 0 +
        st.rounds * costB1 (bL inp) + cOpt * k * (st.trip + st.rounds) →
      SpecQ V (B3Post V inp costRes cOpt costB1) u (loopTree O inp fuel st)
  | 0, st, u, hA, hr, _ => by
      have := hA.common.rounds_log
      omega
  | fuel + 1, st, u, hA, hr, hu => by
      unfold loopTree
      split_ifs with hmix
      · refine (SpecQ.of_spec (hO.res V _ (later_pre hyp hA.common)) u).bind
          (fun res u1 h1 => ?_)
        refine (roundTree_specQ O hO hyp (later_invB hyp hA hmix h1.1) u1).bind
          (fun st' u2 h2 => ?_)
        obtain ⟨hA', hr', ht', hu2⟩ := h2
        have hr'' : st'.rounds = st.rounds + 1 := hr'
        have ht'' : st'.trip = st.trip + (optReqOf inp (withReserves st res st.valR)).M := ht'
        refine loop_specQ O hO hyp fuel st' u2 hA' (by omega) ?_
        have hu1 : u1 ≤ u + costRes 0 := by
          have := h1.2; simpa [laterReq] using this
        have hpos := hA.rounds_pos
        rw [hr'', ht'']
        have e1 : (st.rounds + 1 - 1) * costRes 0 = (st.rounds - 1) * costRes 0 + costRes 0 := by
          rw [Nat.add_sub_cancel, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        have e2 : (st.rounds + 1) * costB1 (bL inp) =
            st.rounds * costB1 (bL inp) + costB1 (bL inp) := by ring
        have e3 : cOpt * k * (st.trip + (optReqOf inp (withReserves st res st.valR)).M +
            (st.rounds + 1)) = cOpt * k * (st.trip + st.rounds) +
            cOpt * k * ((optReqOf inp (withReserves st res st.valR)).M + 1) := by ring
        omega
      · exact finish_specQ O hO hyp hA hmix u hu

/-- **The division of Section B.3** (lines 1588–1682), composed in `RWTree` from the Lemma A.5
and Lemma B.1 subroutine specifications. Along every legal execution, the procedure issues only
valid queries and terminates; the output allocates the whole of `U` to the titles and the two child
banks, leaves no title mixed, and satisfies the row guarantees of `B3RowPost`. It runs
`t0 ≤ min(k^2, 4⌊log₂ k⌋ + 4)` rounds, forms at most `2 e_cl` triples where `e_cl` is the number of
comparisons closed, and uses at most
`costRes(|refunds|) + (t0 - 1) costRes(0) + t0 · costB1(b_L) + cOpt k (2 e_cl + t0) + costB1(b_Z) + k^2`
queries. -/
theorem b3_specQ (O : Oracles k) (hO : OracleSpecs O costRes cOpt costB1 segInc)
    (hyp : B3Hyp V inp) : SpecQ V (B3Post V inp costRes cOpt costB1) 0 (b3Tree O inp) := by
  unfold b3Tree
  refine (SpecQ.of_spec (hO.res V _ (prep_pre hyp)) 0).bind (fun res u1 h1 => ?_)
  refine (roundTree_specQ O hO hyp (prep_invB hyp h1.1) u1).bind (fun st1 u2 h2 => ?_)
  obtain ⟨hA, hr, ht, hu2⟩ := h2
  have hr' : st1.rounds = 1 := by rw [hr]; rfl
  have ht' : st1.trip = (optReqOf inp (withReserves (initSt inp) res
      (fun i => lamR inp.rstar * inp.valU i))).M := by rw [ht]; simp [withReserves, initSt]
  refine loop_specQ O hO hyp _ st1 u2 hA (by omega) ?_
  have hu1 : u1 ≤ costRes inp.refundTitles.card := by
    have := h1.2; simpa [prepReq] using this
  rw [hr', ht']
  simp only [Nat.sub_self, zero_mul, add_zero, one_mul]
  have e3 : cOpt * k * ((optReqOf inp (withReserves (initSt inp) res
      (fun i => lamR inp.rstar * inp.valU i))).M + 1) = cOpt * k * ((optReqOf inp
      (withReserves (initSt inp) res (fun i => lamR inp.rstar * inp.valU i))).M + 1) := rfl
  omega

/-- The number of comparisons closed in the division. -/
def eCl (inp : B3Input k) (out : B3Out k) : ℕ := inp.G₀.edges.card - out.G.edges.card

/-- **Amortized query count** (lines 1651–1655, 1678–1682): the triples cost `O(k e_cl)`. -/
theorem b3_queries_amortized {out : B3Out k} {u : ℕ}
    (h : B3Post V inp costRes cOpt costB1 out u) :
    out.trip ≤ 2 * eCl inp out ∧
      u ≤ costRes inp.refundTitles.card + (out.rounds - 1) * costRes 0 +
        out.rounds * costB1 (bL inp) + cOpt * k * (2 * eCl inp out + out.rounds) +
        costB1 (bZ inp out.rounds) + k * k := by
  have ht := h.triples
  have hle : out.G.edges.card ≤ inp.G₀.edges.card := Finset.card_le_card h.G_sub
  have htrip : out.trip ≤ 2 * eCl inp out := by unfold eCl; omega
  refine ⟨htrip, h.queries.trans ?_⟩
  have : cOpt * k * (out.trip + out.rounds) ≤ cOpt * k * (2 * eCl inp out + out.rounds) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma bZ_mono (hyp : B3Hyp V inp) {t t' : ℕ} (htt : t ≤ t') : bZ inp t ≤ bZ inp t' := by
  unfold bZ
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hyp.k_ge
  have hlogk := Real.log_pos hk1
  have hρ := rhoR_pos hyp.k_pos hyp.adm.Γ_pos
  have hρ1 := rhoR_le_one hyp.k_pos hyp.adm.Γ_pos hyp.adm.Γ_le_one
  apply div_le_div_of_nonneg_right _ hlogk.le
  apply Real.log_le_log
  · have : 0 < inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t) :=
      mul_pos hyp.adm.e_pos (mul_pos hyp.lam_pos (by positivity))
    positivity
  · have h1 : (rhoR k inp.Γ / 2) ^ t' ≤ (rhoR k inp.Γ / 2) ^ t :=
      pow_le_pow_of_le_one (by positivity) (by linarith) htt
    have hpos : 0 < inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t') :=
      mul_pos hyp.adm.e_pos (mul_pos hyp.lam_pos (by positivity))
    have h2 : inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t') ≤
        inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ t) := by
      have := mul_le_mul_of_nonneg_left h1 hyp.lam_pos.le
      exact mul_le_mul_of_nonneg_left this hyp.adm.e_pos.le
    rw [one_div, one_div]
    exact inv_anti₀ hpos h2

/-- **The division as a Robertson–Webb query tree with a uniform worst-case budget**: with a
monotone Lemma B.1 cost, the closed comparisons `e_cl ≤ k^2` and the round bound
`t0 ≤ 4⌊log₂ k⌋ + 4` give a worst-case budget, so `b3Tree` satisfies `RWTree.Spec`. -/
theorem b3_spec (O : Oracles k) (hO : OracleSpecs O costRes cOpt costB1 segInc)
    (hmono : ∀ b b', b ≤ b' → costB1 b ≤ costB1 b') (hyp : B3Hyp V inp) :
    RWTree.Spec V (fun out => ∃ u, B3Post V inp costRes cOpt costB1 out u)
      (costRes inp.refundTitles.card + (4 * Nat.log 2 k + 3) * costRes 0 +
        (4 * Nat.log 2 k + 4) * costB1 (bL inp) + cOpt * k * (2 * k ^ 2 + 4 * Nat.log 2 k + 4) +
        costB1 (bZ inp (4 * Nat.log 2 k + 4)) + k * k) (b3Tree O inp) := by
  apply SpecQ.to_spec
  refine (b3_specQ O hO hyp).mono (fun out u h => ⟨⟨u, h⟩, ?_⟩)
  have hq := h.queries
  have hr := h.rounds_log
  have ht := h.triples
  have hG : inp.G₀.edges.card ≤ k ^ 2 := by
    have := Finset.card_le_univ inp.G₀.edges
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    nlinarith
  have h1 : (out.rounds - 1) * costRes 0 ≤ (4 * Nat.log 2 k + 3) * costRes 0 :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : out.rounds * costB1 (bL inp) ≤ (4 * Nat.log 2 k + 4) * costB1 (bL inp) :=
    Nat.mul_le_mul_right _ hr
  have h3 : cOpt * k * (out.trip + out.rounds) ≤ cOpt * k * (2 * k ^ 2 + 4 * Nat.log 2 k + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : costB1 (bZ inp out.rounds) ≤ costB1 (bZ inp (4 * Nat.log 2 k + 4)) :=
    hmono _ _ (bZ_mono hyp hr)
  omega

end MainTheorem

/-! ### 11.17 The query bound `O(k e_cl + k^{45/16} log²(2k))` (lines 1678–1682) -/

section QueryBound

variable {k : ℕ} {V : Fin k → CakeValuation} {inp : B3Input k}
variable {costRes : ℕ → ℕ} {cOpt : ℕ} {costB1 : ℝ → ℕ}

lemma natLog_le_log (hk : 1 ≤ k) : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at h3

/-- `ρ` is inverse-polynomial when `Γ` is: `log(2/ρ) ≤ c_ρ log k` (lines 1599–1601). -/
lemma log_two_div_rho_le (hk : 2 ≤ k) {Γ cΓ : ℝ} (hΓ0 : 0 < Γ)
    (hΓ : (k : ℝ) ^ (-cΓ) ≤ Γ) :
    Real.log (2 / rhoR k Γ) ≤
      ((Real.log 200 + 40 * Real.log 1000) / Real.log 2 + 42 + cΓ) * Real.log k := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρeq : 2 / rhoR k Γ = 200 * (1000 : ℝ) ^ 40 * (k : ℝ) ^ 42 * Γ⁻¹ := by
    unfold rhoR hR alphaR
    rw [bigN_eq]
    field_simp
    ring
  rw [hρeq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_inv]
  have hΓlog : -Real.log Γ ≤ cΓ * Real.log k := by
    have := Real.log_le_log (by positivity) hΓ
    rw [Real.log_rpow hkpos] at this
    linarith
  have hconst : Real.log 200 + 40 * Real.log 1000 ≤
      (Real.log 200 + 40 * Real.log 1000) / Real.log 2 * Real.log k := by
    have h0 : 0 ≤ Real.log 200 + 40 * Real.log 1000 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 200 by norm_num)
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1000 by norm_num)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogk h0
  push_cast
  nlinarith

/-- **The total query bound** (lines 1678–1682). Suppose Lemma B.1 costs at most
`C_B (b + 1) k^{45/16} log(2k)`, the first reserve rounding (with its `O(H + 1)` refund labels)
costs at most `C_R k^2 log²(2k)` and later ones at most `C_R k^2 log(2k)`, and `eλ` and `ρ` are
inverse-polynomial: `log(1/(eλ)) ≤ c_L log k` and `log(2/ρ) ≤ c_R log k`. Then the division uses at
most `C (k e_cl + k^{45/16} log²(2k))` queries for an explicit constant `C`. -/
theorem b3_queries_bigO (hyp : B3Hyp V inp) {out : B3Out k} {u : ℕ}
    (h : B3Post V inp costRes cOpt costB1 out u) {CR CB cL cR : ℝ}
    (hCR : 0 ≤ CR) (hCB : 0 ≤ CB) (hcL : 0 ≤ cL) (hcR : 0 ≤ cR)
    (hRes1 : (costRes inp.refundTitles.card : ℝ) ≤ CR * (k : ℝ) ^ 2 * Real.log (2 * k) ^ 2)
    (hRes0 : (costRes 0 : ℝ) ≤ CR * (k : ℝ) ^ 2 * Real.log (2 * k))
    (hB1 : ∀ b : ℝ, 0 < b →
      (costB1 b : ℝ) ≤ CB * (b + 1) * (k : ℝ) ^ ((45 : ℝ) / 16) * Real.log (2 * k))
    (heLam : Real.log (1 / (inp.e * lamR inp.rstar)) ≤ cL * Real.log k)
    (hρ : Real.log (2 / rhoR k inp.Γ) ≤ cR * Real.log k) :
    let ℓ := Real.log 4
    let τ0 := 4 / Real.log 2 + 4 / ℓ
    (u : ℝ) ≤ (CR + τ0 * CR + τ0 * CB * (cL + 1) + 2 * cOpt + cOpt * τ0 / ℓ +
        CB * ((cL + 1) / ℓ + τ0 * cR) + 1 / ℓ ^ 2) *
      ((k : ℝ) * eCl inp out + (k : ℝ) ^ ((45 : ℝ) / 16) * Real.log (2 * k) ^ 2) := by
  intro ℓ τ0
  have hk := hyp.k_ge
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  set L2 := Real.log (2 * k) with hL2
  set K := (k : ℝ) ^ ((45 : ℝ) / 16) with hK
  have hL2ℓ : ℓ ≤ L2 := Real.log_le_log (by norm_num) (by linarith)
  have hL2pos : 0 < L2 := lt_of_lt_of_le hℓ hL2ℓ
  have hlogk : Real.log k ≤ L2 := Real.log_le_log hkpos (by linarith)
  have hlogkpos : 0 < Real.log k := Real.log_pos (by linarith)
  have ha1 : 1 ≤ L2 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have hKk : (k : ℝ) ≤ K := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ k by linarith)
      (show (1 : ℝ) ≤ 45 / 16 by norm_num)
    rwa [Real.rpow_one] at this
  have hKk2 : (k : ℝ) ^ 2 ≤ K := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ k by linarith)
      (show (2 : ℝ) ≤ 45 / 16 by norm_num)
    rwa [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hK0 : 0 ≤ K := by positivity
  -- the number of rounds
  have ht0 : (out.rounds : ℝ) ≤ τ0 * L2 := by
    have h1 : (out.rounds : ℝ) ≤ 4 * Nat.log 2 k + 4 := by exact_mod_cast h.rounds_log
    have h2 := natLog_le_log (k := k) hk1
    have h3 : (Nat.log 2 k : ℝ) ≤ L2 / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    have h4 : (4 : ℝ) ≤ 4 / ℓ * L2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]; linarith
    calc (out.rounds : ℝ) ≤ 4 * Nat.log 2 k + 4 := h1
      _ ≤ 4 * (L2 / Real.log 2) + 4 / ℓ * L2 := by linarith
      _ = τ0 * L2 := by simp only [τ0]; ring
  have hτ0 : 0 ≤ τ0 := by simp only [τ0]; positivity
  -- the accuracies of Lemma B.1
  have hbL : bL inp ≤ cL := by
    unfold bL; rw [div_le_iff₀ hlogkpos]; exact heLam
  have hbZ : bZ inp out.rounds ≤ cL + out.rounds * cR := by
    unfold bZ
    rw [div_le_iff₀ hlogkpos]
    have hρ0 := rhoR_pos hyp.k_pos hyp.adm.Γ_pos
    have hx : 0 < inp.e * lamR inp.rstar := mul_pos hyp.adm.e_pos hyp.lam_pos
    have hpow : (2 / rhoR k inp.Γ) ^ out.rounds = ((rhoR k inp.Γ / 2) ^ out.rounds)⁻¹ := by
      rw [← inv_div, inv_pow]
    have heq : 1 / (inp.e * (lamR inp.rstar * (rhoR k inp.Γ / 2) ^ out.rounds)) =
        1 / (inp.e * lamR inp.rstar) * (2 / rhoR k inp.Γ) ^ out.rounds := by
      rw [hpow]; ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    nlinarith
  have hcB1L := hB1 _ (bL_pos hyp)
  have hcB1Z := hB1 _ (bZ_pos hyp out.rounds)
  have hq := (b3_queries_amortized h).2
  have hqR : (u : ℝ) ≤ costRes inp.refundTitles.card + ((out.rounds - 1 : ℕ) : ℝ) * costRes 0 +
      out.rounds * costB1 (bL inp) + cOpt * k * (2 * eCl inp out + out.rounds) +
      costB1 (bZ inp out.rounds) + k * k := by exact_mod_cast hq
  have hsub : ((out.rounds - 1 : ℕ) : ℝ) ≤ out.rounds := by exact_mod_cast Nat.sub_le _ _
  -- the six terms
  have hcr0 : (0 : ℝ) ≤ costRes 0 := Nat.cast_nonneg _
  have hcbl : (0 : ℝ) ≤ costB1 (bL inp) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ out.rounds := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eCl inp out := Nat.cast_nonneg _
  have hcO : (0 : ℝ) ≤ cOpt := Nat.cast_nonneg _
  have T1 : (costRes inp.refundTitles.card : ℝ) ≤ CR * (K * L2 ^ 2) := by
    calc _ ≤ CR * (k : ℝ) ^ 2 * L2 ^ 2 := hRes1
      _ ≤ CR * K * L2 ^ 2 := by gcongr
      _ = _ := by ring
  have T2 : ((out.rounds - 1 : ℕ) : ℝ) * costRes 0 ≤ τ0 * CR * (K * L2 ^ 2) := by
    calc ((out.rounds - 1 : ℕ) : ℝ) * costRes 0 ≤ (τ0 * L2) * (CR * (k : ℝ) ^ 2 * L2) :=
          mul_le_mul (hsub.trans ht0) hRes0 hcr0 (by positivity)
      _ ≤ (τ0 * L2) * (CR * K * L2) := by gcongr
      _ = _ := by ring
  have T3 : (out.rounds : ℝ) * costB1 (bL inp) ≤ τ0 * CB * (cL + 1) * (K * L2 ^ 2) := by
    calc (out.rounds : ℝ) * costB1 (bL inp) ≤ (τ0 * L2) * (CB * (cL + 1) * K * L2) := by
          apply mul_le_mul ht0 _ hcbl (by positivity)
          calc (costB1 (bL inp) : ℝ) ≤ CB * (bL inp + 1) * K * L2 := hcB1L
            _ ≤ CB * (cL + 1) * K * L2 := by gcongr
      _ = _ := by ring
  have T4 : (cOpt : ℝ) * k * (2 * eCl inp out + out.rounds) ≤
      2 * cOpt * ((k : ℝ) * eCl inp out) + cOpt * τ0 / ℓ * (K * L2 ^ 2) := by
    have h1 : (cOpt : ℝ) * k * out.rounds ≤ cOpt * K * (τ0 * L2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hKk hcO) ht0 hr0 (by positivity)
    have hLL : L2 ≤ L2 / ℓ * L2 := by
      calc L2 = L2 * 1 := (mul_one _).symm
        _ ≤ L2 * (L2 / ℓ) := mul_le_mul_of_nonneg_left ha1 hL2pos.le
        _ = L2 / ℓ * L2 := mul_comm _ _
    have h2 : (τ0 * L2) ≤ τ0 / ℓ * L2 ^ 2 := by
      have : L2 ≤ L2 / ℓ * L2 := hLL
      calc τ0 * L2 ≤ τ0 * (L2 / ℓ * L2) := mul_le_mul_of_nonneg_left this hτ0
        _ = τ0 / ℓ * L2 ^ 2 := by ring
    have h3 : (cOpt : ℝ) * K * (τ0 * L2) ≤ cOpt * K * (τ0 / ℓ * L2 ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (cOpt : ℝ) * k * (2 * eCl inp out + out.rounds) =
        2 * cOpt * ((k : ℝ) * eCl inp out) + cOpt * k * out.rounds := by ring
      _ ≤ 2 * cOpt * ((k : ℝ) * eCl inp out) + cOpt * K * (τ0 / ℓ * L2 ^ 2) := by linarith
      _ = _ := by ring
  have T5 : (costB1 (bZ inp out.rounds) : ℝ) ≤ CB * ((cL + 1) / ℓ + τ0 * cR) * (K * L2 ^ 2) := by
    have h1 : bZ inp out.rounds + 1 ≤ cL + 1 + τ0 * L2 * cR := by
      have := mul_le_mul_of_nonneg_right ht0 hcR; linarith
    have h2 : (cL + 1 + τ0 * L2 * cR) * L2 ≤ ((cL + 1) / ℓ + τ0 * cR) * L2 ^ 2 := by
      have hLL : L2 ≤ L2 / ℓ * L2 := by
        calc L2 = L2 * 1 := (mul_one _).symm
          _ ≤ L2 * (L2 / ℓ) := mul_le_mul_of_nonneg_left ha1 hL2pos.le
          _ = L2 / ℓ * L2 := mul_comm _ _
      have h3 : (cL + 1) * L2 ≤ (cL + 1) / ℓ * L2 ^ 2 := by
        calc (cL + 1) * L2 ≤ (cL + 1) * (L2 / ℓ * L2) :=
              mul_le_mul_of_nonneg_left hLL (by linarith)
          _ = _ := by ring
      have h4 : (cL + 1 + τ0 * L2 * cR) * L2 = (cL + 1) * L2 + τ0 * cR * L2 ^ 2 := by ring
      have h5 : ((cL + 1) / ℓ + τ0 * cR) * L2 ^ 2 = (cL + 1) / ℓ * L2 ^ 2 + τ0 * cR * L2 ^ 2 := by
        ring
      linarith
    calc (costB1 (bZ inp out.rounds) : ℝ) ≤ CB * (bZ inp out.rounds + 1) * K * L2 := hcB1Z
      _ ≤ CB * (cL + 1 + τ0 * L2 * cR) * K * L2 := by gcongr
      _ = CB * K * ((cL + 1 + τ0 * L2 * cR) * L2) := by ring
      _ ≤ CB * K * (((cL + 1) / ℓ + τ0 * cR) * L2 ^ 2) := by gcongr
      _ = _ := by ring
  have T6 : (k : ℝ) * k ≤ 1 / ℓ ^ 2 * (K * L2 ^ 2) := by
    have h1 : (1 : ℝ) ≤ L2 ^ 2 / ℓ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hℓ.le hL2ℓ 2
    calc (k : ℝ) * k = (k : ℝ) ^ 2 := by ring
      _ ≤ K := hKk2
      _ ≤ K * (L2 ^ 2 / ℓ ^ 2) := le_mul_of_one_le_right hK0 h1
      _ = _ := by ring
  set C' := CR + τ0 * CR + τ0 * CB * (cL + 1) + cOpt * τ0 / ℓ +
      CB * ((cL + 1) / ℓ + τ0 * cR) + 1 / ℓ ^ 2 with hC'
  have hsum : (u : ℝ) ≤ C' * (K * L2 ^ 2) + 2 * cOpt * ((k : ℝ) * eCl inp out) := by
    have e1 : C' * (K * L2 ^ 2) = CR * (K * L2 ^ 2) + τ0 * CR * (K * L2 ^ 2) +
        τ0 * CB * (cL + 1) * (K * L2 ^ 2) + cOpt * τ0 / ℓ * (K * L2 ^ 2) +
        CB * ((cL + 1) / ℓ + τ0 * cR) * (K * L2 ^ 2) + 1 / ℓ ^ 2 * (K * L2 ^ 2) := by
      rw [hC']; ring
    linarith [T1, T2, T3, T4, T5, T6, hqR]
  have hke : 0 ≤ (k : ℝ) * eCl inp out := by positivity
  have hKL : 0 ≤ K * L2 ^ 2 := by positivity
  have hc1 : 0 ≤ C' := by rw [hC']; positivity
  have hC : CR + τ0 * CR + τ0 * CB * (cL + 1) + 2 * cOpt + cOpt * τ0 / ℓ +
      CB * ((cL + 1) / ℓ + τ0 * cR) + 1 / ℓ ^ 2 = C' + 2 * cOpt := by rw [hC']; ring
  rw [hC]
  have h1 : 0 ≤ C' * ((k : ℝ) * eCl inp out) := mul_nonneg hc1 hke
  have h2 : 0 ≤ 2 * (cOpt : ℝ) * (K * L2 ^ 2) := mul_nonneg (by positivity) hKL
  have h3 : (C' + 2 * cOpt) * ((k : ℝ) * eCl inp out + K * L2 ^ 2) =
      C' * (K * L2 ^ 2) + 2 * cOpt * ((k : ℝ) * eCl inp out) +
        C' * ((k : ℝ) * eCl inp out) + 2 * (cOpt : ℝ) * (K * L2 ^ 2) := by ring
  linarith

end QueryBound

/-! ## Section 12: Running the division inside a protocol with more buyers -/

section Relabel

/-- Run a query tree over `k` buyers inside a protocol over `n` buyers, addressing buyer `f i`
whenever the subroutine addresses buyer `i`. -/
def relabelTree {k n : ℕ} {α : Type} (f : Fin k → Fin n) : RWTree k α → RWTree n α
  | .pure x => .pure x
  | .eval i a b c => .eval (f i) a b (fun r => relabelTree f (c r))
  | .cut i a t c => .cut (f i) a t (fun r => relabelTree f (c r))

/-- The relabelled tree has the same path-counted specification for the relabelled profile. -/
theorem specQ_relabel {k n : ℕ} {α : Type} (f : Fin k → Fin n) {V : Fin n → CakeValuation}
    {post : α → ℕ → Prop} {u : ℕ} {t : RWTree k α} (h : SpecQ (V ∘ f) post u t) :
    SpecQ V post u (relabelTree f t) := by
  induction h with
  | pure hp => exact .pure hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 ih

/-- The relabelled tree has the same specification for the relabelled profile. -/
theorem spec_relabel {k n : ℕ} {α : Type} (f : Fin k → Fin n) {V : Fin n → CakeValuation}
    {post : α → Prop} {q : ℕ} {t : RWTree k α} (h : RWTree.Spec (V ∘ f) post q t) :
    RWTree.Spec V post q (relabelTree f t) := by
  induction h with
  | pure hp => exact .pure hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 ih

end Relabel

end MeasuredGap

end LeanCubic.UpperBound
