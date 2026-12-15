import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import LeanCubic.UpperBound.PrivateFit
import LeanCubic.UpperBound.ChartsAndIntervals
import LeanCubic.UpperBound.StockAndShells
import LeanCubic.UpperBound.CyclePacking
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.LastScale
import LeanCubic.UpperBound.AuditAndSettlement
import LeanCubic.UpperBound.ScaleAndCharging
import LeanCubic.UpperBound.VerifiedReturns
import LeanCubic.UpperBound.GlobalComplexity
import LeanCubic.UpperBound.PhysicalDivision
import LeanCubic.UpperBound.ProtocolDriver

/-!
# Unconditional Trial Invocation Closure (Proposition 3.2.1 & Lemma 3.4.1)

This module closes the genuine trial invocation protocol (`runGenuineTrial` and
`runGenuineTrial_spec`), uniting the multi-scale trial hierarchy of Proposition 3.2.1 (`res:3.2.1`),
the local query-cost accounting of Lemma 3.4.1 (`res:3.4.1`), the last-scale protocol of Lemma C.5,
the dense-scale preliminary and Section F.5 stopping-time audit handlers, and the phase progress
event certificates feeding `GlobalComplexity.PhaseLedger`.
-/

namespace LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound

open Set MeasureTheory
open scoped BigOperators

namespace TK

/-! ## Part 1: Explicit Trial Constants and Uniform Precision Schedule Instantiation -/

/-- Polynomial logical-atom / signed-list exponent `C_P = 6`. -/
def C_P_trial : ℕ := 6

/-- Cycle-packing fee denominator exponent `C_2 = 6`. -/
def C_2_trial : ℕ := 6

/-- Local price-installation denominator exponent `C_6 = 6`. -/
def C_6_trial : ℕ := 6

/-- Division row-shortfall base exponent `A = 20`. -/
def A_trial : ℕ := 20

/-- Entrance fixed-table shortfall exponent `T = 35`. -/
def T_trial : ℕ := 35

/-- Uniform precision base exponent `L = C_P + C_2 + C_6 + 65 = 83`. -/
def L_trial : ℕ := 83

/-- Residual unrefunded density floor exponent `c_r = 84` (`r_* = x / 4 ≥ (1000 k)^{-84}`). -/
def c_r_trial : ℕ := 84

/-- Measured-division effective-mean gap exponent `c_gap = 19000`. -/
def c_gap_trial : ℕ := 19000

/-- Constant additive bound `C_ref = 4` on nonzero refund titles beyond `2 H`. -/
def C_ref_trial : ℕ := 4

/-- Certificate upper-bound exponent `C_Φ = 21` (`certPotential K G ≤ (2 K)^{21 K}`). -/
def C_Phi_trial : ℝ := 21

/-- Ordinary dense batch deletion constant `c_ord = 1 / 2000`. -/
noncomputable def c_ord_trial : ℝ := 1 / 2000

/-- Sparse-bottom batch deletion constant `c_sp = 1 / 64`. -/
noncomputable def c_sp_trial : ℝ := 1 / 64

/-- Certificate step constant `C_* = 100000` for Proposition 3.3.5. -/
def C_star_trial : ℝ := 100000

/-- Explicit population cutoff `K_0 = K_0_cutoff C_star_trial ≥ 25600^{50} ≥ 2`. -/
noncomputable def K_0_trial : ℕ := K_0_cutoff C_star_trial

/-- Canonical precision table at `(K_sched, k)`. -/
noncomputable def trialTable (K_sched k : ℕ) :
    PrecisionTable A_trial T_trial L_trial K_sched k :=
  mkPrecisionTable A_trial T_trial L_trial K_sched k

lemma two_le_K_0_trial : 2 ≤ K_0_trial :=
  two_le_K_0_cutoff C_star_trial

lemma cutoff_25600_le_K_0_trial : 25600 ^ 50 ≤ K_0_trial :=
  le_max_left _ _

lemma c_ord_trial_pos : 0 < c_ord_trial := by
  unfold c_ord_trial; norm_num

lemma c_sp_trial_pos : 0 < c_sp_trial := by
  unfold c_sp_trial; norm_num

lemma C_Phi_trial_pos : 0 < C_Phi_trial := by
  unfold C_Phi_trial; norm_num

/-- Uniform precision schedule validity for all large phases `K ≥ K_0_trial`,
`K / 2 < k ≤ K`, and `1 ≤ j ≤ H_levels K + 1`. -/
theorem precision_valid_large {K k j : ℕ}
    (hK : K_0_trial ≤ K) (hk1 : K / 2 < k) (hk2 : k ≤ K)
    (hj1 : 1 ≤ j) (hjH : j ≤ H_levels K + 1) :
    PrecisionScheduleValid C_P_trial C_2_trial C_6_trial A_trial T_trial L_trial K k j :=
  precision_schedule_valid_of_exponents rfl rfl rfl
    (le_trans cutoff_25600_le_K_0_trial hK) hk1 hk2 hj1 hjH

private lemma r_star_ge_inv_pow_aux {A T L K_sched k c_r : ℕ}
    (hc : c_r = L + 1) (hk : 1 ≤ k) :
    (N_prec k)⁻¹ ^ c_r ≤ (mkPrecisionTable A T L K_sched k).r_star := by
  rw [hc]
  change (N_prec k)⁻¹ ^ (L + 1) ≤ ((N_prec k)⁻¹ ^ L) ^ 1 / 4
  rw [pow_one, pow_succ, div_eq_mul_one_div]
  have hN : (1000 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hN_pos : 0 < N_prec k := lt_of_lt_of_le (by norm_num) hN
  have hinv_le : (N_prec k)⁻¹ ≤ (1 : ℝ) / 4 := by
    have : (4 : ℝ) ≤ N_prec k := le_trans (by norm_num) hN
    rw [one_div]
    exact inv_anti₀ (by norm_num) this
  exact mul_le_mul_of_nonneg_left hinv_le (pow_nonneg (inv_nonneg.mpr hN_pos.le) L)

/-- Residual density floor bound `(1000 * k)^{-c_r_trial} ≤ (trialTable K_sched k).r_star`
for every `k ≥ 1`. -/
lemma r_star_ge_inv_pow {K_sched k : ℕ} (hk : 1 ≤ k) :
    (N_prec k)⁻¹ ^ c_r_trial ≤ (trialTable K_sched k).r_star := by
  unfold trialTable
  exact r_star_ge_inv_pow_aux rfl hk

private lemma poly_inv_pow_lt {N c : ℝ} {d a b : ℕ}
    (hN : 1000 ≤ N) (hc0 : 0 ≤ c) (hc : c < 1000) (hab : d + a + 1 ≤ b) :
    c * N ^ d * N⁻¹ ^ b < N⁻¹ ^ a := by
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hinv_le : N⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
  have hsub : d ≤ b := by omega
  have hcancel : N ^ d * N⁻¹ ^ b = N⁻¹ ^ (b - d) := by
    have hb : b = d + (b - d) := (Nat.add_sub_of_le hsub).symm
    conv_lhs =>
      rw [hb, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN_pos.ne', one_pow, one_mul]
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

private lemma poly_inv_pow_lt₂ {N c : ℝ} {d a b : ℕ}
    (hN : 1000 ≤ N) (hc0 : 0 ≤ c) (hc : c < 1000000) (hab : d + a + 2 ≤ b) :
    c * N ^ d * N⁻¹ ^ b < N⁻¹ ^ a := by
  have hc_le : c ≤ (c / 1000) * N := by
    calc c = (c / 1000) * 1000 := by ring
      _ ≤ (c / 1000) * N := mul_le_mul_of_nonneg_left hN (by linarith)
  have hmul : c * N ^ d * N⁻¹ ^ b ≤ (c / 1000) * N ^ (d + 1) * N⁻¹ ^ b := by
    calc c * N ^ d * N⁻¹ ^ b
        ≤ ((c / 1000) * N) * N ^ d * N⁻¹ ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity))
            (by positivity)
      _ = (c / 1000) * N ^ (d + 1) * N⁻¹ ^ b := by rw [pow_succ']; ring
  exact lt_of_le_of_lt hmul (poly_inv_pow_lt hN (by linarith) (by linarith) (by omega))

private lemma pow_sub_cancel' {x : ℝ} (hx : x ≠ 0) (a b : ℕ) (h : b ≤ a) :
    x ^ a / x ^ b = x ^ (a - b) := by
  have ha : a = (a - b) + b := by omega
  conv_lhs => rw [ha, pow_add]
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hx), mul_one]

private lemma inv_pow_mul_pow' {x : ℝ} (hx : x ≠ 0) (a b : ℕ) (h : b ≤ a) :
    (x ^ b)⁻¹ * x ^ a = x ^ (a - b) := by
  have ha : a = b + (a - b) := by omega
  conv_lhs => rw [ha, pow_add]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hx), one_mul]

private lemma inv_pow_div_pow' {N : ℝ} (a b : ℕ) :
    N⁻¹ ^ a / N ^ b = N⁻¹ ^ (a + b) := by
  rw [pow_add, div_eq_mul_inv, ← inv_pow]

/-- Uniform precision schedule validity for arbitrary `k ≥ 1` at the single last scale
(`K_sched = 1`, `j = 1`), covering all small populations `2 ≤ k < K_0_trial` without requiring
`k > K_0_trial / 2`. -/
theorem precision_valid_small_of_exponents {C_P C_2 C_6 A T L k : ℕ}
    (hCP : C_P = 6) (hC2 : C_2 = 6) (hC6 : C_6 = 6)
    (hA : A = 20) (hT : T = 35) (hL : L = 83) (hk : 1 ≤ k) :
    PrecisionScheduleValid C_P C_2 C_6 A T L 1 k 1 := by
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
  have hx_eq : x = N⁻¹ ^ L := rfl
  have hx_pos : 0 < x := pow_pos hinv_pos L
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_lt_one : x < 1 :=
    pow_lt_one₀ hinv_pos.le (inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) hN_ge)) (by omega)
  have hx_pow : ∀ m : ℕ, x ^ m = N⁻¹ ^ (m * L) := fun m => by
    rw [hx_eq, ← pow_mul, mul_comm]
  have hH1 : H_levels 1 = 1 := by
    unfold H_levels
    apply max_eq_left
    have hlog2_le : Real.log (2 * (1 : ℝ)) ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [mul_one, ← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) this
    have hll_nonpos : Real.log (Real.log (2 * (1 : ℝ))) ≤ 0 :=
      Real.log_nonpos (Real.log_nonneg (by norm_num)) hlog2_le
    have hdiv_nonpos : Real.log (Real.log (2 * (1 : ℝ))) / Real.log 128 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hll_nonpos (Real.log_nonneg (by norm_num))
    exact Nat.ceil_le.mpr (by push_cast; linarith [hdiv_nonpos])
  have ha1_gt : N⁻¹ ^ (A + 1) < a_tol A k 1 := by
    unfold a_tol
    rw [pow_one, pow_succ']
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hinv_pos A)
    exact inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le (by norm_num) hN_ge)
  have ha1_div_gt : N⁻¹ ^ (A + 2) < a_tol A k 1 / (k : ℝ) := by
    have h1 : N⁻¹ ^ (A + 2) = N⁻¹ ^ (A + 1) / N := by rw [pow_succ, div_eq_mul_inv]
    rw [h1]
    calc N⁻¹ ^ (A + 1) / N < a_tol A k 1 / N := div_lt_div_of_pos_right ha1_gt hN_pos
      _ < a_tol A k 1 / (k : ℝ) :=
          div_lt_div_of_pos_left (by unfold a_tol; positivity) hk_pos hk_lt_N
  have hmin_gt : N⁻¹ ^ 37 ≤ min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k) := by
    refine le_min ?_ ?_
    · exact le_trans
        (pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega))
        ha1_div_gt.le
    · have heps : N⁻¹ ^ (T + 1) ≤ eps_g_tol T k := by
        unfold eps_g_tol tau_0_tol
        rw [pow_succ, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (pow_nonneg hinv_pos.le T) (by positivity)
          (by rw [hN_eq]; linarith)
      exact le_trans
        (pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega))
        heps
  refine
    { depth :=
        { A_add_ten_lt_T := by omega
          x_pos := hx_pos
          x_lt_one := hx_lt_one
          r_star_pos := by dsimp [mkPrecisionTable]; exact div_pos (pow_pos hx_pos 1) (by norm_num)
          a_tol_succ := by unfold a_tol; rw [pow_succ]; ring
          a_tol_lower := ha1_gt
          tau_0_lt_a_div_k := lt_of_le_of_lt
            (pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega))
            ha1_div_gt
          u_cont_step := by
            dsimp [mkPrecisionTable]; unfold u_cont_tol
            rw [hH1]; norm_num; ring
          eps_g_le_u_cont := by
            dsimp [mkPrecisionTable]; unfold u_cont_tol
            rw [hH1]
            have : 0 ≤ eps_g_tol T k := by unfold eps_g_tol tau_0_tol; positivity
            push_cast
            linarith
          u_cont_lt_tau_0 := by
            dsimp [mkPrecisionTable]; unfold u_cont_tol eps_g_tol
            rw [hH1]
            have htau : 0 < tau_0_tol T k := by unfold tau_0_tol; positivity
            have h2_lt : ((1 + 2 - 1 : ℕ) : ℝ) < 100 * (k : ℝ) := by push_cast; linarith
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
          gamma_step := by
            dsimp [mkPrecisionTable]; unfold gamma_margin
            rw [hH1]
            have ha2_lt : a_tol A k (1 + 1) / (k : ℝ) < (1 / 6 : ℝ) := by
              unfold a_tol
              have h1 : (8 : ℝ)⁻¹ ^ 2 * N⁻¹ ^ A / (k : ℝ) ≤ N⁻¹ ^ A := by
                calc (8 : ℝ)⁻¹ ^ 2 * N⁻¹ ^ A / (k : ℝ)
                    ≤ 1 * N⁻¹ ^ A / 1 := div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) zero_lt_one hk_ge_one
                  _ = N⁻¹ ^ A := by ring
              have h2 : 6 * N ^ 0 * N⁻¹ ^ A < N⁻¹ ^ 0 :=
                poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
              simp only [pow_zero, mul_one] at h2
              linarith
            have heps_lt : eps_g_tol T k < (1 / 6 : ℝ) := by
              unfold eps_g_tol tau_0_tol
              have h1 : N⁻¹ ^ T / (100 * (k : ℝ)) ≤ N⁻¹ ^ T :=
                div_le_self (by positivity) (by linarith)
              have h2 : 6 * N ^ 0 * N⁻¹ ^ T < N⁻¹ ^ 0 :=
                poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
              simp only [pow_zero, mul_one] at h2
              linarith
            push_cast
            linarith
          twelve_lt_gamma := by unfold gamma_margin; rw [hH1]; push_cast; norm_num
          gamma_lt_twenty := by unfold gamma_margin; rw [hH1]; push_cast; norm_num }
      restoration :=
        { restoration_ratios_small := by
            change x ^ 2 / (x ^ 1 / 4) + x ^ 3 / (x ^ 1 * (x ^ 1 / 4)) <
              (1 / 100 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have h1 : x ^ 2 / (x ^ 1 / 4) + x ^ 3 / (x ^ 1 * (x ^ 1 / 4)) = 8 * N⁻¹ ^ L := by
              rw [hx_eq]; field_simp [hinv_pos.ne']; ring
            have hlt : 800 * N ^ 0 * N⁻¹ ^ L < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one] at hlt
            linarith
          significant_transfer_comparable := by
            change (x ^ 2 + N ^ C_P * x ^ 4 / x ^ 1 + 2 * (k : ℝ) * x ^ 9 / x ^ 1) / (x ^ 1 / 4) <
              (1 / 16 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have hsimp : (x ^ 2 + N ^ C_P * x ^ 4 / x ^ 1 + 2 * (k : ℝ) * x ^ 9 / x ^ 1) / (x ^ 1 / 4) =
                4 * x + 4 * N ^ C_P * x ^ 2 + 8 * (k : ℝ) * x ^ 7 := by
              field_simp [hx_ne]; ring
            rw [hsimp, hx_pow 2, hx_pow 7, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
            have h1 : 192 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h2 : 192 * N ^ C_P * N⁻¹ ^ (2 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h3 : 384 * N ^ 1 * N⁻¹ ^ (7 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one, pow_one] at h1 h3
            have hk_x : 8 * (k : ℝ) * N⁻¹ ^ (7 * L) ≤ 8 * N * N⁻¹ ^ (7 * L) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          significant_transfer_neutral := by
            change (x ^ 2 + N ^ C_P * x ^ 15 / x ^ 7 + 2 * (k : ℝ) * x ^ 9 / x ^ 7) / (x ^ 1 / 4) <
              (1 / 16 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have hsimp : (x ^ 2 + N ^ C_P * x ^ 15 / x ^ 7 + 2 * (k : ℝ) * x ^ 9 / x ^ 7) / (x ^ 1 / 4) =
                4 * x + 4 * N ^ C_P * x ^ 7 + 8 * (k : ℝ) * x := by
              field_simp [hx_ne]; ring
            rw [hsimp, hx_pow 7, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
            have h1 : 192 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h2 : 192 * N ^ C_P * N⁻¹ ^ (7 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h3 : 384 * N ^ 1 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one, pow_one] at h1 h3
            have hk_x : 8 * (k : ℝ) * N⁻¹ ^ (1 * L) ≤ 8 * N * N⁻¹ ^ (1 * L) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          significant_transfer_nonneutral := by
            change (x ^ 2 + N ^ C_P * x ^ 15 / x ^ 12) / (x ^ 1 / 4) <
              (1 / 16 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have hsimp : (x ^ 2 + N ^ C_P * x ^ 15 / x ^ 12) / (x ^ 1 / 4) =
                4 * x + 4 * N ^ C_P * x ^ 2 := by
              field_simp [hx_ne]
            rw [hsimp, hx_pow 2, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
            have h1 : 128 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h2 : 128 * N ^ C_P * N⁻¹ ^ (2 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            rw [pow_zero, mul_one] at h1
            linarith
          small_crop_restoration := by
            change x ^ 2 / (x ^ 1 / 4) + (N ^ C_P * x ^ 4 + 20 * (x ^ 17 + (k : ℝ) * x ^ 9)) *
                (4 * x ^ 3 / x ^ 1) <
              (1 / 16 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have hsimp : x ^ 2 / (x ^ 1 / 4) +
                (N ^ C_P * x ^ 4 + 20 * (x ^ 17 + (k : ℝ) * x ^ 9)) * (4 * x ^ 3 / x ^ 1) =
                4 * x + 4 * N ^ C_P * x ^ 6 + 80 * x ^ 19 + 80 * (k : ℝ) * x ^ 11 := by
              field_simp [hx_ne]; ring
            rw [hsimp, hx_pow 6, hx_pow 19, hx_pow 11, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
            have h1 : 256 * N ^ 0 * N⁻¹ ^ (1 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h2 : 256 * N ^ C_P * N⁻¹ ^ (6 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            have h3 : 5120 * N ^ 0 * N⁻¹ ^ (19 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
            have h4 : 5120 * N ^ 1 * N⁻¹ ^ (11 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one, pow_one] at h1 h3 h4
            have hk_x : 80 * (k : ℝ) * N⁻¹ ^ (11 * L) ≤ 80 * N * N⁻¹ ^ (11 * L) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          rebalancing_comparable := by
            change N ^ (C_P + 10) * x ^ 4 < x ^ 1 * (x ^ 1 / 4) * x ^ 1
            have hrhs : x ^ 1 * (x ^ 1 / 4) * x ^ 1 = (1 / 4 : ℝ) * N⁻¹ ^ (3 * L) := by
              rw [← hx_pow 3]; ring
            rw [hrhs, hx_pow 4]
            have := poly_inv_pow_lt hN_ge (c := 4) (d := C_P + 10) (a := 3 * L) (b := 4 * L)
              (by norm_num) (by norm_num) (by omega)
            linarith
          rebalancing_nonneutral_fine := by
            change N ^ (C_P + 10) * x ^ 15 < x ^ 12 * (x ^ 1 / 4) * x ^ 1
            have hrhs : x ^ 12 * (x ^ 1 / 4) * x ^ 1 = (1 / 4 : ℝ) * N⁻¹ ^ (14 * L) := by
              rw [← hx_pow 14]; ring
            rw [hrhs, hx_pow 15]
            have := poly_inv_pow_lt hN_ge (c := 4) (d := C_P + 10) (a := 14 * L) (b := 15 * L)
              (by norm_num) (by norm_num) (by omega)
            linarith
          rebalancing_neutral_fine := by
            change N ^ (C_P + 10) * x ^ 15 < x ^ 7 * (x ^ 1 / 4) * x ^ 1
            have hrhs : x ^ 7 * (x ^ 1 / 4) * x ^ 1 = (1 / 4 : ℝ) * N⁻¹ ^ (9 * L) := by
              rw [← hx_pow 9]; ring
            rw [hrhs, hx_pow 15]
            have := poly_inv_pow_lt hN_ge (c := 4) (d := C_P + 10) (a := 9 * L) (b := 15 * L)
              (by norm_num) (by norm_num) (by omega)
            linarith
          settlement_significant := by
            change 2 * x ^ 200 * ((1 + 1 / x ^ 12) / (x ^ 1 / 4)) <
              (1 / 100 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have hlhs : 2 * x ^ 200 * ((1 + 1 / x ^ 12) / (x ^ 1 / 4)) =
                8 * x ^ 199 + 8 * x ^ 187 := by
              field_simp [hx_ne]; ring
            rw [hlhs, hx_pow 199, hx_pow 187]
            have hle : N⁻¹ ^ (199 * L) ≤ N⁻¹ ^ (187 * L) :=
              pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
            have hlt : 1600 * N ^ 0 * N⁻¹ ^ (187 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one] at hlt
            linarith
          settlement_small_crop := by
            change 2 * x ^ 200 * (1 / (x ^ 1 / 4) + 8 * x ^ 3 / x ^ 1) <
              (1 / 100 : ℝ) * min (a_tol A k 1 / (k : ℝ)) (eps_g_tol T k)
            have hlhs : 2 * x ^ 200 * (1 / (x ^ 1 / 4) + 8 * x ^ 3 / x ^ 1) =
                8 * x ^ 199 + 16 * x ^ 202 := by
              field_simp [hx_ne]; ring
            rw [hlhs, hx_pow 199, hx_pow 202]
            have hle : N⁻¹ ^ (202 * L) ≤ N⁻¹ ^ (199 * L) :=
              pow_le_pow_of_le_one hinv_pos.le (inv_le_one_of_one_le₀ (by linarith)) (by omega)
            have hlt : 2400 * N ^ 0 * N⁻¹ ^ (199 * L) < N⁻¹ ^ 37 :=
              poly_inv_pow_lt₂ hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one] at hlt
            linarith }
      triggers :=
        { trigger_C_lt_K_tax := by
            change N ^ 20 * x ^ 5 < x ^ 4
            rw [hx_pow 5, hx_pow 4]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 4 * L) (b := 5 * L)
              (by norm_num) (by norm_num) (by omega)
          trigger_C_lt_e_star := by
            change N ^ 20 * x ^ 5 < x ^ 1
            rw [hx_pow 5, hx_pow 1]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 1 * L) (b := 5 * L)
              (by norm_num) (by norm_num) (by omega)
          trigger_F_lt_K_tax := by
            change N ^ 20 * x ^ 16 < x ^ 15
            rw [hx_pow 16, hx_pow 15]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 15 * L) (b := 16 * L)
              (by norm_num) (by norm_num) (by omega)
          trigger_F_lt_e_star := by
            change N ^ 20 * x ^ 16 < x ^ 12
            rw [hx_pow 16, hx_pow 12]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 12 * L) (b := 16 * L)
              (by norm_num) (by norm_num) (by omega)
          q_div_t_C := by
            change x ^ 6 / x ^ 5 = x
            rw [pow_sub_cancel' hx_ne 6 5 (by omega), show 6 - 5 = 1 by rfl, pow_one]
          install_comparable := by
            change N ^ C_6 * x ^ 6 < x ^ 5
            rw [hx_pow 6, hx_pow 5]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := C_6) (a := 5 * L) (b := 6 * L)
              (by norm_num) (by norm_num) (by omega)
          eta_div_t_F := by
            change x ^ 17 / x ^ 16 = x
            rw [pow_sub_cancel' hx_ne 17 16 (by omega), show 17 - 16 = 1 by rfl, pow_one]
          install_fine := by
            change N ^ C_6 * x ^ 17 < x ^ 16
            rw [hx_pow 17, hx_pow 16]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := C_6) (a := 16 * L) (b := 17 * L)
              (by norm_num) (by norm_num) (by omega) }
      fineStock :=
        { neutral_packet_sum := by
            change (k : ℝ) * (x ^ 6 / 4 + x ^ 6 / (300 * ((k : ℝ) + 1))) < (1 / 2 : ℝ)
            have hkap : x ^ 6 / (300 * ((k : ℝ) + 1)) ≤ x ^ 6 / 4 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
            have hlt : 1 * N ^ 1 * N⁻¹ ^ (6 * L) < N⁻¹ ^ 0 :=
              poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega)
            simp only [one_mul, pow_one, pow_zero] at hlt
            rw [hx_pow 6] at hkap ⊢
            have h1 : (k : ℝ) * (N⁻¹ ^ (6 * L) / 4 + N⁻¹ ^ (6 * L) / (300 * ((k : ℝ) + 1))) ≤
                (k : ℝ) * (N⁻¹ ^ (6 * L) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
            have h2 : (k : ℝ) * (N⁻¹ ^ (6 * L) / 2) ≤ (N * N⁻¹ ^ (6 * L)) / 2 := by
              have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ N⁻¹ ^ (6 * L) / 2 by positivity)
              linarith
            linarith
          alpha_dominates_e_star_N := by
            change N ^ 20 * x ^ 7 < x ^ 6 / (30 * ((k : ℝ) + 1))
            have halpha_ge : (1 / 30 : ℝ) * N⁻¹ ^ (6 * L + 1) ≤ x ^ 6 / (30 * ((k : ℝ) + 1)) := by
              rw [hx_pow 6, pow_succ]
              have hr : N⁻¹ ^ (6 * L) / (30 * ((k : ℝ) + 1)) =
                  (1 / 30 : ℝ) * (N⁻¹ ^ (6 * L) * ((k : ℝ) + 1)⁻¹) := by
                conv_lhs => rw [div_eq_mul_inv, mul_inv]
                ring
              rw [hr]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hk1_le_N) (by positivity))
                (by norm_num)
            rw [hx_pow 7]
            have hlt := poly_inv_pow_lt hN_ge (c := 30) (d := 20) (a := 6 * L + 1) (b := 7 * L)
              (by norm_num) (by norm_num) (by omega)
            linarith
          e_back_lt_e_star_N_r_star := by
            change N ^ 20 * x ^ 9 < x ^ 7 * (x ^ 1 / 4)
            have hrhs : x ^ 7 * (x ^ 1 / 4) = (1 / 4 : ℝ) * N⁻¹ ^ (8 * L) := by
              rw [← hx_pow 8]; ring
            rw [hrhs, hx_pow 9]
            have hlt := poly_inv_pow_lt hN_ge (c := 4) (d := 20) (a := 8 * L) (b := 9 * L)
              (by norm_num) (by norm_num) (by omega)
            linarith
          calibrated_neutral_shortfall := by
            change (k : ℝ) * (N ^ C_P * x ^ 16 + 4 * x ^ 7 + 2 * (k : ℝ) * x ^ 9) <
              (x ^ 6 / (30 * ((k : ℝ) + 1))) / 4
            have halpha4_ge : (1 / 120 : ℝ) * N⁻¹ ^ (6 * L + 1) ≤
                (x ^ 6 / (30 * ((k : ℝ) + 1))) / 4 := by
              rw [hx_pow 6, pow_succ, div_div]
              have h30 : 30 * ((k : ℝ) + 1) * 4 ≤ 120 * N := by linarith
              have hle := div_le_div_of_nonneg_left (a := N⁻¹ ^ (6 * L)) (by positivity)
                (by positivity) h30
              have heq : (1 / 120 : ℝ) * (N⁻¹ ^ (6 * L) * N⁻¹) = N⁻¹ ^ (6 * L) / (120 * N) := by
                (conv_rhs => rw [div_eq_mul_inv, mul_inv]); ring
              linarith
            have h1 := poly_inv_pow_lt hN_ge (c := 360) (d := C_P + 1) (a := 6 * L + 1) (b := 16 * L)
              (by norm_num) (by norm_num) (by omega)
            have h2 := poly_inv_pow_lt₂ hN_ge (c := 1440) (d := 1) (a := 6 * L + 1) (b := 7 * L)
              (by norm_num) (by norm_num) (by omega)
            have h3 := poly_inv_pow_lt hN_ge (c := 720) (d := 2) (a := 6 * L + 1) (b := 9 * L)
              (by norm_num) (by norm_num) (by omega)
            have hlhs_le : (k : ℝ) * (N ^ C_P * x ^ 16 + 4 * x ^ 7 + 2 * (k : ℝ) * x ^ 9) ≤
                N ^ (C_P + 1) * N⁻¹ ^ (16 * L) + 4 * N ^ 1 * N⁻¹ ^ (7 * L) +
                  2 * N ^ 2 * N⁻¹ ^ (9 * L) := by
              rw [hx_pow 16, hx_pow 7, hx_pow 9, pow_succ', pow_one, sq]
              have ha : (k : ℝ) * (N ^ C_P * N⁻¹ ^ (16 * L)) ≤ N * N ^ C_P * N⁻¹ ^ (16 * L) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)
              have hb : (k : ℝ) * (4 * N⁻¹ ^ (7 * L)) ≤ 4 * N * N⁻¹ ^ (7 * L) := by
                have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ 4 * N⁻¹ ^ (7 * L) by positivity)
                linarith
              have hc : (k : ℝ) * (2 * (k : ℝ) * N⁻¹ ^ (9 * L)) ≤ 2 * (N * N) * N⁻¹ ^ (9 * L) := by
                have hkk := mul_le_mul hk_lt_N.le hk_lt_N.le hk_pos.le hN_pos.le
                have := mul_le_mul_of_nonneg_right hkk (show 0 ≤ 2 * N⁻¹ ^ (9 * L) by positivity)
                linarith
              linarith
            linarith
          u_D_lt_u_fee := by
            change N ^ 10 * (k : ℝ) ^ 4 * x ^ 11 < x ^ 10 / N ^ 6
            rw [show x ^ 10 / N ^ 6 = N⁻¹ ^ (10 * L + 6) by rw [hx_pow 10, inv_pow_div_pow'], hx_pow 11]
            have hk4 : (k : ℝ) ^ 4 ≤ N ^ 4 := pow_le_pow_left₀ hk_pos.le hk_lt_N.le 4
            have hle : N ^ 10 * (k : ℝ) ^ 4 * N⁻¹ ^ (11 * L) ≤ 1 * N ^ 14 * N⁻¹ ^ (11 * L) := by
              have : N ^ 10 * (k : ℝ) ^ 4 ≤ 1 * N ^ 14 := by
                calc N ^ 10 * (k : ℝ) ^ 4 ≤ N ^ 10 * N ^ 4 :=
                      mul_le_mul_of_nonneg_left hk4 (by positivity)
                  _ = 1 * N ^ 14 := by ring
              exact mul_le_mul_of_nonneg_right this (by positivity)
            exact lt_of_le_of_lt hle
              (poly_inv_pow_lt hN_ge (by norm_num) (by norm_num) (by omega))
          e_star_D_lt_thresholds := by
            change N ^ 20 * x ^ 12 <
              min (x ^ 11) (min (x ^ 10 / N ^ 14) ((x ^ 10 / N ^ 6) / N ^ C_2))
            rw [lt_min_iff, lt_min_iff]
            refine ⟨?_, ?_, ?_⟩
            · rw [hx_pow 12, hx_pow 11]
              simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 11 * L) (b := 12 * L)
                (by norm_num) (by norm_num) (by omega)
            · rw [show x ^ 10 / N ^ 14 = N⁻¹ ^ (10 * L + 14) by rw [hx_pow 10, inv_pow_div_pow'],
                  hx_pow 12]
              simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 10 * L + 14) (b := 12 * L)
                (by norm_num) (by norm_num) (by omega)
            · rw [show (x ^ 10 / N ^ 6) / N ^ C_2 = N⁻¹ ^ (10 * L + 6 + C_2) by
                    rw [hx_pow 10, inv_pow_div_pow', inv_pow_div_pow'], hx_pow 12]
              simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 10 * L + 6 + C_2)
                (b := 12 * L) (by norm_num) (by norm_num) (by omega)
          calibrated_nonneutral_shortfall := by
            change (k : ℝ) * (N ^ C_P * x ^ 16 + 4 * x ^ 12) < (x ^ 10 / N ^ 14) / 4
            have hrhs : (x ^ 10 / N ^ 14) / 4 = (1 / 4 : ℝ) * N⁻¹ ^ (10 * L + 14) := by
              rw [hx_pow 10, inv_pow_div_pow']; ring
            rw [hrhs, hx_pow 16, hx_pow 12]
            have h1 := poly_inv_pow_lt hN_ge (c := 8) (d := C_P + 1) (a := 10 * L + 14)
              (b := 16 * L) (by norm_num) (by norm_num) (by omega)
            have h2 := poly_inv_pow_lt hN_ge (c := 32) (d := 1) (a := 10 * L + 14) (b := 12 * L)
              (by norm_num) (by norm_num) (by omega)
            have ha : (k : ℝ) * (N ^ C_P * N⁻¹ ^ (16 * L)) ≤ N ^ (C_P + 1) * N⁻¹ ^ (16 * L) := by
              rw [pow_succ', ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)) (by positivity)
            have hb : (k : ℝ) * (4 * N⁻¹ ^ (12 * L)) ≤ 4 * N ^ 1 * N⁻¹ ^ (12 * L) := by
              rw [pow_one]
              have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ 4 * N⁻¹ ^ (12 * L) by positivity)
              linarith
            linarith
          last_scale_calibrated_gain := by
            change (k : ℝ) * N ^ C_P * x ^ 16 < x ^ 6 / (32 * N ^ 10)
            have hrhs : x ^ 6 / (32 * N ^ 10) = (1 / 32 : ℝ) * N⁻¹ ^ (6 * L + 10) := by
              have h0 : x ^ 6 / N ^ 10 = N⁻¹ ^ (6 * L + 10) := by rw [hx_pow 6, inv_pow_div_pow']
              rw [show x ^ 6 / (32 * N ^ 10) = (x ^ 6 / N ^ 10) / 32 by rw [div_div, mul_comm], h0]
              ring
            rw [hrhs, hx_pow 16]
            have h1 := poly_inv_pow_lt hN_ge (c := 32) (d := C_P + 1) (a := 6 * L + 10)
              (b := 16 * L) (by norm_num) (by norm_num) (by omega)
            have ha : (k : ℝ) * N ^ C_P * N⁻¹ ^ (16 * L) ≤ N ^ (C_P + 1) * N⁻¹ ^ (16 * L) := by
              rw [pow_succ']
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)) (by positivity)
            linarith }
      calibratedShare :=
        { calibrated_comparable_shortfall := by
            change (k : ℝ) * (N ^ C_P * x ^ 5 + 4 * x ^ 1 + (k : ℝ) * x ^ 6) < N⁻¹ ^ 14
            rw [hx_pow 5, hx_pow 1, hx_pow 6]
            have h1 := poly_inv_pow_lt hN_ge (c := 3) (d := C_P + 1) (a := 14) (b := 5 * L)
              (by norm_num) (by norm_num) (by omega)
            have h2 := poly_inv_pow_lt hN_ge (c := 12) (d := 1) (a := 14) (b := 1 * L)
              (by norm_num) (by norm_num) (by omega)
            have h3 := poly_inv_pow_lt hN_ge (c := 3) (d := 2) (a := 14) (b := 6 * L)
              (by norm_num) (by norm_num) (by omega)
            have ha : (k : ℝ) * (N ^ C_P * N⁻¹ ^ (5 * L)) ≤ N ^ (C_P + 1) * N⁻¹ ^ (5 * L) := by
              rw [pow_succ', ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hk_lt_N.le (by positivity)) (by positivity)
            have hb : (k : ℝ) * (4 * N⁻¹ ^ (1 * L)) ≤ 4 * N ^ 1 * N⁻¹ ^ (1 * L) := by
              rw [pow_one]
              have := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ 4 * N⁻¹ ^ (1 * L) by positivity)
              linarith
            have hc : (k : ℝ) * ((k : ℝ) * N⁻¹ ^ (6 * L)) ≤ N ^ 2 * N⁻¹ ^ (6 * L) := by
              rw [sq, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hk_lt_N.le hk_lt_N.le hk_pos.le hN_pos.le) (by positivity)
            linarith
          calibrated_comparable_subsidy := by
            change (k : ℝ) * (N⁻¹ ^ 14 + x ^ 17 / (1000 * (k : ℝ) ^ 2)) < (1 / 4 : ℝ)
            have hh : x ^ 17 / (1000 * (k : ℝ) ^ 2) ≤ N⁻¹ ^ (17 * L) := by
              rw [hx_pow 17]; exact div_le_self (by positivity) (by nlinarith)
            have h1 := poly_inv_pow_lt hN_ge (c := 8) (d := 1) (a := 0) (b := 14)
              (by norm_num) (by norm_num) (by omega)
            have h2 := poly_inv_pow_lt hN_ge (c := 8) (d := 1) (a := 0) (b := 17 * L)
              (by norm_num) (by norm_num) (by omega)
            simp only [pow_one, pow_zero] at h1 h2
            have ha := mul_le_mul_of_nonneg_right hk_lt_N.le (show 0 ≤ N⁻¹ ^ 14 by positivity)
            have hb := mul_le_mul hk_lt_N.le hh (by positivity) hN_pos.le
            linarith
          one_piece_aux_demand := by
            change 2 * (x ^ 15)⁻¹ * x ^ 100 ≤ F_slot k / (100 * (k : ℝ))
            have hlhs : 2 * (x ^ 15)⁻¹ * x ^ 100 = 2 * N ^ 0 * N⁻¹ ^ (85 * L) := by
              rw [mul_assoc, inv_pow_mul_pow' hx_ne 100 15 (by omega),
                show 100 - 15 = 85 by rfl, hx_pow 85, pow_zero, mul_one]
            have hrhs : N⁻¹ ^ 4 ≤ F_slot k / (100 * (k : ℝ)) := by
              unfold F_slot
              change N⁻¹ ^ 4 ≤ N⁻¹ ^ 3 / (100 * (k : ℝ))
              rw [pow_succ, ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by rw [hN_eq]; linarith)
            rw [hlhs]
            exact le_of_lt (lt_of_lt_of_le (poly_inv_pow_lt hN_ge (by norm_num) (by norm_num)
              (by omega)) hrhs)
          one_piece_K_tax_e_out_inv := by
            change ((x ^ 15)⁻¹ * x ^ 9)⁻¹ = x ^ 6
            rw [mul_inv, inv_inv, mul_comm, inv_pow_mul_pow' hx_ne 15 9 (by omega)]
          one_piece_nonpendant_ratio := by
            change 2 * x ^ 10 / x ^ 9 + 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44 < (1 / 1000 : ℝ)
            have hsimp : 2 * x ^ 10 / x ^ 9 + 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44 =
                2 * x + 2 * x ^ 39 := by
              have h54 : x ^ 10 * x ^ 44 = x ^ 54 := by rw [← pow_add]
              have ha : 2 * x ^ 10 / x ^ 9 = 2 * x := by
                rw [mul_div_assoc, pow_sub_cancel' hx_ne 10 9 (by omega),
                  show 10 - 9 = 1 by rfl, pow_one]
              have hb : 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44 = 2 * x ^ 39 := by
                calc 2 * (x ^ 15)⁻¹ * x ^ 10 * x ^ 44
                    = 2 * ((x ^ 15)⁻¹ * (x ^ 10 * x ^ 44)) := by ring
                  _ = 2 * x ^ 39 := by rw [h54, inv_pow_mul_pow' hx_ne 54 15 (by omega)]
              rw [ha, hb]
            rw [hsimp, hx_pow 39, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq]]
            have h1 := poly_inv_pow_lt hN_ge (c := 4) (d := 0) (a := 1) (b := 1 * L)
              (by norm_num) (by norm_num) (by omega)
            have h2 := poly_inv_pow_lt hN_ge (c := 4) (d := 0) (a := 1) (b := 39 * L)
              (by norm_num) (by norm_num) (by omega)
            have hinv_le : N⁻¹ ≤ (1 / 1000 : ℝ) := by
              rw [one_div]; exact inv_anti₀ (by norm_num) hN_ge
            simp only [pow_zero, mul_one, pow_one] at h1 h2
            linarith
          one_piece_backup_error := by
            change 2 * x ^ 17 ≤ (x ^ 15 / (20000 * (k : ℝ))) / 100
            have hrhs : (1 / 2000 : ℝ) * N⁻¹ ^ (15 * L + 1) =
                (x ^ 15 / (20000 * (k : ℝ))) / 100 := by
              have h20k : (20000 : ℝ) * (k : ℝ) = 20 * N := by rw [hN_eq]; ring
              have h0 : x ^ 15 / N = N⁻¹ ^ (15 * L + 1) := by
                rw [hx_pow 15, pow_succ, div_eq_mul_inv]
              rw [h20k, show x ^ 15 / (20 * N) = (x ^ 15 / N) / 20 by rw [div_div, mul_comm], h0]
              ring
            rw [← hrhs, hx_pow 17]
            have hlt := poly_inv_pow_lt₂ hN_ge (c := 4000) (d := 0) (a := 15 * L + 1)
              (b := 17 * L) (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero, mul_one] at hlt
            linarith
          one_piece_subsidy := by
            change (k : ℝ) ^ 3 * (x ^ 15 + 2 * x ^ 17 +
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
              have : x ≤ N * x := by nlinarith
              have : (k : ℝ) * x ≤ N * x := mul_le_mul_of_nonneg_right hk_lt_N.le hx_pos.le
              linarith
            have h1 := poly_inv_pow_lt hN_ge (c := 192) (d := 4) (a := 0) (b := 1 * L)
              (by norm_num) (by norm_num) (by omega)
            have h2 := poly_inv_pow_lt hN_ge (c := 80) (d := C_P + 3) (a := 0) (b := 15 * L)
              (by norm_num) (by norm_num) (by omega)
            simp only [pow_zero] at h1 h2
            have hprod : (k : ℝ) ^ 3 * (x ^ 15 + 2 * x ^ 17 +
                10 * (x ^ 12 + (k : ℝ) * x ^ 1 + N ^ C_P * x ^ 15) + x ^ 15 / (20000 * (k : ℝ))) ≤
                24 * N ^ 4 * N⁻¹ ^ (1 * L) + 10 * N ^ (C_P + 3) * N⁻¹ ^ (15 * L) := by
              calc _ ≤ N ^ 3 * (24 * N * x + 10 * N ^ C_P * x ^ 15) :=
                      mul_le_mul hk3 hinside (by positivity) (by positivity)
                _ = 24 * N ^ 4 * N⁻¹ ^ (1 * L) + 10 * N ^ (C_P + 3) * N⁻¹ ^ (15 * L) := by
                      rw [hx_pow 15, show x = N⁻¹ ^ (1 * L) by rw [one_mul, hx_eq], pow_add]; ring
            linarith
          omega_lt_fine_share := by
            change N ^ 20 * x ^ 44 < x ^ 12 * x ^ 16 * x ^ 15
            rw [show x ^ 12 * x ^ 16 * x ^ 15 = N⁻¹ ^ (43 * L) by rw [← hx_pow 43]; ring, hx_pow 44]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 43 * L) (b := 44 * L)
              (by norm_num) (by norm_num) (by omega)
          omega_lt_comp_share := by
            change N ^ 20 * x ^ 44 < x ^ 1 * x ^ 5 * x ^ 4
            rw [show x ^ 1 * x ^ 5 * x ^ 4 = N⁻¹ ^ (10 * L) by rw [← hx_pow 10]; ring, hx_pow 44]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 10 * L) (b := 44 * L)
              (by norm_num) (by norm_num) (by omega)
          omega_lt_e_star_D_sq := by
            change N ^ 20 * x ^ 44 < (x ^ 12) ^ 2
            rw [show (x ^ 12) ^ 2 = N⁻¹ ^ (24 * L) by rw [← hx_pow 24]; ring, hx_pow 44]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 24 * L) (b := 44 * L)
              (by norm_num) (by norm_num) (by omega)
          delta_raw_lt_F_eta_K_tax := by
            change N ^ 20 * x ^ 100 < F_slot k * x ^ 17 * x ^ 15
            have hrhs : F_slot k * x ^ 17 * x ^ 15 = N⁻¹ ^ (32 * L + 3) := by
              unfold F_slot
              change N⁻¹ ^ 3 * x ^ 17 * x ^ 15 = N⁻¹ ^ (32 * L + 3)
              rw [mul_assoc, show x ^ 17 * x ^ 15 = N⁻¹ ^ (32 * L) by rw [← hx_pow 32]; ring,
                  pow_add, mul_comm]
            rw [hrhs, hx_pow 100]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 32 * L + 3) (b := 100 * L)
              (by norm_num) (by norm_num) (by omega)
          delta_raw_lt_q_F_tau_0 := by
            change N ^ 20 * x ^ 100 < x ^ 6 * F_slot k * tau_0_tol T k
            have hrhs : x ^ 6 * F_slot k * tau_0_tol T k = N⁻¹ ^ (6 * L + 3 + T) := by
              unfold F_slot tau_0_tol
              change x ^ 6 * N⁻¹ ^ 3 * N⁻¹ ^ T = N⁻¹ ^ (6 * L + 3 + T)
              rw [hx_pow 6, pow_add, pow_add]
            rw [hrhs, hx_pow 100]
            simpa using poly_inv_pow_lt hN_ge (c := 1) (d := 20) (a := 6 * L + 3 + T)
              (b := 100 * L) (by norm_num) (by norm_num) (by omega) } }

/-- Direct last-scale precision schedule validity for all populations `k ≥ 1`
(in particular `2 ≤ k < K_0_trial`). -/
theorem precision_valid_small {k : ℕ} (hk : 1 ≤ k) :
    PrecisionScheduleValid C_P_trial C_2_trial C_6_trial A_trial T_trial L_trial 1 k 1 :=
  precision_valid_small_of_exponents rfl rfl rfl rfl rfl rfl hk

private lemma r_star_le_quarter {A T L K_sched k : ℕ} (hk : 1 ≤ k) :
    (mkPrecisionTable A T L K_sched k).r_star ≤ 1 / 4 := by
  change ((N_prec k)⁻¹ ^ L) ^ 1 / 4 ≤ 1 / 4
  rw [pow_one]
  have hN : (1000 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hinv_pos : 0 < (N_prec k)⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) hN)
  have hinv_le : (N_prec k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) hN)
  have hpow : (N_prec k)⁻¹ ^ L ≤ 1 := pow_le_one₀ hinv_pos.le hinv_le
  linarith

lemma r_star_le_quarter_trial {K_sched k : ℕ} (hk : 1 ≤ k) :
    (trialTable K_sched k).r_star ≤ 1 / 4 := by
  unfold trialTable
  exact r_star_le_quarter hk

/-- Generic lower bound `(N_prec k)⁻¹ ^ c_gap_trial ≤ (N_prec k)⁻¹ ^ m` for any exponent
`m ≤ 19000`, proved before sealing `c_gap_trial` so `^ 19000` never unfolds downstream. -/
lemma inv_pow_c_gap_le_of_le {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 19000) :
    (N_prec k)⁻¹ ^ c_gap_trial ≤ (N_prec k)⁻¹ ^ m := by
  have hcg : m ≤ c_gap_trial := by unfold c_gap_trial; exact hm
  have hN : (1000 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hinv_pos : 0 ≤ (N_prec k)⁻¹ := inv_nonneg.mpr (le_trans (by norm_num) hN)
  have hinv_le : (N_prec k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) hN)
  exact pow_le_pow_of_le_one hinv_pos hinv_le hcg

/-- Base-`x` power comparison `(N_prec k)⁻¹ ^ c_gap_trial ≤ ((trialTable K_sched k).x) ^ m`
for any `m ≤ 228` (`83 * 228 = 18924 ≤ 19000`). -/
lemma inv_pow_c_gap_le_x_pow {K_sched k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 228) :
    (N_prec k)⁻¹ ^ c_gap_trial ≤ ((trialTable K_sched k).x) ^ m := by
  have hx : ((trialTable K_sched k).x) ^ m = (N_prec k)⁻¹ ^ (L_trial * m) := by
    change ((N_prec k)⁻¹ ^ L_trial) ^ m = (N_prec k)⁻¹ ^ (L_trial * m)
    rw [← pow_mul]
  rw [hx]
  exact inv_pow_c_gap_le_of_le hk (by unfold L_trial; omega)

/-- Scaled base-`x` power comparison `(N_prec k)⁻¹ ^ c_gap_trial ≤ ((trialTable K_sched k).x) ^ m / (N_prec k) ^ d`
whenever `83 * m + d ≤ 19000`. -/
lemma inv_pow_c_gap_le_x_pow_div_N_pow {K_sched k m d : ℕ} (hk : 1 ≤ k)
    (hmd : 83 * m + d ≤ 19000) :
    (N_prec k)⁻¹ ^ c_gap_trial ≤ ((trialTable K_sched k).x) ^ m / (N_prec k) ^ d := by
  have hx : ((trialTable K_sched k).x) ^ m / (N_prec k) ^ d =
      (N_prec k)⁻¹ ^ (L_trial * m + d) := by
    change ((N_prec k)⁻¹ ^ L_trial) ^ m / (N_prec k) ^ d = (N_prec k)⁻¹ ^ (L_trial * m + d)
    rw [← pow_mul, div_eq_mul_inv, ← inv_pow, ← pow_add]
  rw [hx]
  exact inv_pow_c_gap_le_of_le hk (by unfold L_trial; omega)

attribute [irreducible] L_trial c_r_trial c_gap_trial

lemma r_star_lt_one {K_sched k : ℕ} (hk : 1 ≤ k) :
    (trialTable K_sched k).r_star < 1 :=
  lt_of_le_of_lt (r_star_le_quarter_trial hk) (by norm_num)

/-! ## Part 2: Query-Caching Monad Transformer (`memoizeRW`, `SpecWithCache`, Tightening) -/

/-- Exact classical association-list lookup. -/
noncomputable def lookupCache {K V : Type} (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: rest =>
      open Classical in
      if k = k' then some v else lookupCache k rest

@[simp]
lemma lookupCache_nil {K V : Type} (k : K) :
    lookupCache k ([] : List (K × V)) = none := rfl

lemma lookupCache_cons_self {K V : Type} (k : K) (v : V) (rest : List (K × V)) :
    lookupCache k ((k, v) :: rest) = some v := by
  classical
  simp [lookupCache]

lemma lookupCache_cons_ne {K V : Type} {k k' : K} (hne : k ≠ k') (v : V)
    (rest : List (K × V)) :
    lookupCache k ((k', v) :: rest) = lookupCache k rest := by
  classical
  simp [lookupCache, hne]

/-- Query-caching transformer on `RWTree n α`: eliminates duplicate `(buyer, a, b)` evaluation
queries and duplicate `(buyer, a, t)` cut queries across buyers sharing the same incoming measure
`buyer : Fin n` (Appendix H.2, lines 3214–3242). -/
noncomputable def memoizeRW {n : ℕ} {α : Type} :
    List ((Fin n × ℝ × ℝ) × ℝ) → List ((Fin n × ℝ × ℝ) × ℝ) → RWTree n α → RWTree n α
  | _, _, .pure x => .pure x
  | ec, cc, .eval i a b k =>
      open Classical in
      match lookupCache (i, a, b) ec with
      | some r => memoizeRW ec cc (k r)
      | none => .eval i a b (fun r => memoizeRW (((i, a, b), r) :: ec) cc (k r))
  | ec, cc, .cut i a t k =>
      open Classical in
      match lookupCache (i, a, t) cc with
      | some b => memoizeRW ec cc (k b)
      | none => .cut i a t (fun b => memoizeRW ec (((i, a, t), b) :: cc) (k b))

/-- Cache-aware query-budget specification on `RWTree n α`: queries already present in `S_e` or
`S_c` incur `0` additional queries, while fresh queries incur `1` query and join the cache set. -/
inductive SpecWithCache {n : ℕ} (V : Fin n → CakeValuation) {α : Type} :
    Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) →
      (α → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop) →
      ℕ → RWTree n α → Prop
  | pure {S_e S_c} {post} {q : ℕ} {x : α} :
      post x S_e S_c →
      SpecWithCache V S_e S_c post q (.pure x)
  | eval_hit {S_e S_c} {post} {q : ℕ} {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      (i, a, b) ∈ S_e →
      SpecWithCache V S_e S_c post q (k ((V i).val (Set.Icc a b))) →
      SpecWithCache V S_e S_c post q (.eval i a b k)
  | eval_miss {S_e S_c} {post} {q : ℕ} {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      open Classical in
      0 ≤ a → a ≤ b → b ≤ 1 →
      SpecWithCache V (insert (i, a, b) S_e) S_c post q (k ((V i).val (Set.Icc a b))) →
      SpecWithCache V S_e S_c post (q + 1) (.eval i a b k)
  | cut_hit {S_e S_c} {post} {q : ℕ} {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      (i, a, t) ∈ S_c →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t →
        SpecWithCache V S_e S_c post q (k b)) →
      SpecWithCache V S_e S_c post q (.cut i a t k)
  | cut_miss {S_e S_c} {post} {q : ℕ} {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      open Classical in
      0 ≤ a → a ≤ 1 → 0 ≤ t → t ≤ (V i).val (Set.Icc a 1) →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t →
        SpecWithCache V S_e (insert (i, a, t) S_c) post q (k b)) →
      SpecWithCache V S_e S_c post (q + 1) (.cut i a t k)

lemma SpecWithCache.mono_budget {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {S_e S_c : Finset (Fin n × ℝ × ℝ)}
    {post : α → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    {q₁ : ℕ} {t : RWTree n α} (hs : SpecWithCache V S_e S_c post q₁ t) :
    ∀ {q₂ : ℕ}, q₁ ≤ q₂ → SpecWithCache V S_e S_c post q₂ t := by
  induction hs with
  | pure hp =>
      intro q₂ _
      exact .pure hp
  | eval_hit hmem _ ih =>
      intro q₂ hle
      exact .eval_hit hmem (ih hle)
  | eval_miss ha0 hab hb1 _ ih =>
      intro q₂ hle
      rcases q₂ with _ | q₂'
      · omega
      · exact .eval_miss ha0 hab hb1 (ih (Nat.le_of_succ_le_succ hle))
  | cut_hit hmem _ ih =>
      intro q₂ hle
      exact .cut_hit hmem (fun b h1 h2 h3 => ih b h1 h2 h3 hle)
  | cut_miss ha0 ha1 ht0 ht1 _ ih =>
      intro q₂ hle
      rcases q₂ with _ | q₂'
      · omega
      · exact .cut_miss ha0 ha1 ht0 ht1
          (fun b h1 h2 h3 => ih b h1 h2 h3 (Nat.le_of_succ_le_succ hle))

lemma SpecWithCache.mono_post {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {S_e S_c : Finset (Fin n × ℝ × ℝ)}
    {post₁ post₂ : α → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    (himp : ∀ x Se Sc, post₁ x Se Sc → post₂ x Se Sc)
    {q : ℕ} {t : RWTree n α} (hs : SpecWithCache V S_e S_c post₁ q t) :
    SpecWithCache V S_e S_c post₂ q t := by
  induction hs with
  | pure hp => exact .pure (himp _ _ _ hp)
  | eval_hit hmem _ ih => exact .eval_hit hmem (ih himp)
  | eval_miss ha0 hab hb1 _ ih => exact .eval_miss ha0 hab hb1 (ih himp)
  | cut_hit hmem _ ih => exact .cut_hit hmem (fun b h1 h2 h3 => ih b h1 h2 h3 himp)
  | cut_miss ha0 ha1 ht0 ht1 _ ih =>
      exact .cut_miss ha0 ha1 ht0 ht1 (fun b h1 h2 h3 => ih b h1 h2 h3 himp)

lemma SpecWithCache.bind {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {S_e S_c : Finset (Fin n × ℝ × ℝ)}
    {postA : α → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    {postB : β → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    {q₁ q₂ : ℕ} {t₁ : RWTree n α} {t₂ : α → RWTree n β}
    (h₁ : SpecWithCache V S_e S_c postA q₁ t₁)
    (h₂ : ∀ x Se Sc, postA x Se Sc → SpecWithCache V Se Sc postB q₂ (t₂ x)) :
    SpecWithCache V S_e S_c postB (q₁ + q₂) (t₁.bind t₂) := by
  induction h₁ with
  | @pure Se Sc _ q x hp =>
      dsimp [RWTree.bind]
      exact (h₂ x Se Sc hp).mono_budget (Nat.le_add_left q₂ q)
  | eval_hit hmem _ ih =>
      dsimp [RWTree.bind]
      exact .eval_hit hmem (ih h₂)
  | @eval_miss _ _ _ q _ _ _ _ ha0 hab hb1 _ ih =>
      dsimp [RWTree.bind]
      rw [Nat.add_right_comm q 1 q₂]
      exact .eval_miss ha0 hab hb1 (ih h₂)
  | cut_hit hmem _ ih =>
      dsimp [RWTree.bind]
      exact .cut_hit hmem (fun b h1 h2 h3 => ih b h1 h2 h3 h₂)
  | @cut_miss _ _ _ q _ _ _ _ ha0 ha1 ht0 ht1 _ ih =>
      dsimp [RWTree.bind]
      rw [Nat.add_right_comm q 1 q₂]
      exact .cut_miss ha0 ha1 ht0 ht1 (fun b h1 h2 h3 => ih b h1 h2 h3 h₂)

lemma SpecWithCache.map {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {S_e S_c : Finset (Fin n × ℝ × ℝ)}
    {postA : α → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    {postB : β → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    {q : ℕ} {t : RWTree n α} {f : α → β}
    (ht : SpecWithCache V S_e S_c postA q t)
    (hf : ∀ x Se Sc, postA x Se Sc → postB (f x) Se Sc) :
    SpecWithCache V S_e S_c postB q (t.map f) := by
  have h := ht.bind (q₂ := 0) (t₂ := fun x => .pure (f x)) (fun x Se Sc hx => .pure (hf x Se Sc hx))
  simpa [RWTree.map] using h

/-- Every ordinary `RWTree.Spec` embeds directly into `SpecWithCache` with unchanged budget. -/
lemma SpecWithCache.of_spec {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → Prop} {q : ℕ} {t : RWTree n α} (hs : RWTree.Spec V post q t) :
    ∀ S_e S_c : Finset (Fin n × ℝ × ℝ),
      SpecWithCache V S_e S_c (fun x _ _ => post x) q t := by
  induction hs with
  | pure hp =>
      intro S_e S_c
      exact .pure hp
  | eval ha0 hab hb1 _ ih =>
      intro S_e S_c
      exact .eval_miss ha0 hab hb1 (ih _ _)
  | cut ha0 ha1 ht0 ht1 _ ih =>
      intro S_e S_c
      exact .cut_miss ha0 ha1 ht0 ht1 (fun b h1 h2 h3 => ih b h1 h2 h3 _ _)

private def EvalCacheValid {n : ℕ} (V : Fin n → CakeValuation)
    (ec : List ((Fin n × ℝ × ℝ) × ℝ)) (S_e : Finset (Fin n × ℝ × ℝ)) : Prop :=
  (∀ key ∈ S_e, ∃ r, lookupCache key ec = some r) ∧
  (∀ key r, lookupCache key ec = some r → r = (V key.1).val (Set.Icc key.2.1 key.2.2))

private def CutCacheValid {n : ℕ} (V : Fin n → CakeValuation)
    (cc : List ((Fin n × ℝ × ℝ) × ℝ)) (S_c : Finset (Fin n × ℝ × ℝ)) : Prop :=
  (∀ key ∈ S_c, ∃ b, lookupCache key cc = some b) ∧
  (∀ key b, lookupCache key cc = some b →
    key.2.1 ≤ b ∧ b ≤ 1 ∧ (V key.1).val (Set.Icc key.2.1 b) = key.2.2)

private lemma memoizeRW_tighten_aux {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {S_e S_c : Finset (Fin n × ℝ × ℝ)}
    {cpost : α → Finset (Fin n × ℝ × ℝ) → Finset (Fin n × ℝ × ℝ) → Prop}
    {q_tight : ℕ} {t : RWTree n α}
    (hc : SpecWithCache V S_e S_c cpost q_tight t) :
    ∀ {post : α → Prop} {q_big : ℕ},
      RWTree.Spec V post q_big t →
      ∀ (ec : List ((Fin n × ℝ × ℝ) × ℝ)) (cc : List ((Fin n × ℝ × ℝ) × ℝ)),
      EvalCacheValid V ec S_e →
      CutCacheValid V cc S_c →
      RWTree.Spec V post q_tight (memoizeRW ec cc t) := by
  classical
  induction hc with
  | pure _ =>
      intro post q_big hs ec cc _ _
      cases hs with
      | pure hp =>
          dsimp [memoizeRW]
          exact .pure hp
  | @eval_hit Se Sc _ q i a b k hmem _ ih =>
      intro post q_big hs ec cc hec hcc
      cases hs with
      | eval _ _ _ hs_next =>
          obtain ⟨r, hr_look⟩ := hec.1 (i, a, b) hmem
          have hr_eq : r = (V i).val (Set.Icc a b) := hec.2 (i, a, b) r hr_look
          simp only [memoizeRW, hr_look]
          rw [hr_eq]
          exact ih hs_next ec cc hec hcc
  | @eval_miss Se Sc _ q i a b k ha0 hab hb1 _ ih =>
      intro post q_big hs ec cc hec hcc
      cases hs with
      | eval _ _ _ hs_next =>
          rw [memoizeRW]
          cases hlook : lookupCache (i, a, b) ec with
          | some r =>
              dsimp only
              have hr_eq : r = (V i).val (Set.Icc a b) := hec.2 (i, a, b) r hlook
              have hec' : EvalCacheValid V ec (insert (i, a, b) Se) := by
                refine ⟨fun key hkey => ?_, hec.2⟩
                rcases Finset.mem_insert.mp hkey with rfl | hmem
                · exact ⟨r, hlook⟩
                · exact hec.1 key hmem
              rw [hr_eq]
              exact (ih hs_next ec cc hec' hcc).mono_budget (Nat.le_succ q)
          | none =>
              dsimp only
              refine .eval ha0 hab hb1 ?_
              have hec' : EvalCacheValid V (((i, a, b), (V i).val (Set.Icc a b)) :: ec)
                  (insert (i, a, b) Se) := by
                refine ⟨fun key hkey => ?_, fun key r hr => ?_⟩
                · rcases Finset.mem_insert.mp hkey with rfl | hmem
                  · exact ⟨_, lookupCache_cons_self _ _ _⟩
                  · by_cases heq : key = (i, a, b)
                    · subst heq; exact ⟨_, lookupCache_cons_self _ _ _⟩
                    · rw [lookupCache_cons_ne heq]; exact hec.1 key hmem
                · by_cases heq : key = (i, a, b)
                  · subst heq
                    rw [lookupCache_cons_self] at hr
                    exact Option.some.inj hr.symm
                  · rw [lookupCache_cons_ne heq] at hr
                    exact hec.2 key r hr
              exact ih hs_next _ cc hec' hcc
  | @cut_hit Se Sc _ q i a t_val k hmem _ ih =>
      intro post q_big hs ec cc hec hcc
      cases hs with
      | cut _ _ _ _ hs_next =>
          obtain ⟨b, hb_look⟩ := hcc.1 (i, a, t_val) hmem
          obtain ⟨hab, hb1, hval⟩ := hcc.2 (i, a, t_val) b hb_look
          simp only [memoizeRW, hb_look]
          exact ih b hab hb1 hval (hs_next b hab hb1 hval) ec cc hec hcc
  | @cut_miss Se Sc _ q i a t_val k ha0 ha1 ht0 ht1 _ ih =>
      intro post q_big hs ec cc hec hcc
      cases hs with
      | cut _ _ _ _ hs_next =>
          rw [memoizeRW]
          cases hlook : lookupCache (i, a, t_val) cc with
          | some b =>
              dsimp only
              obtain ⟨hab, hb1, hval⟩ := hcc.2 (i, a, t_val) b hlook
              have hcc' : CutCacheValid V cc (insert (i, a, t_val) Sc) := by
                refine ⟨fun key hkey => ?_, hcc.2⟩
                rcases Finset.mem_insert.mp hkey with rfl | hmem
                · exact ⟨b, hlook⟩
                · exact hcc.1 key hmem
              exact (ih b hab hb1 hval (hs_next b hab hb1 hval) ec cc hec hcc').mono_budget
                (Nat.le_succ q)
          | none =>
              dsimp only
              refine .cut ha0 ha1 ht0 ht1 fun b hab hb1 hval => ?_
              have hcc' : CutCacheValid V (((i, a, t_val), b) :: cc)
                  (insert (i, a, t_val) Sc) := by
                refine ⟨fun key hkey => ?_, fun key r hr => ?_⟩
                · rcases Finset.mem_insert.mp hkey with rfl | hmem
                  · exact ⟨b, lookupCache_cons_self _ _ _⟩
                  · by_cases heq : key = (i, a, t_val)
                    · subst heq; exact ⟨b, lookupCache_cons_self _ _ _⟩
                    · rw [lookupCache_cons_ne heq]; exact hcc.1 key hmem
                · by_cases heq : key = (i, a, t_val)
                  · subst heq
                    rw [lookupCache_cons_self] at hr
                    have hrb : r = b := Option.some.inj hr.symm
                    subst hrb
                    exact ⟨hab, hb1, hval⟩
                  · rw [lookupCache_cons_ne heq] at hr
                    exact hcc.2 key r hr
              exact ih b hab hb1 hval (hs_next b hab hb1 hval) ec _ hec hcc'

/-- **Master Query-Cache Tightening Theorem**:
Any `RWTree n α` subroutine `t` satisfying a full mathematical postcondition `RWTree.Spec V post q_big t`
and a cache-aware query bound `SpecWithCache V ∅ ∅ (fun _ _ _ => True) q_tight t` automatically
satisfies `RWTree.Spec V post q_tight (memoizeRW [] [] t)` with **100% of `post` preserved** and
budget tightened to `q_tight`. -/
theorem memoizeRW_tighten_spec {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → Prop} {q_big q_tight : ℕ} {t : RWTree n α}
    (hs : RWTree.Spec V post q_big t)
    (hc : SpecWithCache V ∅ ∅ (fun _ _ _ => True) q_tight t) :
    RWTree.Spec V post q_tight (memoizeRW [] [] t) := by
  classical
  refine memoizeRW_tighten_aux hc hs [] [] ?_ ?_
  · exact And.intro (fun _ h => nomatch h) (fun _ _ h => nomatch h)
  · exact And.intro (fun _ h => nomatch h) (fun _ _ h => nomatch h)

/-- Cache-aware query bound for `B.evalSlotOnFinset S aud`: evaluates slot `S` across all buyers
in `aud` using at most `(aud.image B.buyerIdx).card` distinct queries! -/
lemma specWithCache_evalSlotOnFinset {n : ℕ} {Buyer : Type} [DecidableEq Buyer]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation) (S : CakeSlot)
    (aud : Finset Buyer) (S_e S_c : Finset (Fin n × ℝ × ℝ)) :
    SpecWithCache V S_e S_c
      (fun fn _ _ => ∀ j ∈ aud, fn j = B.normVal V j S.toSet)
      (aud.image B.buyerIdx).card
      (B.evalSlotOnFinset S aud) := by
  classical
  unfold EntranceBank.evalSlotOnFinset
  suffices hlist : ∀ (l : List Buyer) (Se : Finset (Fin n × ℝ × ℝ)) (seen : Finset (Fin n)),
      (∀ idx ∈ seen, (idx, S.leftEnd, S.rightEnd) ∈ Se) →
      SpecWithCache V Se S_c
        (fun fn _ _ => ∀ j ∈ l, fn j = B.normVal V j S.toSet)
        ((l.toFinset.image B.buyerIdx) \ seen).card
        (B.evalSlotOnList S l) by
    have h0 := hlist aud.toList S_e ∅ (fun _ h => nomatch h)
    have hset : (aud.toList.toFinset.image B.buyerIdx) \ ∅ = aud.image B.buyerIdx := by
      simp
    rw [hset] at h0
    exact h0.mono_post fun fn _ _ hfn j hj => hfn j (Finset.mem_toList.mpr hj)
  intro l
  induction l with
  | nil =>
      intro Se seen _
      exact .pure (fun _ h => nomatch h)
  | cons i rest ih =>
      intro Se seen hseen
      simp only [EntranceBank.evalSlotOnList]
      by_cases hmem : B.buyerIdx i ∈ seen
      · have hhit : SpecWithCache V Se S_c
            (fun v Se' Sc' => v = B.normVal V i S.toSet ∧ Se' = Se ∧ Sc' = S_c)
            0 (B.evalNormSlot i S) :=
          .eval_hit (hseen (B.buyerIdx i) hmem)
            (.pure ⟨(B.normVal_slot_eq_raw_div V i S).symm, rfl, rfl⟩)
        have hstep := hhit.bind
            (postB := fun (fn : Buyer → ℝ) _ _ => ∀ j ∈ i :: rest, fn j = B.normVal V j S.toSet)
            fun v Se' Sc' ⟨hv, hSe', hSc'⟩ => by
          rw [hSe', hSc']
          exact (ih Se seen hseen).map (f := fun fn j => if j = i then v else fn j)
            (postB := fun (fn : Buyer → ℝ) _ _ => ∀ j ∈ i :: rest, fn j = B.normVal V j S.toSet)
            fun fn _ _ hfn j hj => by
              by_cases hji : j = i
              · subst hji; simp [hv]
              · rcases List.mem_cons.mp hj with hEq | hmem'
                · exact absurd hEq hji
                · simp [hji, hfn j hmem']
        rw [zero_add] at hstep
        refine hstep.mono_budget ?_
        apply Finset.card_le_card
        intro idx hidx
        rw [Finset.mem_sdiff] at hidx ⊢
        refine ⟨?_, hidx.2⟩
        rcases Finset.mem_image.mp hidx.1 with ⟨j, hj, rfl⟩
        exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr (List.mem_cons_of_mem i
          (List.mem_toFinset.mp hj)), rfl⟩
      · have hmiss : SpecWithCache V Se S_c
            (fun v Se' Sc' =>
              v = B.normVal V i S.toSet ∧
              Se' = insert (B.buyerIdx i, S.leftEnd, S.rightEnd) Se ∧ Sc' = S_c)
            1 (B.evalNormSlot i S) :=
          .eval_miss S.hLeft S.hLe S.hRight
            (.pure ⟨(B.normVal_slot_eq_raw_div V i S).symm, rfl, rfl⟩)
        have hseen' : ∀ idx ∈ insert (B.buyerIdx i) seen,
            (idx, S.leftEnd, S.rightEnd) ∈ insert (B.buyerIdx i, S.leftEnd, S.rightEnd) Se := by
          intro idx hidx
          rcases Finset.mem_insert.mp hidx with rfl | h0
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hseen idx h0)
        have hstep := hmiss.bind
            (postB := fun (fn : Buyer → ℝ) _ _ => ∀ j ∈ i :: rest, fn j = B.normVal V j S.toSet)
            fun v Se' Sc' ⟨hv, hSe', hSc'⟩ => by
          rw [hSe', hSc']
          exact (ih _ (insert (B.buyerIdx i) seen) hseen').map
            (f := fun fn j => if j = i then v else fn j)
            (postB := fun (fn : Buyer → ℝ) _ _ => ∀ j ∈ i :: rest, fn j = B.normVal V j S.toSet)
            fun fn _ _ hfn j hj => by
              by_cases hji : j = i
              · subst hji; simp [hv]
              · rcases List.mem_cons.mp hj with hEq | hmem'
                · exact absurd hEq hji
                · simp [hji, hfn j hmem']
        refine hstep.mono_budget ?_
        have hsub : (rest.toFinset.image B.buyerIdx) \ insert (B.buyerIdx i) seen ⊆
            (((i :: rest).toFinset.image B.buyerIdx) \ seen).erase (B.buyerIdx i) := by
          intro idx hidx
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hidx
          rw [Finset.mem_erase, Finset.mem_sdiff]
          refine ⟨hidx.2.1, ?_, hidx.2.2⟩
          rcases Finset.mem_image.mp hidx.1 with ⟨j, hj, rfl⟩
          exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr
            (List.mem_cons_of_mem i (List.mem_toFinset.mp hj)), rfl⟩
        have hin : B.buyerIdx i ∈ ((i :: rest).toFinset.image B.buyerIdx) \ seen := by
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr List.mem_cons_self, rfl⟩, hmem⟩
        have hcard_le := Finset.card_le_card hsub
        have herase := Finset.card_erase_add_one hin
        omega

/-- Cache-aware query bound for `B.markSlotOnFinset S valS target aud` whenever the raw target
`target i * B.rawBankVal i = rawTarget (B.buyerIdx i)` depends only on the incoming measure
`B.buyerIdx i`: uses at most `(aud.image B.buyerIdx).card` distinct queries! -/
lemma specWithCache_markSlotOnFinset {n : ℕ} {Buyer : Type} [DecidableEq Buyer]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation) (S : CakeSlot)
    (valS target : Buyer → ℝ) (rawTarget : Fin n → ℝ) (aud : Finset Buyer)
    (hok : ∀ i ∈ aud, valS i = B.normVal V i S.toSet ∧ 0 ≤ target i ∧ target i ≤ valS i ∧
      target i * B.rawBankVal i = rawTarget (B.buyerIdx i))
    (S_e S_c : Finset (Fin n × ℝ × ℝ)) :
    SpecWithCache V S_e S_c
      (fun fn _ _ => ∀ j ∈ aud, B.MarkPost V j S (target j) (fn j))
      (aud.image B.buyerIdx).card
      (B.markSlotOnFinset S valS target aud) := by
  classical
  unfold EntranceBank.markSlotOnFinset
  suffices hlist : ∀ (l : List Buyer)
      (hl : ∀ i ∈ l, valS i = B.normVal V i S.toSet ∧ 0 ≤ target i ∧ target i ≤ valS i ∧
        target i * B.rawBankVal i = rawTarget (B.buyerIdx i))
      (Sc : Finset (Fin n × ℝ × ℝ)) (seen : Finset (Fin n)),
      (∀ idx ∈ seen, (idx, S.leftEnd, rawTarget idx) ∈ Sc) →
      SpecWithCache V S_e Sc
        (fun fn _ _ => ∀ j ∈ l, B.MarkPost V j S (target j) (fn j))
        ((l.toFinset.image B.buyerIdx) \ seen).card
        (B.markSlotOnList S valS target l) by
    have h0 := hlist aud.toList (fun i hi => hok i (Finset.mem_toList.mp hi)) S_c ∅
      (fun _ h => nomatch h)
    have hset : (aud.toList.toFinset.image B.buyerIdx) \ ∅ = aud.image B.buyerIdx := by
      simp
    rw [hset] at h0
    exact h0.mono_post fun fn _ _ hfn j hj => hfn j (Finset.mem_toList.mpr hj)
  intro l
  induction l with
  | nil =>
      intro _ Sc seen _
      exact .pure (fun _ h => nomatch h)
  | cons i rest ih =>
      intro hl Sc seen hseen
      simp only [EntranceBank.markSlotOnList]
      obtain ⟨hval, ht0, htS, hraw_eq⟩ := hl i List.mem_cons_self
      have hrest := fun j hj => hl j (List.mem_cons_of_mem i hj)
      have hspec_one := B.spec_markNormTarget V i S hval ht0 htS
      have hsub_keep : (rest.toFinset.image B.buyerIdx) \ seen ⊆
          ((i :: rest).toFinset.image B.buyerIdx) \ seen := by
        intro idx hidx
        rw [Finset.mem_sdiff] at hidx ⊢
        refine ⟨?_, hidx.2⟩
        rcases Finset.mem_image.mp hidx.1 with ⟨j, hj, rfl⟩
        exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr
          (List.mem_cons_of_mem i (List.mem_toFinset.mp hj)), rfl⟩
      unfold EntranceBank.markNormTarget at hspec_one ⊢
      split_ifs with hle0 hlt
      · simp only [hle0, ↓reduceIte] at hspec_one
        cases hspec_one with
        | pure hmp =>
            dsimp [RWTree.bind]
            refine ((ih hrest Sc seen hseen).map fun fn _ _ hfn j hj => ?_).mono_budget
              (Finset.card_le_card hsub_keep)
            by_cases hji : j = i
            · subst hji; simpa using hmp
            · simp only [List.mem_cons, hji, false_or] at hj
              simpa [hji] using hfn j hj
      · simp only [hle0, hlt, ↓reduceIte] at hspec_one
        by_cases hmem : B.buyerIdx i ∈ seen
        · have hmem_Sc : (B.buyerIdx i, S.leftEnd, target i * B.rawBankVal i) ∈ Sc := by
            rw [hraw_eq]; exact hseen (B.buyerIdx i) hmem
          cases hspec_one with
          | cut _ _ _ _ hk_post =>
              have hhit : SpecWithCache V S_e Sc
                  (fun x Se' Sc' => B.MarkPost V i S (target i) x ∧ Se' = S_e ∧ Sc' = Sc)
                  0 (RWTree.askCut (B.buyerIdx i) S.leftEnd (target i * B.rawBankVal i)) := by
                refine .cut_hit hmem_Sc fun b h1 h2 h3 => ?_
                cases hk_post b h1 h2 h3 with
                | pure hmp => exact .pure ⟨hmp, rfl, rfl⟩
              have hstep := hhit.bind
                  (postB := fun (fn : Buyer → ℝ) _ _ =>
                    ∀ j ∈ i :: rest, B.MarkPost V j S (target j) (fn j))
                  fun x Se' Sc' ⟨hx, hSe', hSc'⟩ => by
                rw [hSe', hSc']
                exact (ih hrest Sc seen hseen).map
                  (f := fun fn j => if j = i then x else fn j)
                  (postB := fun (fn : Buyer → ℝ) _ _ =>
                    ∀ j ∈ i :: rest, B.MarkPost V j S (target j) (fn j))
                  fun fn _ _ hfn j hj => by
                    by_cases hji : j = i
                    · subst hji; simpa using hx
                    · rcases List.mem_cons.mp hj with hEq | hmem'
                      · exact absurd hEq hji
                      · simpa [hji] using hfn j hmem'
              rw [zero_add] at hstep
              exact hstep.mono_budget (Finset.card_le_card hsub_keep)
        · cases hspec_one with
          | cut ha0 ha1 ht0' ht1' hk_post =>
              have hmiss : SpecWithCache V S_e Sc
                  (fun x Se' Sc' => B.MarkPost V i S (target i) x ∧ Se' = S_e ∧
                    Sc' = insert (B.buyerIdx i, S.leftEnd, target i * B.rawBankVal i) Sc)
                  1 (RWTree.askCut (B.buyerIdx i) S.leftEnd (target i * B.rawBankVal i)) := by
                refine .cut_miss ha0 ha1 ht0' ht1' fun b h1 h2 h3 => ?_
                cases hk_post b h1 h2 h3 with
                | pure hmp => exact .pure ⟨hmp, rfl, rfl⟩
              have hseen' : ∀ idx ∈ insert (B.buyerIdx i) seen,
                  (idx, S.leftEnd, rawTarget idx) ∈
                    insert (B.buyerIdx i, S.leftEnd, target i * B.rawBankVal i) Sc := by
                intro idx hidx
                rcases Finset.mem_insert.mp hidx with rfl | h0
                · rw [hraw_eq]; exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hseen idx h0)
              have hstep := hmiss.bind
                  (postB := fun (fn : Buyer → ℝ) _ _ =>
                    ∀ j ∈ i :: rest, B.MarkPost V j S (target j) (fn j))
                  fun x Se' Sc' ⟨hx, hSe', hSc'⟩ => by
                rw [hSe', hSc']
                exact (ih hrest _ (insert (B.buyerIdx i) seen) hseen').map
                  (f := fun fn j => if j = i then x else fn j)
                  (postB := fun (fn : Buyer → ℝ) _ _ =>
                    ∀ j ∈ i :: rest, B.MarkPost V j S (target j) (fn j))
                  fun fn _ _ hfn j hj => by
                    by_cases hji : j = i
                    · subst hji; simpa using hx
                    · rcases List.mem_cons.mp hj with hEq | hmem'
                      · exact absurd hEq hji
                      · simpa [hji] using hfn j hmem'
              refine hstep.mono_budget ?_
              have hsub : (rest.toFinset.image B.buyerIdx) \ insert (B.buyerIdx i) seen ⊆
                  (((i :: rest).toFinset.image B.buyerIdx) \ seen).erase (B.buyerIdx i) := by
                intro idx hidx
                rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hidx
                rw [Finset.mem_erase, Finset.mem_sdiff]
                refine ⟨hidx.2.1, ?_, hidx.2.2⟩
                rcases Finset.mem_image.mp hidx.1 with ⟨j, hj, rfl⟩
                exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr
                  (List.mem_cons_of_mem i (List.mem_toFinset.mp hj)), rfl⟩
              have hin : B.buyerIdx i ∈ ((i :: rest).toFinset.image B.buyerIdx) \ seen := by
                rw [Finset.mem_sdiff]
                exact ⟨Finset.mem_image.mpr
                  ⟨i, List.mem_toFinset.mpr List.mem_cons_self, rfl⟩, hmem⟩
              have hcard_le := Finset.card_le_card hsub
              have herase := Finset.card_erase_add_one hin
              omega
      · simp only [hle0, hlt, ↓reduceIte] at hspec_one
        cases hspec_one with
        | pure hmp =>
            dsimp [RWTree.bind]
            refine ((ih hrest Sc seen hseen).map fun fn _ _ hfn j hj => ?_).mono_budget
              (Finset.card_le_card hsub_keep)
            by_cases hji : j = i
            · subst hji; simpa using hmp
            · simp only [List.mem_cons, hji, false_or] at hj
              simpa [hji] using hfn j hj

/-! ## Part 3: Chart Valuation Restriction and `liftToChart` Monad Translator -/

/-- Restrict a `CakeValuation` to a physical `bank : Chart`, keeping `[0, 1]` coordinates so that
any unit-interval `RWTree` protocol runs transparently on `bank.toSet`. -/
noncomputable def restrictValuation (v : CakeValuation) (bank : Chart) : CakeValuation where
  measure := v.measure.restrict bank.toSet
  supp := by
    rw [Measure.restrict_apply measurableSet_cake.compl]
    exact measure_mono_null Set.inter_subset_left v.supp
  isFinite := inferInstance
  noAtoms := ⟨fun s ha => by
    have hB : MeasurableSet bank.toSet := Chart.measurableSet_toSet bank
    refine v.noAtoms.not_isAtom (s ∩ bank.toSet) ⟨ha.measurableSet.inter hB, ?_, ?_⟩
    · rw [← Measure.restrict_apply ha.measurableSet]
      exact ha.pos
    · intro t hts ht
      have htb : t ∩ bank.toSet = t :=
        Set.inter_eq_left.mpr (hts.trans Set.inter_subset_right)
      have hres := ha.measure_eq_zero_or_eq' t (hts.trans Set.inter_subset_left) ht
      rwa [Measure.restrict_apply ht, htb, Measure.restrict_apply ha.measurableSet] at hres⟩

@[simp]
lemma restrictValuation_val (v : CakeValuation) (bank : Chart) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (restrictValuation v bank).val S = v.val (bank.toSet ∩ S) := by
  simp only [CakeValuation.val, restrictValuation, Measure.real,
    Measure.restrict_apply hS, Set.inter_comm]

lemma restrictValuation_val_cake (v : CakeValuation) {bank : Chart} (hbank : bank.Valid) :
    (restrictValuation v bank).val Cake = v.val bank.toSet := by
  rw [restrictValuation_val v bank measurableSet_cake,
    Set.inter_eq_left.mpr hbank.subset_cake]

lemma restrictValuation_val_seg (v : CakeValuation) (bank : Chart) (box : ChartSeg) :
    (restrictValuation v bank).val box.toSet = v.val (bank.restrict box).toSet := by
  rw [restrictValuation_val v bank box.measurableSet_toSet, bank.restrict_toSet]

/-- Cut point finder on a valid chart `W` starting at `a ∈ [0, 1]` for target `t`, returning
`x ∈ [a, 1]` such that `(restrictValuation (V i) W).val (Set.Icc a x) = t` using at most `3`
Robertson–Webb queries (`≤ 2` endpoint evals + `≤ 1` cut), **independent of `W.segs.length`**. -/
noncomputable def cutChartIntervalPoint {n : ℕ} (W : Chart) (a : ℝ)
    (i : Fin n) (wvals : List ℝ) (t : ℝ) : RWTree n ℝ :=
  if t ≤ 0 then
    .pure a
  else
    (evalChartIntervalWithSegs W ⟨a, 1, true⟩ i wvals).bind fun (_, subVals) =>
      findCutPointPos i 1 (W.restrict ⟨a, 1, true⟩).segs subVals t

lemma cutChartIntervalPoint_spec {n : ℕ} (V : Fin n → CakeValuation)
    (W : Chart) (a : ℝ) (i : Fin n) (wvals : List ℝ) (t : ℝ)
    (hW : W.Valid) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hwvals : wvals = W.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (ht0 : 0 ≤ t) (ht1 : t ≤ (restrictValuation (V i) W).val (Set.Icc a 1)) :
    RWTree.Spec V
      (fun x => a ≤ x ∧ x ≤ 1 ∧ (restrictValuation (V i) W).val (Set.Icc a x) = t)
      3 (cutChartIntervalPoint W a i wvals t) := by
  unfold cutChartIntervalPoint
  split_ifs with hle0
  · have ht_eq : t = 0 := le_antisymm hle0 ht0
    refine .pure ⟨le_rfl, ha1, ?_⟩
    rw [Set.Icc_self, (restrictValuation (V i) W).val_singleton, ht_eq]
  · have ht_pos : 0 < t := lt_of_not_ge hle0
    let box : ChartSeg := ⟨a, 1, true⟩
    have hbox_toSet : box.toSet = Set.Icc a 1 := by simp [box, ChartSeg.toSet]
    have ht1_box : t ≤ (V i).val (W.restrict box).toSet := by
      rwa [← restrictValuation_val_seg (V i) W box, hbox_toSet]
    have hsub_ab : ∀ s' ∈ (W.restrict box).segs, a ≤ s'.a ∧ s'.b ≤ 1 := by
      intro s' hs'
      rcases List.mem_filterMap.mp hs' with ⟨s, _, hopt⟩
      rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
      exact ⟨le_max_right _ _, min_le_right _ _⟩
    change RWTree.Spec V _ (2 + 1) _
    refine (evalChartIntervalWithSegs_spec V W box i wvals hW hwvals).bind ?_
    rintro ⟨sumVal, subVals⟩ ⟨_hsum, hsub⟩
    dsimp only at hsub
    have hsum_eq : subVals.sum = (V i).val (W.restrict box).toSet := by
      rw [(W.restrict_valid hW box).val_toSet (V i), hsub]
    refine (findCutPointPos_spec V i a 1 (W.restrict box).segs subVals t
      (W.restrict_valid hW box) hsub_ab hsub ht_pos (hsum_eq.symm ▸ ht1_box)).mono_post ?_
    rintro x ⟨_, hax, hx1, hval_inter⟩
    refine ⟨hax, hx1, ?_⟩
    have hico_sub : Set.Ico a x ⊆ box.toSet := by
      rw [hbox_toSet]
      intro y hy
      exact ⟨hy.1, hy.2.le.trans hx1⟩
    have hset_eq : (W.restrict box).toSet ∩ Set.Ico a x = W.toSet ∩ Set.Ico a x := by
      rw [W.restrict_toSet, Set.inter_assoc, Set.inter_eq_right.mpr hico_sub]
    rw [hset_eq] at hval_inter
    have hseg : (⟨a, x, false⟩ : ChartSeg).toSet = Set.Ico a x := by simp [ChartSeg.toSet]
    rw [← (⟨a, x, false⟩ : ChartSeg).val_toSet (restrictValuation (V i) W) hax, hseg,
      restrictValuation_val (V i) W measurableSet_Ico]
    exact hval_inter

/-- Translate any unit-interval `RWTree n α` protocol onto a multi-segment `bank : Chart` using
recorded segment values `bvals i` for each buyer `i`, multiplying query count by at most `3` and
remaining completely independent of `bank.segs.length`! -/
noncomputable def liftToChart {n : ℕ} {α : Type} (bank : Chart) (bvals : Fin n → List ℝ) :
    RWTree n α → RWTree n α
  | .pure x => .pure x
  | .eval i a b k =>
      (evalChartInterval bank ⟨a, b, true⟩ i (bvals i)).bind fun v =>
        liftToChart bank bvals (k v)
  | .cut i a t k =>
      (cutChartIntervalPoint bank a i (bvals i) t).bind fun x =>
        liftToChart bank bvals (k x)

/-- **Master `liftToChart` Soundness and `3 * q` Query Bound Theorem**:
Any `RWTree.Spec` proved on `[0, 1]` against `fun i => restrictValuation (V i) bank` lifts to a
genuine `RWTree.Spec V` on `bank` within `3 * q` queries! -/
theorem liftToChart_spec {n : ℕ} (V : Fin n → CakeValuation)
    (bank : Chart) (bvals : Fin n → List ℝ)
    (hbank : bank.Valid)
    (hbvals : ∀ i : Fin n, bvals i = bank.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    {α : Type} {post : α → Prop} {q : ℕ} {t : RWTree n α}
    (hs : RWTree.Spec (fun i => restrictValuation (V i) bank) post q t) :
    RWTree.Spec V post (3 * q) (liftToChart bank bvals t) := by
  induction hs with
  | @pure q' x hp =>
      dsimp [liftToChart]
      exact .pure hp
  | @eval q' i a b k ha0 hab hb1 _ ih =>
      dsimp [liftToChart]
      have hev := evalChartInterval_spec V bank ⟨a, b, true⟩ i (bvals i) hbank (hbvals i)
      have hbind := hev.bind (t₂ := fun v => liftToChart bank bvals (k v)) fun v hv => by
        have hbox : (⟨a, b, true⟩ : ChartSeg).toSet = Set.Icc a b := by simp [ChartSeg.toSet]
        have hv' : v = (restrictValuation (V i) bank).val (Set.Icc a b) := by
          rw [hv, ← restrictValuation_val_seg (V i) bank ⟨a, b, true⟩, hbox]
        rw [hv']
        exact ih
      exact hbind.mono_budget (by omega)
  | @cut q' i a t_val k ha0 ha1 ht0 ht1 _ ih =>
      dsimp [liftToChart]
      have hcut := cutChartIntervalPoint_spec V bank a i (bvals i) t_val hbank ha0 ha1
        (hbvals i) ht0 ht1
      have hbind := hcut.bind (t₂ := fun x => liftToChart bank bvals (k x))
        fun x ⟨hax, hx1, hval⟩ => ih x hax hx1 hval
      exact hbind.mono_budget (by omega)

/-! ### Restricting `[0, 1]` Subcharts and Step Functions onto `bank : Chart` -/

lemma restrict_precedes_of_precedes (bank : Chart) {s₁ s₂ : ChartSeg}
    (hp : ChartSeg.Precedes s₁ s₂) :
    ∀ u₁ ∈ (bank.restrict s₁).segs, ∀ u₂ ∈ (bank.restrict s₂).segs,
      ChartSeg.Precedes u₁ u₂ := by
  intro u₁ hu₁ u₂ hu₂
  rcases List.mem_filterMap.mp hu₁ with ⟨b₁, _, hopt₁⟩
  rcases List.mem_filterMap.mp hu₂ with ⟨b₂, _, hopt₂⟩
  rcases ChartSeg.interOpt_some_iff.mp hopt₁ with ⟨_, rfl⟩
  rcases ChartSeg.interOpt_some_iff.mp hopt₂ with ⟨_, rfl⟩
  have h1 : min b₁.b s₁.b ≤ s₁.b := min_le_right _ _
  have h2 : s₂.a ≤ max b₂.a s₂.a := le_max_right _ _
  rcases hp with hlt | ⟨heq, hrc1⟩
  · exact Or.inl (lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2))
  · rcases eq_or_lt_of_le (h1.trans (heq.le.trans h2)) with heq_u | hlt_u
    · refine Or.inr ⟨heq_u, ?_⟩
      have hmin_eq : min b₁.b s₁.b = s₁.b := le_antisymm h1 (by linarith)
      unfold ChartSeg.interRC
      rw [hmin_eq]
      simp [hrc1]
    · exact Or.inl hlt_u

private lemma pairwise_flatMap {α β : Type} {R : β → β → Prop} {f : α → List β} :
    ∀ {xs : List α},
      (∀ x ∈ xs, (f x).Pairwise R) →
      xs.Pairwise (fun x₁ x₂ => ∀ y₁ ∈ f x₁, ∀ y₂ ∈ f x₂, R y₁ y₂) →
      (xs.flatMap f).Pairwise R
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hEach, hCross => by
      simp only [List.flatMap_cons]
      obtain ⟨hx_cross, hxs_pw⟩ := List.pairwise_cons.mp hCross
      refine List.pairwise_append.mpr ⟨hEach x List.mem_cons_self,
        pairwise_flatMap (fun x' hx' => hEach x' (List.mem_cons_of_mem x hx')) hxs_pw, ?_⟩
      intro y₁ hy₁ y₂ hy₂
      rcases List.mem_flatMap.mp hy₂ with ⟨x₂, hx₂, hy₂'⟩
      exact hx_cross x₂ hx₂ y₁ hy₁ y₂ hy₂'

/-- Intersect a multi-segment `bank : Chart` with a multi-segment `[0, 1]` chart `C : Chart`. -/
noncomputable def restrictChart (bank C : Chart) : Chart :=
  ⟨C.segs.flatMap fun s => (bank.restrict s).segs⟩

lemma restrictChart_valid {bank C : Chart} (hbank : bank.Valid) (hC : C.Valid) :
    (restrictChart bank C).Valid := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases List.mem_flatMap.mp hu with ⟨s, _, hu'⟩
    exact (bank.restrict_valid hbank s).1 u hu'
  · refine pairwise_flatMap
      (fun s _ => (bank.restrict_valid hbank s).2)
      (hC.2.imp fun hp => restrict_precedes_of_precedes bank hp)

lemma restrictChart_toSet (bank C : Chart) :
    (restrictChart bank C).toSet = bank.toSet ∩ C.toSet := by
  rcases C with ⟨segs⟩
  induction segs with
  | nil => simp [restrictChart]
  | cons s ss ih =>
      have hcons : restrictChart bank ⟨s :: ss⟩ =
          ⟨(bank.restrict s).segs ++ (restrictChart bank ⟨ss⟩).segs⟩ := by
        simp [restrictChart]
      have happ : ∀ xs ys : List ChartSeg,
          (⟨xs ++ ys⟩ : Chart).toSet = (⟨xs⟩ : Chart).toSet ∪ (⟨ys⟩ : Chart).toSet := by
        intro xs ys
        ext y
        simp only [Chart.toSet, List.mem_append, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨u, (h1 | h2), hy⟩
          · exact Or.inl ⟨u, h1, hy⟩
          · exact Or.inr ⟨u, h2, hy⟩
        · rintro (⟨u, h1, hy⟩ | ⟨u, h2, hy⟩)
          · exact ⟨u, Or.inl h1, hy⟩
          · exact ⟨u, Or.inr h2, hy⟩
      rw [hcons, happ, Chart.toSet_cons, Set.inter_union_distrib_left,
        ← bank.restrict_toSet s, ← ih]

lemma restrictChart_val (v : CakeValuation) (bank C : Chart) :
    v.val (restrictChart bank C).toSet = (restrictValuation v bank).val C.toSet := by
  rw [restrictChart_toSet, ← restrictValuation_val v bank (Chart.measurableSet_toSet C)]

/-- Lift a step function `f : StepFn C` (`Fin C.segs.length → ℝ`) onto `restrictChart bank C`
by repeating weight `f r` across all subsegments of `bank.restrict (C.segs.get r)`. -/
noncomputable def liftStepWeights (bank : Chart) :
    (segs : List ChartSeg) → (Fin segs.length → ℝ) → List ℝ
  | [], _ => []
  | s :: ss, f =>
      List.replicate (bank.restrict s).segs.length (f ⟨0, Nat.zero_lt_succ _⟩) ++
        liftStepWeights bank ss (fun r => f r.succ)

lemma liftStepWeights_length (bank : Chart) :
    ∀ (segs : List ChartSeg) (f : Fin segs.length → ℝ),
      (liftStepWeights bank segs f).length =
        (segs.flatMap fun s => (bank.restrict s).segs).length
  | [], _ => rfl
  | s :: ss, f => by
      simp [liftStepWeights, liftStepWeights_length bank ss]

lemma liftStepWeights_mem_iff (bank : Chart) :
    ∀ {segs : List ChartSeg} {f : Fin segs.length → ℝ} {w : ℝ},
      w ∈ liftStepWeights bank segs f → ∃ r : Fin segs.length, w = f r
  | [], _, _, h => nomatch h
  | s :: ss, f, w, h => by
      simp only [liftStepWeights, List.mem_append] at h
      rcases h with h1 | h2
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, List.eq_of_mem_replicate h1⟩
      · obtain ⟨r, hr⟩ := liftStepWeights_mem_iff bank h2
        exact ⟨r.succ, hr⟩

/-- Lift `f : StepFn C` to `StepFn (restrictChart bank C)`. -/
noncomputable def liftStepFn (bank C : Chart) (f : StepFn C) : StepFn (restrictChart bank C) :=
  fun idx =>
    (liftStepWeights bank C.segs f).get
      (idx.cast (liftStepWeights_length bank C.segs f).symm)

lemma liftStepFn_eq_some_idx (bank C : Chart) (f : StepFn C)
    (idx : Fin (restrictChart bank C).segs.length) :
    ∃ r : Fin C.segs.length, liftStepFn bank C f idx = f r :=
  liftStepWeights_mem_iff bank (List.get_mem _ _)

lemma liftStepFn_zero (bank C : Chart) (idx : Fin (restrictChart bank C).segs.length) :
    liftStepFn bank C (fun _ => 0) idx = 0 := by
  by_cases hne : 0 < C.segs.length
  · obtain ⟨r, hr⟩ := liftStepFn_eq_some_idx bank C (fun _ => 0) idx
    exact hr
  · have hnil : C.segs = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    have h0 := idx.2
    simp [restrictChart, hnil] at h0

lemma liftStepFn_add (bank C : Chart) (f₁ f₂ : StepFn C)
    (idx : Fin (restrictChart bank C).segs.length) :
    liftStepFn bank C (fun r => f₁ r + f₂ r) idx =
      liftStepFn bank C f₁ idx + liftStepFn bank C f₂ idx := by
  unfold liftStepFn
  rcases C with ⟨segs⟩
  suffices h : ∀ (ss : List ChartSeg) (g₁ g₂ : Fin ss.length → ℝ) (k : ℕ)
      (hk1 : k < (liftStepWeights bank ss (fun r => g₁ r + g₂ r)).length)
      (hk2 : k < (liftStepWeights bank ss g₁).length)
      (hk3 : k < (liftStepWeights bank ss g₂).length),
      (liftStepWeights bank ss (fun r => g₁ r + g₂ r))[k]'hk1 =
        (liftStepWeights bank ss g₁)[k]'hk2 + (liftStepWeights bank ss g₂)[k]'hk3 by
    exact h segs f₁ f₂ idx.1 _ _ _
  intro ss
  induction ss with
  | nil => intro _ _ _ hk; simp [liftStepWeights] at hk
  | cons s rest ih =>
      intro g₁ g₂ k hk1 hk2 hk3
      dsimp only [liftStepWeights] at hk1 hk2 hk3 ⊢
      set m := (bank.restrict s).segs.length
      by_cases hlt : k < m
      · rw [List.getElem_append_left (by simpa [m] using hlt),
            List.getElem_append_left (by simpa [m] using hlt),
            List.getElem_append_left (by simpa [m] using hlt)]
        simp
      · have hge : m ≤ k := le_of_not_gt hlt
        rw [List.getElem_append_right (by simpa [m] using hge),
            List.getElem_append_right (by simpa [m] using hge),
            List.getElem_append_right (by simpa [m] using hge)]
        simp only [List.length_replicate]
        exact ih _ _ (k - m) _ _ _

lemma liftStepFn_finset_sum {ι : Type*} (S : Finset ι) (bank C : Chart)
    (g : ι → StepFn C) (idx : Fin (restrictChart bank C).segs.length) :
    liftStepFn bank C (fun r => ∑ l ∈ S, g l r) idx =
      ∑ l ∈ S, liftStepFn bank C (g l) idx := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using liftStepFn_zero bank C idx
  | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [liftStepFn_add, ih]

lemma stepIntegral_liftStepFn (v : CakeValuation) {bank C : Chart}
    (hbank : bank.Valid) (hC : C.Valid) (f : StepFn C) :
    stepIntegral (restrictChart bank C) (liftStepFn bank C f) v =
      stepIntegral C f (restrictValuation v bank) := by
  have hlen_rc : (liftStepWeights bank C.segs f).length = (restrictChart bank C).segs.length :=
    liftStepWeights_length bank C.segs f
  have hfn_eq : liftStepFn bank C f = fun r : Fin (restrictChart bank C).segs.length =>
      (liftStepWeights bank C.segs f).get (r.cast hlen_rc.symm) := rfl
  have hf_eq : f = fun r : Fin C.segs.length =>
      (List.ofFn f).get (r.cast List.length_ofFn.symm) := by
    funext r; simp
  rw [hfn_eq]
  conv_rhs => rw [hf_eq]
  rw [← zipWith_mul_eq_stepIntegral (restrictChart bank C) (liftStepWeights bank C.segs f)
        hlen_rc v,
      ← zipWith_mul_eq_stepIntegral C (List.ofFn f) List.length_ofFn (restrictValuation v bank)]
  clear hfn_eq hf_eq hlen_rc
  unfold restrictChart
  rcases C with ⟨segs⟩
  induction segs with
  | nil => simp [liftStepWeights]
  | cons s ss ih =>
      have hss_val : (⟨ss⟩ : Chart).Valid := hC.tail
      dsimp only [liftStepWeights]
      rw [List.flatMap_cons, List.map_append]
      have hlen_rep : (List.replicate (bank.restrict s).segs.length
          (f ⟨0, Nat.zero_lt_succ _⟩)).length =
          ((bank.restrict s).segs.map (fun u => v.val u.toSet)).length := by
        simp
      rw [List.zipWith_append hlen_rep, List.sum_append,
          List.ofFn_succ, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      congr 1
      · have hrep_mul : ∀ (c : ℝ) (xs : List ℝ),
            (List.zipWith (· * ·) (List.replicate xs.length c) xs).sum = c * xs.sum := by
          intro c xs
          induction xs with
          | nil => simp
          | cons x rest ihx =>
              simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
                List.sum_cons, ihx]
              ring
        have hrw := hrep_mul (f ⟨0, Nat.zero_lt_succ _⟩)
          ((bank.restrict s).segs.map (fun u => v.val u.toSet))
        rw [List.length_map] at hrw
        rw [hrw, ← (bank.restrict_valid hbank s).val_toSet v,
            restrictValuation_val_seg v bank s]
        rfl
      · exact ih hss_val (fun r => f r.succ)

/-! ## Part 4: `CakeSlot` `(a, b]` to Half-Open `Chart` `[a, b)` + `{1}` Bridge -/

/-- Convert a `CakeSlot` `(a, b] ⊆ [0, 1]` to its half-open valid `Chart` `[a, b) ⊆ [0, 1)`
(`Chart.empty` if `a = b`). -/
noncomputable def slotToChart (S : CakeSlot) : Chart :=
  if S.leftEnd < S.rightEnd then ⟨[⟨S.leftEnd, S.rightEnd, false⟩]⟩ else Chart.empty

lemma slotToChart_valid (S : CakeSlot) : (slotToChart S).Valid := by
  unfold slotToChart
  split_ifs with hlt
  · exact ⟨fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      exact ⟨S.hLeft, S.hLe, S.hRight⟩, List.pairwise_singleton _ _⟩
  · exact Chart.empty_valid

lemma slotToChart_toSet (S : CakeSlot) :
    (slotToChart S).toSet = Set.Ico S.leftEnd S.rightEnd := by
  unfold slotToChart
  split_ifs with hlt
  · simp [Chart.toSet, ChartSeg.toSet]
  · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
    simp [Chart.empty, Chart.toSet, heq]

lemma slotToChart_subset_Ico (S : CakeSlot) :
    (slotToChart S).toSet ⊆ Set.Ico 0 1 := by
  rw [slotToChart_toSet]
  intro x hx
  exact ⟨S.hLeft.trans hx.1, hx.2.trans_le S.hRight⟩

lemma slotToChart_val (v : CakeValuation) (S : CakeSlot) :
    v.val (slotToChart S).toSet = v.val S.toSet := by
  rw [slotToChart_toSet, CakeSlot.toSet, val_Ioc_eq_val_Icc v S.hLe]
  exact (⟨S.leftEnd, S.rightEnd, false⟩ : ChartSeg).val_toSet v S.hLe

lemma slotToChart_disjoint {S T : CakeSlot} (hd : Disjoint S.toSet T.toSet) :
    Disjoint (slotToChart S).toSet (slotToChart T).toSet := by
  rw [slotToChart_toSet, slotToChart_toSet]
  by_cases hS : S.leftEnd < S.rightEnd
  · by_cases hT : T.leftEnd < T.rightEnd
    · have hsep : S.rightEnd ≤ T.leftEnd ∨ T.rightEnd ≤ S.leftEnd := by
        by_contra hnot
        push Not at hnot
        let m := min S.rightEnd T.rightEnd
        have hmS : m ∈ S.toSet := ⟨lt_min hS hnot.2, min_le_left _ _⟩
        have hmT : m ∈ T.toSet := ⟨lt_min hnot.1 hT, min_le_right _ _⟩
        exact Set.disjoint_left.mp hd hmS hmT
      rw [Set.disjoint_left]
      intro x hxS hxT
      rcases hsep with h1 | h2 <;> linarith [hxS.1, hxS.2, hxT.1, hxT.2]
    · have heq : T.leftEnd = T.rightEnd := le_antisymm T.hLe (le_of_not_gt hT)
      simp [heq]
  · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hS)
    simp [heq]

/-- Append the zero-measure right endpoint `{1} = [1, 1]` to any valid chart inside `[0, 1)`,
completing a `[0, 1)` partition into an exact `Cake = [0, 1]` partition! -/
def appendPointOne (C : Chart) : Chart :=
  ⟨C.segs ++ [⟨1, 1, true⟩]⟩

lemma appendPointOne_valid {C : Chart} (hC : C.Valid) (hsub : C.toSet ⊆ Set.Ico 0 1) :
    (appendPointOne C).Valid := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hsC | hs1
    · exact hC.1 s hsC
    · simp only [List.mem_singleton] at hs1; subst hs1
      exact ⟨zero_le_one, le_rfl, le_rfl⟩
  · refine List.pairwise_append.mpr ⟨hC.2, List.pairwise_singleton _ _, ?_⟩
    intro s hs u hu
    simp only [List.mem_singleton] at hu; subst hu
    have hsv := hC.1 s hs
    rcases lt_or_eq_of_le hsv.2.2 with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      cases hrc : s.rc
      · rfl
      · exfalso
        have h1_in : (1 : ℝ) ∈ s.toSet := by
          simp [ChartSeg.toSet, hrc, heq, hsv.2.1.trans_eq heq]
        have h1_C : (1 : ℝ) ∈ C.toSet := by
          simp only [Chart.toSet, Set.mem_iUnion]
          exact ⟨s, hs, h1_in⟩
        have h1_ico : (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := hsub h1_C
        exact lt_irrefl 1 h1_ico.2

lemma appendPointOne_toSet (C : Chart) :
    (appendPointOne C).toSet = C.toSet ∪ {1} := by
  ext x
  simp [appendPointOne, Chart.toSet, ChartSeg.toSet, or_comm]

lemma appendPointOne_val (v : CakeValuation) {C : Chart}
    (hsub : C.toSet ⊆ Set.Ico 0 1) :
    v.val (appendPointOne C).toSet = v.val C.toSet := by
  rw [appendPointOne_toSet]
  have hd : Disjoint C.toSet ({1} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]
    intro h1
    exact lt_irrefl 1 (hsub h1).2
  rw [v.val_union_disjoint hd (measurableSet_singleton 1), v.val_singleton, add_zero]

/-- Any finite family of `CakeSlot`s covering `(0, 1] = Set.Ioc 0 1` automatically covers
`[0, 1) = Set.Ico 0 1` under `slotToChart`! -/
lemma iUnion_slotToChart_eq_Ico_of_iUnion_eq_Ioc {ι : Type*} [Fintype ι]
    (S : ι → CakeSlot) (hcov : (⋃ i : ι, (S i).toSet) = Set.Ioc 0 1) :
    (⋃ i : ι, (slotToChart (S i)).toSet) = Set.Ico 0 1 := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.iUnion_subset fun i => slotToChart_subset_Ico (S i)
  · intro y ⟨hy0, hy1⟩
    by_contra hnot
    simp only [Set.mem_iUnion, slotToChart_toSet, Set.mem_Ico, not_exists, not_and] at hnot
    let A : Finset ι := Finset.univ.filter fun i => y < (S i).rightEnd
    have hpos : ∀ i ∈ A, y < (S i).leftEnd := by
      intro i hi
      have hyr : y < (S i).rightEnd := (Finset.mem_filter.mp hi).2
      by_contra hle
      exact hnot i (le_of_not_gt hle) hyr
    by_cases hAne : A.Nonempty
    · let m := A.inf' hAne (fun i => (S i).leftEnd)
      have hy_lt_m : y < m := (Finset.lt_inf'_iff hAne).mpr hpos
      let z := min 1 ((y + m) / 2)
      have hy_lt_z : y < z := lt_min hy1 (by linarith)
      have hz_in : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy0.trans_lt hy_lt_z, min_le_left _ _⟩
      rw [← hcov, Set.mem_iUnion] at hz_in
      rcases hz_in with ⟨i, hzi⟩
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy_lt_z.trans_le hzi.2⟩
      have hm_le : m ≤ (S i).leftEnd := Finset.inf'_le _ hiA
      have hz_le : z ≤ (y + m) / 2 := min_le_right _ _
      linarith [hzi.1]
    · have hz_in : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
      rw [← hcov, Set.mem_iUnion] at hz_in
      rcases hz_in with ⟨i, h1i⟩
      exact hAne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy1.trans_le h1i.2⟩⟩

/-! ## Part 5: Certificate Potential Bound `(2 K)^{21 K}` and Monotonicity -/

lemma certPotential_mono_of_subset {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (K : ℕ) {G' G : BipOpenGraph Buyer Title} (hsub : G'.edges ⊆ G.edges) :
    certPotential K G' ≤ certPotential K G := by
  classical
  unfold certPotential
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro I hI
  rw [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
  refine ⟨hI.1.trans hsub, ?_⟩
  exact ⟨hI.1.trans hsub, hI.2.2⟩

/-- Tight certificate potential bound `certPotential K G ≤ (2 K)^{21 K}` matching
`GlobalComplexity.certificate_charge_le` (`C_Φ = C_Phi_trial = 21`). -/
theorem certPotential_le_two_mul_K_rpow {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K) (G : BipOpenGraph Buyer Title)
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K) :
    certPotential K G ≤ (2 * (K : ℝ)) ^ (C_Phi_trial * (K : ℝ)) := by
  classical
  let S := G.edges.powerset.filter G.IsCertIndependent
  have hcard_I : ∀ I ∈ S, I.card ≤ 4 * K := by
    intro I hI
    have hcert : G.IsCertIndependent I := (Finset.mem_filter.mp hI).2
    have h1 := hcert.card_le
    omega
  let enc : { I // I ∈ S } → (Fin (4 * K) → Option (Buyer × Title)) :=
    fun I idx => I.1.toList[idx.1]?
  have henc_inj : Function.Injective enc := by
    intro I₁ I₂ hEq
    apply Subtype.ext
    have hlen1 : I₁.1.toList.length ≤ 4 * K := by
      rw [Finset.length_toList]; exact hcard_I I₁.1 I₁.2
    have hlen2 : I₂.1.toList.length ≤ 4 * K := by
      rw [Finset.length_toList]; exact hcard_I I₂.1 I₂.2
    have hlen_eq : I₁.1.toList.length = I₂.1.toList.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hidx := congrFun hEq ⟨I₁.1.toList.length, lt_of_lt_of_le hlt hlen2⟩
        dsimp [enc] at hidx
        rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem hlt] at hidx
        cases hidx
      · have hidx := congrFun hEq ⟨I₂.1.toList.length, lt_of_lt_of_le hgt hlen1⟩
        dsimp [enc] at hidx
        rw [List.getElem?_eq_getElem hgt, List.getElem?_eq_none le_rfl] at hidx
        cases hidx
    have hlist_eq : I₁.1.toList = I₂.1.toList := by
      refine List.ext_getElem hlen_eq fun idx h1 h2 => ?_
      have hidx := congrFun hEq ⟨idx, lt_of_lt_of_le h1 hlen1⟩
      dsimp [enc] at hidx
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hidx
      exact Option.some.inj hidx
    have hfs := congrArg List.toFinset hlist_eq
    simpa using hfs
  have hS_card : S.card ≤ (2 * K) ^ (8 * K) := by
    have h1 : Fintype.card { I // I ∈ S } ≤
        Fintype.card (Fin (4 * K) → Option (Buyer × Title)) :=
      Fintype.card_le_of_injective enc henc_inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_prod] at h1
    have hopt_le : Fintype.card Buyer * Fintype.card Title + 1 ≤ (2 * K) ^ 2 := by
      have hmul : Fintype.card Buyer * Fintype.card Title ≤ K * K := Nat.mul_le_mul hB hT
      nlinarith
    calc S.card ≤ (Fintype.card Buyer * Fintype.card Title + 1) ^ (4 * K) := h1
      _ ≤ ((2 * K) ^ 2) ^ (4 * K) := Nat.pow_le_pow_left hopt_le (4 * K)
      _ = (2 * K) ^ (8 * K) := by rw [← pow_mul]; ring_nf
  have hbase : (1 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith
  have h2K_cast : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; rfl
  have hterm : ∀ I ∈ S, ((2 * K : ℕ) : ℝ) ^ (3 * I.card) ≤ (2 * (K : ℝ)) ^ (12 * K) := by
    intro I hI
    rw [h2K_cast]
    have hle : 3 * I.card ≤ 12 * K := by have := hcard_I I hI; omega
    exact pow_le_pow_right₀ hbase hle
  have hsum : certPotential K G ≤ (2 * (K : ℝ)) ^ (20 * K) := by
    unfold certPotential
    change (∑ I ∈ S, ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) ≤ _
    calc (∑ I ∈ S, ((2 * K : ℕ) : ℝ) ^ (3 * I.card))
        ≤ ∑ _I ∈ S, (2 * (K : ℝ)) ^ (12 * K) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (2 * (K : ℝ)) ^ (12 * K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (K : ℝ)) ^ (8 * K)) * (2 * (K : ℝ)) ^ (12 * K) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcast : (S.card : ℝ) ≤ (((2 * K) ^ (8 * K) : ℕ) : ℝ) := Nat.cast_le.mpr hS_card
          simpa [Nat.cast_pow, h2K_cast] using hcast
      _ = (2 * (K : ℝ)) ^ (20 * K) := by rw [← pow_add]; ring_nf
  refine le_trans hsum ?_
  rw [← Real.rpow_natCast (2 * (K : ℝ)) (20 * K)]
  refine Real.rpow_le_rpow_of_exponent_le hbase ?_
  unfold C_Phi_trial
  push_cast
  have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  linarith

/-! ## Part 6: Dulmage–Mendelsohn One-Way Cut for Non-Elementary Subgraphs -/

section DulmageMendelsohn

variable {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
  [Fintype Title] [DecidableEq Title]

/-- Whenever `G'` has a perfect matching `M'` on `k ≥ 2` buyers and `¬ G'.IsElementary`,
there exists a subset `T₁ : Finset Title` such that `B₁ = { i | M' i ∈ T₁ }` and `B₀ = B₁ᶜ`
are both nonempty and **no `G'`-edge goes from `B₁` to `T₁ᶜ`**. -/
theorem exists_one_way_cut_of_not_isElementary
    {G' : BipOpenGraph Buyer Title} {M' : Buyer ≃ Title}
    (hM' : G'.IsPerfectMatching M')
    (hk : 2 ≤ Fintype.card Buyer)
    (hnot : ¬ G'.IsElementary) :
    ∃ T₁ : Finset Title,
      (Finset.univ.filter fun i : Buyer => M' i ∈ T₁).Nonempty ∧
      (Finset.univ.filter fun i : Buyer => M' i ∉ T₁).Nonempty ∧
      ∀ i : Buyer, M' i ∈ T₁ → ∀ l : Title, l ∉ T₁ → (i, l) ∉ G'.edges := by
  classical
  by_cases hconn : G'.toSimpleGraph.Connected
  · -- G' is connected, so some open edge e = (i₀, l₀) ∈ G'.edges lies in NO perfect matching!
    have hex_forb : ∃ e ∈ G'.edges, ∀ M ∈ G'.perfectMatchings, M e.1 ≠ e.2 := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hconn, hall⟩
    rcases hex_forb with ⟨⟨i₀, l₀⟩, he₀, hforb⟩
    let DirWalk : Title → Prop := fun l =>
      ∃ (m : ℕ) (f : ℕ → Title), f 0 = l₀ ∧ f m = l ∧
        ∀ r < m, (M'.symm (f r), f (r + 1)) ∈ G'.edges
    let T₁ : Finset Title := Finset.univ.filter DirWalk
    refine ⟨T₁, ?_, ?_, ?_⟩
    · refine ⟨M'.symm l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [Equiv.apply_symm_apply]
      dsimp only [T₁]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, fun _ => l₀, rfl, rfl,
        fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hmem_T1
      dsimp only [T₁] at hmem_T1
      have hwalk : ∃ m : ℕ, ∃ f : ℕ → Title, f 0 = l₀ ∧ f m = M' i₀ ∧
          ∀ r < m, (M'.symm (f r), f (r + 1)) ∈ G'.edges :=
        (Finset.mem_filter.mp hmem_T1).2
      let m₀ := Nat.find hwalk
      obtain ⟨f, hf0, hfm, hfarcs⟩ := Nat.find_spec hwalk
      change f m₀ = M' i₀ at hfm
      change ∀ r < m₀, (M'.symm (f r), f (r + 1)) ∈ G'.edges at hfarcs
      have hsimple : ∀ a b, a < b → b ≤ m₀ → f a ≠ f b := by
        intro a b hab hbm hEq
        let d := b - a
        have hm_lt : m₀ - d < m₀ := by omega
        let g : ℕ → Title := fun r => if r ≤ a then f r else f (r + d)
        refine Nat.find_min hwalk hm_lt ⟨g, by simp [g, hf0], ?_, ?_⟩
        · dsimp [g]
          split_ifs with hle
          · have hma : m₀ = b := by omega
            have hmd : m₀ - d = a := by omega
            rw [hmd, hEq, ← hma, hfm]
          · have hmd : m₀ - d + d = m₀ := by omega
            rw [hmd, hfm]
        · intro r hr
          dsimp [g]
          by_cases h1 : r < a
          · rw [ite_eq_left_iff.mpr (fun h => absurd h1.le h),
                ite_eq_left_iff.mpr (fun h => absurd (by omega : r + 1 ≤ a) h)]
            exact hfarcs r (by omega)
          · by_cases h2 : r = a
            · subst h2
              rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h),
                  ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
                  hEq, show r + 1 + d = b + 1 by omega]
              exact hfarcs b (by omega)
            · rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
                  ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
                  show r + 1 + d = (r + d) + 1 by omega]
              exact hfarcs (r + d) (by omega)
      -- Rotate M' along the simple cycle f 0 → f 1 → ... → f m₀ → f 0
      have : NeZero (m₀ + 1) := ⟨Nat.succ_ne_zero m₀⟩
      let cyc : Fin (m₀ + 1) → Title := fun s => f s.1
      have hcyc_inj : Function.Injective cyc := by
        intro s₁ s₂ hs
        by_contra hne
        rcases lt_trichotomy s₁.1 s₂.1 with hlt | heq | hgt
        · exact hsimple s₁.1 s₂.1 hlt (Nat.le_of_lt_succ s₂.2) hs
        · exact hne (Fin.ext heq)
        · exact hsimple s₂.1 s₁.1 hgt (Nat.le_of_lt_succ s₁.2) hs.symm
      let shift : Fin (m₀ + 1) ≃ Fin (m₀ + 1) :=
        { toFun := fun s => s + 1
          invFun := fun s => s - 1
          left_inv := fun s => add_sub_cancel_right s 1
          right_inv := fun s => sub_add_cancel s 1 }
      let π_fun : Title → Title := fun l =>
        if h : ∃ s : Fin (m₀ + 1), cyc s = l then cyc (shift (Classical.choose h)) else l
      let π_inv : Title → Title := fun l =>
        if h : ∃ s : Fin (m₀ + 1), cyc s = l then cyc (shift.symm (Classical.choose h)) else l
      have hπ_cyc : ∀ s : Fin (m₀ + 1), π_fun (cyc s) = cyc (s + 1) := by
        intro s
        have hex : ∃ s', cyc s' = cyc s := ⟨s, rfl⟩
        have hch : Classical.choose hex = s := hcyc_inj (Classical.choose_spec hex)
        simp [π_fun, hex, hch, shift]
      have hπ_inv_cyc : ∀ s : Fin (m₀ + 1), π_inv (cyc s) = cyc (s - 1) := by
        intro s
        have hex : ∃ s', cyc s' = cyc s := ⟨s, rfl⟩
        have hch : Classical.choose hex = s := hcyc_inj (Classical.choose_spec hex)
        simp [π_inv, hex, hch, shift]
      let π : Title ≃ Title :=
        { toFun := π_fun
          invFun := π_inv
          left_inv := fun l => by
            by_cases hex : ∃ s, cyc s = l
            · rcases hex with ⟨s, rfl⟩
              rw [hπ_cyc, hπ_inv_cyc, add_sub_cancel_right]
            · have h1 : π_fun l = l := by simp [π_fun, hex]
              rw [h1]; simp [π_inv, hex]
          right_inv := fun l => by
            by_cases hex : ∃ s, cyc s = l
            · rcases hex with ⟨s, rfl⟩
              rw [hπ_inv_cyc, hπ_cyc, sub_add_cancel]
            · have h1 : π_inv l = l := by simp [π_inv, hex]
              rw [h1]; simp [π_fun, hex] }
      let M'' : Buyer ≃ Title := M'.trans π
      have hM''_pm : G'.IsPerfectMatching M'' := by
        intro i
        change (i, π_fun (M' i)) ∈ G'.edges
        by_cases hex : ∃ s : Fin (m₀ + 1), cyc s = M' i
        · rcases hex with ⟨s, hs⟩
          rw [← hs, hπ_cyc s]
          have hi_eq : i = M'.symm (f s.1) := by
            have : f s.1 = M' i := hs
            rw [this, Equiv.symm_apply_apply]
          by_cases hlast : s.1 < m₀
          · have hsucc : (s + 1).1 = s.1 + 1 := by
              have hd1 : 1 < m₀ + 1 := by omega
              change (s.1 + 1 % (m₀ + 1)) % (m₀ + 1) = s.1 + 1
              rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlast)]
            dsimp [cyc]
            rw [hsucc, hi_eq]
            exact hfarcs s.1 hlast
          · have hs_eq : s.1 = m₀ := by omega
            have hzero : (s + 1).1 = 0 := by
              rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
              · obtain ⟨kv, hkeq, hklt⟩ : ∃ kv, (s + 1).1 = kv ∧ kv < m₀ + 1 :=
                  ⟨(s + 1).1, rfl, (s + 1).2⟩
                omega
              · have hd1 : 1 < m₀ + 1 := by omega
                change (s.1 + 1 % (m₀ + 1)) % (m₀ + 1) = 0
                rw [Nat.mod_eq_of_lt hd1, hs_eq, Nat.mod_self]
            dsimp [cyc]
            rw [hzero, hf0, hi_eq, hs_eq, hfm, Equiv.symm_apply_apply]
            exact he₀
        · have h1 : π_fun (M' i) = M' i := by simp [π_fun, hex]
          rw [h1]
          exact hM' i
      have hM''_i0 : M'' i₀ = l₀ := by
        change π_fun (M' i₀) = l₀
        let slast : Fin (m₀ + 1) := ⟨m₀, Nat.lt_succ_self m₀⟩
        have hsl : cyc slast = M' i₀ := hfm
        rw [← hsl, hπ_cyc slast]
        have hzero : (slast + 1).1 = 0 := by
          rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
          · obtain ⟨kv, hkeq, hklt⟩ : ∃ kv, (slast + 1).1 = kv ∧ kv < m₀ + 1 :=
              ⟨(slast + 1).1, rfl, (slast + 1).2⟩
            omega
          · have hd1 : 1 < m₀ + 1 := by omega
            change (m₀ + 1 % (m₀ + 1)) % (m₀ + 1) = 0
            rw [Nat.mod_eq_of_lt hd1, Nat.mod_self]
        dsimp [cyc]
        rw [hzero, hf0]
      exact hforb M'' (G'.mem_perfectMatchings.mpr hM''_pm) hM''_i0
    · intro i hiT1 l hlT1 hedge
      dsimp only [T₁] at hiT1 hlT1
      obtain ⟨m, f, hf0, hfm, hfarcs⟩ := (Finset.mem_filter.mp hiT1).2
      apply hlT1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, m + 1,
        fun r => if r ≤ m then f r else l, by simp [hf0], by simp, ?_⟩
      intro r hr
      dsimp only
      by_cases hlt : r < m
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt.le h),
            ite_eq_left_iff.mpr (fun h => absurd (by omega : r + 1 ≤ m) h)]
        exact hfarcs r hlt
      · have hrm : r = m := by omega
        subst hrm
        rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h),
            ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
            hfm, Equiv.symm_apply_apply]
        exact hedge
  · -- G' is not connected!
    obtain ⟨i₁⟩ : Nonempty Buyer := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty (Buyer ⊕ Title) := ⟨Sum.inl i₁⟩
    let T₁ : Finset Title :=
      Finset.univ.filter fun l => G'.toSimpleGraph.Reachable (Sum.inl i₁) (Sum.inr l)
    refine ⟨T₁, ?_, ?_, ?_⟩
    · refine ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, ?_⟩⟩
      dsimp only [T₁]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Adj.reachable (hM' i₁)⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall_B1 : ∀ i : Buyer, G'.toSimpleGraph.Reachable (Sum.inl i₁) (Sum.inr (M' i)) := by
        intro i
        have hnot_out : i ∉ Finset.univ.filter (fun i' : Buyer => M' i' ∉ T₁) := by
          rw [hemp]; exact Finset.notMem_empty i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot_out
        dsimp only [T₁] at hnot_out
        exact (Finset.mem_filter.mp hnot_out).2
      have hall_v : ∀ v : Buyer ⊕ Title, G'.toSimpleGraph.Reachable (Sum.inl i₁) v := by
        rintro (i | l)
        · exact (hall_B1 i).trans (SimpleGraph.Adj.reachable (hM' i))
        · have := hall_B1 (M'.symm l)
          rwa [Equiv.apply_symm_apply] at this
      exact hconn ⟨fun u v => (hall_v u).symm.trans (hall_v v)⟩
    · intro i hiT1 l hlT1 hedge
      dsimp only [T₁] at hiT1 hlT1
      have hreach_Mi : G'.toSimpleGraph.Reachable (Sum.inl i₁) (Sum.inr (M' i)) :=
        (Finset.mem_filter.mp hiT1).2
      have hreach_i : G'.toSimpleGraph.Reachable (Sum.inl i₁) (Sum.inl i) :=
        hreach_Mi.trans (SimpleGraph.Adj.reachable (hM' i))
      have hreach_l : G'.toSimpleGraph.Reachable (Sum.inl i₁) (Sum.inr l) :=
        hreach_i.trans (SimpleGraph.Adj.reachable hedge)
      exact hlT1 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hreach_l⟩)

end DulmageMendelsohn

end TK

/-! ## Part 7: Exported Genuine Trial Input, Verified Return Outcomes, and Fractional Division Bridge -/

/-- Complete input state for a genuine trial invocation on `k = Fintype.card Buyer = Fintype.card Title`
participating buyers and titles inside an `n`-buyer ambient Robertson–Webb profile `V`. -/
structure GenuineTrialInput (n : ℕ) (Buyer Title : Type) where
  /-- Elementary bipartite open comparison graph. -/
  G : BipOpenGraph Buyer Title
  /-- Ambient buyer index `reader i : Fin n` for each participating buyer `i`. -/
  reader : Buyer → Fin n
  /-- Recorded multi-segment entrance bank chart. -/
  bank : Chart
  /-- Fixed physical holdings already assigned to each title. -/
  holdings : Title → Chart
  /-- Recorded segment values `bank.segs.map (fun s => (V idx).val [s.a, s.b])` per ambient buyer. -/
  bankSegVals : Fin n → List ℝ
  /-- Recorded fixed holding values `holdingVals i l = (V (reader i)).val (holdings l).toSet`. -/
  holdingVals : Buyer → Title → ℝ
  /-- Entrance perfect matching `M₀ ∈ G.perfectMatchings`. -/
  M₀ : Buyer ≃ Title

/-- Validity precondition for `GenuineTrialInput` (Proposition 3.2.1):
elementary `G` on `k ≥ 2` buyers and `k` titles, valid disjoint `bank` and `holdings`,
positive bank values in all `k` rows, recorded segment/holding values, and entrance matching `M₀`
at shortfall `≤ τ_0(k) * v_i(bank)`. -/
structure GenuineTrialInput.Valid {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title) : Prop where
  card_ge_two : 2 ≤ Fintype.card Buyer
  elementary : inp.G.IsElementary
  bank_valid : inp.bank.Valid
  bank_pos : ∀ i : Buyer, 0 < (V (inp.reader i)).val inp.bank.toSet
  holdings_valid : ∀ l : Title, (inp.holdings l).Valid
  holdings_disjoint : Pairwise fun l₁ l₂ : Title =>
    Disjoint (inp.holdings l₁).toSet (inp.holdings l₂).toSet
  holdings_bank_disjoint : ∀ l : Title, Disjoint (inp.holdings l).toSet inp.bank.toSet
  bankSegVals_eq : ∀ idx : Fin n,
    inp.bankSegVals idx = inp.bank.segs.map (fun s => (V idx).val (Set.Icc s.a s.b))
  holdingVals_eq : ∀ (i : Buyer) (l : Title),
    inp.holdingVals i l = (V (inp.reader i)).val (inp.holdings l).toSet
  M₀_matching : inp.G.IsPerfectMatching inp.M₀
  entrance_shortfall : ∀ i : Buyer,
    inp.G.rowShortfall inp.holdingVals inp.M₀ i ≤
      tau_0_tol TK.T_trial (Fintype.card Buyer) *
        (V (inp.reader i)).val inp.bank.toSet

/-- The three verified division kinds of Proposition 3.2.1(3). -/
inductive GenuineDivisionKind
  | graph
  | null
  | measured
  deriving DecidableEq

/-- Unspent account and witness data returned by a fractional division outcome of `runGenuineTrial`. -/
structure GenuineDivisionOutcome (Buyer Title : Type) where
  /-- Graph, null, or measured division kind. -/
  kind : GenuineDivisionKind
  /-- Pairwise-disjoint provisional title additions inside `bank`. -/
  add : Title → Chart
  /-- Remaining unspent chart inside `bank`. -/
  E : Chart
  /-- Step refund rates `g_l` promised on `E`. -/
  refund : Title → StepFn E
  /-- Matching `M' ∈ G.perfectMatchings`. -/
  M' : Buyer ≃ Title
  /-- Pruned non-elementary subgraph `G' ⊆ G` (used when `kind = .graph`). -/
  G' : BipOpenGraph Buyer Title
  /-- Recorded step statistic `Q : E → [0, 1]` (used when `kind = .measured`). -/
  Q : StepFn E
  /-- First witness buyer (`U_{i₁} = 0` for `.null`, or positive separated buyer for `.measured`). -/
  i₁ : Buyer
  /-- Second witness buyer (`0 < U_{i₂}` for `.null`, or positive separated buyer for `.measured`). -/
  i₂ : Buyer

/-- Complete return type of `runGenuineTrial` (Proposition 3.2.1):
completion, edge-deleting continuation, or fractional division. -/
inductive GenuineTrialOutcome (Buyer Title : Type)
  | completion (add : Title → Chart) (M : Buyer ≃ Title)
  | continuation (add : Title → Chart) (tail : Chart)
      (G' : BipOpenGraph Buyer Title) (M' : Buyer ≃ Title) (dels : List (Buyer × Title))
  | division (D : GenuineDivisionOutcome Buyer Title)

/-- Total score `v_i(holdings l) + v_i(add l)` after adding physical chart `add l` to title `l`. -/
noncomputable def GenuineTrialInput.totalFixedScore {n : ℕ} {Buyer Title : Type}
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title)
    (add : Title → Chart) (i : Buyer) (l : Title) : ℝ :=
  inp.holdingVals i l + (V (inp.reader i)).val (add l).toSet

/-- Residual unrefunded step density `r = 1 - ∑_l g_l` on `D.E`. -/
noncomputable def GenuineDivisionOutcome.residualFn {Buyer Title : Type} [Fintype Title]
    (D : GenuineDivisionOutcome Buyer Title) : StepFn D.E :=
  fun r => 1 - ∑ l : Title, D.refund l r

/-- Effective bank value `U_i = ∫_{D.E} r dv_i` in buyer `i`'s measure. -/
noncomputable def GenuineDivisionOutcome.effBankVal {n : ℕ} {Buyer Title : Type} [Fintype Title]
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title)
    (D : GenuineDivisionOutcome Buyer Title) (i : Buyer) : ℝ :=
  stepIntegral D.E D.residualFn (V (inp.reader i))

/-- Effective score `v_i(holdings l) + v_i(add l) + ∫_{D.E} g_l dv_i` of title `l` in row `i`. -/
noncomputable def GenuineDivisionOutcome.effScore {n : ℕ} {Buyer Title : Type} [Fintype Title]
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title)
    (D : GenuineDivisionOutcome Buyer Title) (i : Buyer) (l : Title) : ℝ :=
  inp.totalFixedScore V D.add i l + stepIntegral D.E (D.refund l) (V (inp.reader i))

/-- **Verified Completion Outcome (Proposition 3.2.1(1))**:
partitions `inp.bank.toSet` into pairwise-disjoint valid `Chart` (`IsCakeBundle`) title additions
and returns `M ∈ inp.G.perfectMatchings` that is an exact open favorite in every row. -/
structure GenuineCompletionOK {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title)
    (add : Title → Chart) (M : Buyer ≃ Title) : Prop where
  add_valid : ∀ l : Title, (add l).Valid
  add_bundle : ∀ l : Title, IsCakeBundle (add l).toSet
  add_disjoint : Pairwise fun l₁ l₂ : Title => Disjoint (add l₁).toSet (add l₂).toSet
  partition_bank : (⋃ l : Title, (add l).toSet) = inp.bank.toSet
  is_matching : inp.G.IsPerfectMatching M
  open_favorite : ∀ (i : Buyer) (l : Title), (i, l) ∈ inp.G.edges →
    inp.totalFixedScore V add i l ≤ inp.totalFixedScore V add i (M i)

/-- **Verified Continuation Outcome (Proposition 3.2.1(2))**:
partitions `inp.bank.toSet` into pairwise-disjoint valid `Chart` title additions and a positive
valid physical `tail`, returns a proper subgraph `G'.edges ⊂ inp.G.edges` (`G'.numEdges < inp.G.numEdges`),
a renewed matching `M' ∈ G'.perfectMatchings` at entrance shortfall `≤ τ_0(k) * v_i(tail)`, and
witness dominance guaranteeing that for every newly deleted `(i, l) ∈ inp.G.edges \ G'.edges`,
`M' i` is open in `G'` and leads `l` by strictly more than `12 * v_i(tail)` (`> v_i(tail)`). -/
structure GenuineContinuationOK {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title)
    (add : Title → Chart) (tail : Chart)
    (G' : BipOpenGraph Buyer Title) (M' : Buyer ≃ Title)
    (dels : List (Buyer × Title)) : Prop where
  add_valid : ∀ l : Title, (add l).Valid
  tail_valid : tail.Valid
  add_disjoint : Pairwise fun l₁ l₂ : Title => Disjoint (add l₁).toSet (add l₂).toSet
  add_tail_disjoint : ∀ l : Title, Disjoint (add l).toSet tail.toSet
  partition_bank : tail.toSet ∪ (⋃ l : Title, (add l).toSet) = inp.bank.toSet
  tail_pos : ∀ i : Buyer, 0 < (V (inp.reader i)).val tail.toSet
  G'_ssubset : G'.edges ⊂ inp.G.edges
  numEdges_lt : G'.numEdges < inp.G.numEdges
  is_matching : G'.IsPerfectMatching M'
  renewed_shortfall : ∀ i : Buyer,
    G'.rowShortfall (inp.totalFixedScore V add) M' i ≤
      tau_0_tol TK.T_trial (Fintype.card Buyer) *
        (V (inp.reader i)).val tail.toSet
  dels_eq : dels.toFinset = inp.G.edges \ G'.edges
  witness_lead_twelve : ∀ (i : Buyer) (l : Title),
    (i, l) ∈ inp.G.edges \ G'.edges →
      (12 : ℝ) * (V (inp.reader i)).val tail.toSet <
        inp.totalFixedScore V add i (M' i) - inp.totalFixedScore V add i l

/-- **Verified Fractional Division Outcome (Proposition 3.2.1(3))**:
partitions `inp.bank.toSet` into pairwise-disjoint provisional valid `Chart` title additions and
a valid unspent chart `D.E` (with at least one positive effective row), step refund rates `D.refund`
supported on `≤ 2 H + C_ref_trial` titles with residual density `≥ (1000 k)^{-c_r_trial}`,
matching `D.M' ∈ inp.G.perfectMatchings` at effective-bank shortfall `≤ (a_1 / k) U_i` (and exact
open favorite in every effective-null row `U_i = 0`), and kind-specific witness data (`.graph`,
`.null`, or `.measured`). -/
structure GenuineDivisionOK {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation) (H : ℕ) (inp : GenuineTrialInput n Buyer Title)
    (D : GenuineDivisionOutcome Buyer Title) : Prop where
  add_valid : ∀ l : Title, (D.add l).Valid
  E_valid : D.E.Valid
  add_disjoint : Pairwise fun l₁ l₂ : Title => Disjoint (D.add l₁).toSet (D.add l₂).toSet
  add_E_disjoint : ∀ l : Title, Disjoint (D.add l).toSet D.E.toSet
  partition_bank : D.E.toSet ∪ (⋃ l : Title, (D.add l).toSet) = inp.bank.toSet
  exists_pos_eff : ∃ i : Buyer, 0 < D.effBankVal V inp i
  refund_nonneg : ∀ (l : Title) (r : Fin D.E.segs.length), 0 ≤ D.refund l r
  residual_ge : ∀ r : Fin D.E.segs.length,
    (N_prec (Fintype.card Buyer))⁻¹ ^ TK.c_r_trial ≤ D.residualFn r
  nonzero_refunds_le :
    (Finset.univ.filter fun l : Title => ∃ r, D.refund l r ≠ 0).card ≤
      2 * H + TK.C_ref_trial
  is_matching : inp.G.IsPerfectMatching D.M'
  eff_shortfall : ∀ i : Buyer,
    inp.G.rowShortfall (D.effScore V inp) D.M' i ≤
      (a_tol TK.A_trial (Fintype.card Buyer) 1 / (Fintype.card Buyer : ℝ)) *
        D.effBankVal V inp i
  null_open_favorite : ∀ (i : Buyer) (l : Title),
    D.effBankVal V inp i = 0 → (i, l) ∈ inp.G.edges →
      D.effScore V inp i l ≤ D.effScore V inp i (D.M' i)
  witness :
    match D.kind with
    | .graph =>
        D.G'.edges ⊆ inp.G.edges ∧
        D.G'.IsPerfectMatching D.M' ∧
        ¬ D.G'.IsElementary ∧
        ∀ (i : Buyer) (l : Title), (i, l) ∈ inp.G.edges \ D.G'.edges →
          (12 : ℝ) * (V (inp.reader i)).val D.E.toSet ≤
            D.effScore V inp i (D.M' i) - D.effScore V inp i l
    | .null =>
        D.effBankVal V inp D.i₁ = 0 ∧ 0 < D.effBankVal V inp D.i₂
    | .measured =>
        (∀ r : Fin D.E.segs.length, 0 ≤ D.Q r ∧ D.Q r ≤ 1) ∧
        0 < D.effBankVal V inp D.i₁ ∧
        0 < D.effBankVal V inp D.i₂ ∧
        (N_prec (Fintype.card Buyer))⁻¹ ^ TK.c_gap_trial ≤
          |stepIntegral D.E (fun r => D.residualFn r * D.Q r) (V (inp.reader D.i₁)) /
              D.effBankVal V inp D.i₁ -
            stepIntegral D.E (fun r => D.residualFn r * D.Q r) (V (inp.reader D.i₂)) /
              D.effBankVal V inp D.i₂|

/-- Master verified-return predicate across all three outcomes of `runGenuineTrial`. -/
def GenuineTrialOutcomeOK {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation) (H : ℕ) (inp : GenuineTrialInput n Buyer Title) :
    GenuineTrialOutcome Buyer Title → Prop
  | .completion add M => GenuineCompletionOK V inp add M
  | .continuation add tail G' M' dels => GenuineContinuationOK V inp add tail G' M' dels
  | .division D => GenuineDivisionOK V H inp D

/-! ### Constructing a Proper `FractionalDivisionPlan` from Every `GenuineDivisionOK` -/

namespace TK

private lemma a_tol_one_div_k_le_null_tol {k : ℕ} (hk : 1 ≤ k) :
    a_tol A_trial k 1 / (k : ℝ) ≤ 1 / (100 * (k : ℝ) ^ (3 : ℕ)) := by
  unfold a_tol A_trial N_prec
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  rw [pow_one, div_le_div_iff₀ hk_pos (by positivity)]
  have h1 : (8 : ℝ)⁻¹ * (1000 * (k : ℝ))⁻¹ ^ 20 * (100 * (k : ℝ) ^ 3) =
      (100 / 8 : ℝ) * ((k : ℝ) ^ 3 * (1000 * (k : ℝ))⁻¹ ^ 20) := by ring
  rw [h1]
  have hpow : 100 * (k : ℝ) ^ 3 ≤ (1000 * (k : ℝ)) ^ 20 := by
    have ha : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hk1 (by norm_num)
    have hb : (100 : ℝ) ≤ (1000 : ℝ) ^ 20 := by norm_num
    calc 100 * (k : ℝ) ^ 3 ≤ (1000 : ℝ) ^ 20 * (k : ℝ) ^ 20 :=
          mul_le_mul hb ha (by positivity) (by positivity)
      _ = (1000 * (k : ℝ)) ^ 20 := (mul_pow _ _ _).symm
  have hle : (k : ℝ) ^ 3 * (1000 * (k : ℝ))⁻¹ ^ 20 ≤ 1 / 100 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnn : 0 ≤ (k : ℝ) ^ 3 * (1000 * (k : ℝ))⁻¹ ^ 20 := by positivity
  linarith [hk1]

private lemma k_mul_a_tol_one_le_quarter {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * a_tol A_trial k 1 ≤ 1 / 4 := by
  have h := a_tol_one_div_k_le_null_tol hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hmul : (k : ℝ) * a_tol A_trial k 1 ≤ (k : ℝ) ^ 2 / (100 * (k : ℝ) ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (k : ℝ))
    have h2 : (k : ℝ) ^ 2 * (a_tol A_trial k 1 / (k : ℝ)) = (k : ℝ) * a_tol A_trial k 1 := by
      field_simp [hk_pos.ne']
    have h3 : (k : ℝ) ^ 2 * (1 / (100 * (k : ℝ) ^ 3)) = (k : ℝ) ^ 2 / (100 * (k : ℝ) ^ 3) := by
      ring
    linarith
  have hfrac : (k : ℝ) ^ 2 / (100 * (k : ℝ) ^ 3) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (k : ℝ)]
  exact hmul.trans hfrac

/-- Build a proper `WeightedDivisionPlan` on `(D.E, D.residualFn)` for the all-positive `.graph`
case of `GenuineDivisionOK`. -/
lemma graph_division_all_pos_plan {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation) (inp : GenuineTrialInput n Buyer Title)
    (D : GenuineDivisionOutcome Buyer Title)
    (hk2 : 2 ≤ Fintype.card Buyer)
    (hE : D.E.Valid)
    (_hw_nn : ∀ r, 0 ≤ D.residualFn r)
    (hw_le1 : ∀ r, D.residualFn r ≤ 1)
    (hU_pos : ∀ i : Buyer, 0 < D.effBankVal V inp i)
    (hshort : ∀ i : Buyer,
      inp.G.rowShortfall (D.effScore V inp) D.M' i ≤
        (a_tol A_trial (Fintype.card Buyer) 1 / (Fintype.card Buyer : ℝ)) *
          D.effBankVal V inp i)
    (hG'_sub : D.G'.edges ⊆ inp.G.edges)
    (hM'_G' : D.G'.IsPerfectMatching D.M')
    (hnot_elem : ¬ D.G'.IsElementary)
    (hguard : ∀ (i : Buyer) (l : Title), (i, l) ∈ inp.G.edges \ D.G'.edges →
      (12 : ℝ) * (V (inp.reader i)).val D.E.toSet ≤
        D.effScore V inp i (D.M' i) - D.effScore V inp i l)
    {τ_eff : ℝ} (hτ : 0 ≤ τ_eff) :
    ∃ P : WeightedDivisionPlan D.E D.residualFn inp.G (D.effScore V inp)
        (fun i => V (inp.reader i)) τ_eff,
      P.IsProper := by
  classical
  set k := Fintype.card Buyer
  have hk_title : Fintype.card Title = k := (Fintype.card_congr D.M').symm
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let U : Buyer → ℝ := D.effBankVal V inp
  let a_norm : Buyer → Title → ℝ := fun i l => D.effScore V inp i l / U i
  set t₀ : ℝ := a_tol A_trial k 1 / (k : ℝ)
  have ht₀_nn : 0 ≤ t₀ := by unfold t₀ a_tol N_prec; positivity
  have hshort_G' : ∀ i : Buyer, D.G'.rowShortfall a_norm D.M' i ≤ t₀ := by
    intro i
    have hUi := hU_pos i
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun l hl => ?_
      have he_G : (i, l) ∈ inp.G.edges := hG'_sub (D.G'.mem_neighbors.mp hl)
      have h1 := (inp.G.sub_le_rowShortfall (D.effScore V inp) D.M' he_G).trans (hshort i)
      dsimp [a_norm]
      rw [← sub_div, div_le_iff₀ hUi]
      exact h1
    · exact ht₀_nn
  obtain ⟨M_star, p, hM_star_G', hp_supp, _, hp_sum⟩ :=
    exists_supporting_subsidy_of_shortfall D.G' a_norm D.M' hM'_G' ht₀_nn hshort_G'
  have hp_sum_quarter : (∑ l : Title, p l) ≤ 1 / 4 := by
    have h1 : (k : ℝ) ^ (2 : ℕ) * t₀ = (k : ℝ) * a_tol A_trial k 1 := by
      dsimp [t₀]; field_simp [hk_pos.ne']
    exact hp_sum.trans (h1.symm ▸ k_mul_a_tol_one_le_quarter hk1)
  have hp_le_quarter : ∀ l : Title, p l ≤ 1 / 4 := fun l =>
    (Finset.single_le_sum (fun l' _ => hp_supp.1 l') (Finset.mem_univ l)).trans hp_sum_quarter
  obtain ⟨T₁, hB₁_ne, hB₀_ne, hno_cross⟩ :=
    exists_one_way_cut_of_not_isElementary hM'_G' hk2 hnot_elem
  let B₁ : Finset Buyer := Finset.univ.filter fun i => D.M' i ∈ T₁
  have hB₁_card : B₁.card = T₁.card := by
    have himg : B₁.image D.M' = T₁ := by
      ext l
      simp only [Finset.mem_image, B₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi,
        fun hl => ⟨D.M'.symm l, by simpa using hl, D.M'.apply_symm_apply l⟩⟩
    rw [← himg, Finset.card_image_of_injective _ D.M'.injective]
  have hM_star_maps : B₁.image M_star = T₁ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨i, hiB₁, rfl⟩
      by_contra hnot_T₁
      exact hno_cross i (Finset.mem_filter.mp hiB₁).2 (M_star i) hnot_T₁ (hM_star_G' i)
    · rw [Finset.card_image_of_injective _ M_star.injective, hB₁_card]
  have hM_star_iff : ∀ i : Buyer, M_star i ∈ T₁ ↔ i ∈ B₁ := by
    intro i
    rw [← hM_star_maps, Finset.mem_image]
    exact ⟨fun ⟨i', hi', heq⟩ => M_star.injective heq ▸ hi', fun hi => ⟨i, hi, rfl⟩⟩
  have hsymm_iff : ∀ l : Title, M_star.symm l ∈ B₁ ↔ l ∈ T₁ := by
    intro l
    have h := hM_star_iff (M_star.symm l)
    rwa [Equiv.apply_symm_apply, iff_comm] at h
  let bonus : Title → ℝ := fun l => if l ∈ T₁ then 0 else 1 / (8 * (k : ℝ))
  have hbonus_nn : ∀ l, 0 ≤ bonus l := fun l => by
    dsimp [bonus]; split_ifs <;> positivity
  have hbonus_le : ∀ l, bonus l ≤ 1 / 8 := fun l => by
    dsimp [bonus]
    split_ifs
    · norm_num
    · have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hbonus_sum : (∑ l : Title, bonus l) ≤ 1 / 8 := by
    calc (∑ l : Title, bonus l) ≤ ∑ _l : Title, (1 / (8 * (k : ℝ))) := by
          refine Finset.sum_le_sum fun l _ => ?_
          dsimp [bonus]; split_ifs <;> [positivity; exact le_rfl]
      _ = (Fintype.card Title : ℝ) * (1 / (8 * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 1 / 8 := by
          have hkt : (Fintype.card Title : ℝ) = (k : ℝ) := by exact_mod_cast hk_title
          rw [hkt]; field_simp [hk_pos.ne']
  let c_rem : ℝ := (7 / 8 - ∑ l : Title, (p l + bonus l)) / (k : ℝ)
  have hcrem_nn : 0 ≤ c_rem := by
    dsimp [c_rem]
    rw [Finset.sum_add_distrib]
    exact div_nonneg (by linarith) hk_pos.le
  let c_rate : Title → ℝ := fun l => p l + bonus l + c_rem
  let f : Title → StepFn D.E := fun l _ => c_rate l
  let β : ℝ := 1 / (40 * (k : ℝ))
  let part : Buyer → Option ℕ := fun i => if i ∈ B₁ then some 1 else some 0
  have hint_const : ∀ (i : Buyer) (l : Title),
      stepIntegral D.E (fun r => D.residualFn r * f l r) (V (inp.reader i)) = c_rate l * U i := by
    intro i l
    have hfn : (fun r => D.residualFn r * f l r) = fun r => c_rate l * D.residualFn r := by
      ext r; dsimp [f]; ring
    rw [hfn, stepIntegral_smul]
    rfl
  have hsupp_unnorm : ∀ (i : Buyer) (l : Title), (i, l) ∈ D.G'.edges →
      D.effScore V inp i l + p l * U i ≤ D.effScore V inp i (M_star i) + p (M_star i) * U i := by
    intro i l he
    have hUi := hU_pos i
    have hmul := mul_le_mul_of_nonneg_right (hp_supp.2 i l he) hUi.le
    dsimp [a_norm] at hmul
    rwa [add_mul, add_mul, div_mul_cancel₀ _ hUi.ne', div_mul_cancel₀ _ hUi.ne'] at hmul
  have hdel_lead : ∀ (i : Buyer) (l : Title), (i, l) ∈ inp.G.edges \ D.G'.edges →
      (11 : ℝ) * U i ≤
        (D.effScore V inp i (M_star i) + c_rate (M_star i) * U i) -
          (D.effScore V inp i l + c_rate l * U i) := by
    intro i l hdel
    have hUi := hU_pos i
    have hU_le_E : U i ≤ (V (inp.reader i)).val D.E.toSet := by
      rw [← stepIntegral_one hE (V (inp.reader i))]
      exact stepIntegral_mono D.E hw_le1 (V (inp.reader i))
    have hg1 := hguard i l hdel
    have hg2 : 12 * U i ≤ D.effScore V inp i (D.M' i) - D.effScore V inp i l := by linarith
    have hM'_supp := hsupp_unnorm i (D.M' i) (hM'_G' i)
    have hpM' : 0 ≤ p (D.M' i) * U i := mul_nonneg (hp_supp.1 _) hUi.le
    have hpl : p l * U i ≤ (1 / 4 : ℝ) * U i :=
      mul_le_mul_of_nonneg_right (hp_le_quarter l) hUi.le
    have hbl : bonus l * U i ≤ (1 / 8 : ℝ) * U i :=
      mul_le_mul_of_nonneg_right (hbonus_le l) hUi.le
    have hbM : 0 ≤ bonus (M_star i) * U i := mul_nonneg (hbonus_nn _) hUi.le
    dsimp [c_rate]
    nlinarith
  have h4β_le_11 : 4 * β ≤ 11 := by
    dsimp [β]
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let plan : WeightedDivisionPlan D.E D.residualFn inp.G (D.effScore V inp)
      (fun i => V (inp.reader i)) τ_eff :=
    { f := f
      spare := 1 / 8
      beta := β
      M := M_star
      part := part
      f_nonneg := fun l _ => by
        dsimp [f, c_rate]
        linarith [hp_supp.1 l, hbonus_nn l, hcrem_nn]
      const_spare := fun _ => by
        dsimp [f, c_rate, c_rem]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hkt : (Fintype.card Title : ℝ) = (k : ℝ) := by exact_mod_cast hk_title
        rw [hkt, mul_div_cancel₀ _ hk_pos.ne']
        ring
      beta_pos := by dsimp [β]; positivity
      beta_le_spare := by
        dsimp [β]
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      is_matching := fun i => hG'_sub (hM_star_G' i)
      part_none_iff := fun i => by
        have hne0 : stepIntegral D.E D.residualFn (V (inp.reader i)) ≠ 0 := (hU_pos i).ne'
        dsimp [part]
        split_ifs <;> simp [hne0]
      within_shortfall := by
        intro i l hpos hedge hpart
        rw [hint_const i l, hint_const i (M_star i)]
        by_cases he' : (i, l) ∈ D.G'.edges
        · have hsame : (l ∈ T₁) ↔ (M_star i ∈ T₁) := by
            rw [← hsymm_iff l, hM_star_iff i]
            dsimp [part] at hpart
            by_cases h1 : M_star.symm l ∈ B₁ <;> by_cases h2 : i ∈ B₁ <;>
              simp [h1, h2] at hpart ⊢
          have hbon_eq : bonus l = bonus (M_star i) := by
            dsimp [bonus]; by_cases h : M_star i ∈ T₁
            · simp [h, hsame.mpr h]
            · have hl : l ∉ T₁ := fun h' => h (hsame.mp h')
              simp [h, hl]
          have hs := hsupp_unnorm i l he'
          have hle0 : (D.effScore V inp i l + c_rate l * U i) -
              (D.effScore V inp i (M_star i) + c_rate (M_star i) * U i) ≤ 0 := by
            dsimp [c_rate]; rw [hbon_eq]; nlinarith
          exact hle0.trans (by dsimp [β]; positivity)
        · have h11 := hdel_lead i l (Finset.mem_sdiff.mpr ⟨hedge, he'⟩)
          have hUi_nn : 0 ≤ U i := hpos.le
          have hle0 : (D.effScore V inp i l + c_rate l * U i) -
              (D.effScore V inp i (M_star i) + c_rate (M_star i) * U i) ≤ 0 := by linarith
          exact hle0.trans (by dsimp [β]; positivity)
      outside_lead := by
        intro i l hpos hedge hpart
        rw [hint_const i l, hint_const i (M_star i)]
        by_cases he' : (i, l) ∈ D.G'.edges
        · -- Cannot have i ∈ B₁ and l ∉ T₁ because no D.G'-edge goes from B₁ to T₁ᶜ!
          have hi_not : i ∉ B₁ := by
            intro hiB₁
            have hl_T₁ : l ∈ T₁ := by
              by_contra hl_not
              exact hno_cross i (Finset.mem_filter.mp hiB₁).2 l hl_not he'
            have hsymm_B₁ : M_star.symm l ∈ B₁ := (hsymm_iff l).mpr hl_T₁
            apply hpart
            dsimp [part]; simp [hiB₁, hsymm_B₁]
          have hl_in_B₁ : M_star.symm l ∈ B₁ := by
            by_contra hl_not
            apply hpart
            dsimp [part]; simp [hi_not, hl_not]
          have hl_T₁ : l ∈ T₁ := (hsymm_iff l).mp hl_in_B₁
          have hMi_not_T₁ : M_star i ∉ T₁ := fun h => hi_not ((hM_star_iff i).mp h)
          have hbon_l : bonus l = 0 := by simp [bonus, hl_T₁]
          have hbon_M : bonus (M_star i) = 1 / (8 * (k : ℝ)) := by simp [bonus, hMi_not_T₁]
          have hs := hsupp_unnorm i l he'
          have h4β : 4 * β ≤ 1 / (8 * (k : ℝ)) := by
            dsimp [β]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have h4β_U : 4 * β * U i ≤ (1 / (8 * (k : ℝ))) * U i :=
            mul_le_mul_of_nonneg_right h4β hpos.le
          change 4 * β * U i ≤ _
          dsimp [c_rate]
          rw [hbon_l, hbon_M]
          linarith
        · have h11 := hdel_lead i l (Finset.mem_sdiff.mpr ⟨hedge, he'⟩)
          have h4β_U : 4 * β * U i ≤ 11 * U i := mul_le_mul_of_nonneg_right h4β_le_11 hpos.le
          exact h4β_U.trans h11
      null_favorite := fun i _ hzero _ => False.elim ((hU_pos i).ne' hzero) }
  obtain ⟨i₁, hi₁⟩ := hB₁_ne
  obtain ⟨i₀, hi₀⟩ := hB₀_ne
  have hi₁_in : i₁ ∈ B₁ := hi₁
  have hi₀_not : i₀ ∉ B₁ := by
    simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ ⊢
    exact hi₀
  refine ⟨plan, plan.isProper_of_ne (i₁ := i₁) (i₂ := i₀) ?_⟩
  change part i₁ ≠ part i₀
  simp [part, hi₁_in, hi₀_not]

private lemma inv_N_prec_pow_pos (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 < (N_prec k)⁻¹ ^ m := by
  have hN : 0 < N_prec k := by
    unfold N_prec
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  exact pow_pos (inv_pos.mpr hN) m

end TK

/-- **Master Division-Outcome to `FractionalDivisionPlan` Bridge Theorem**:
Every verified fractional division outcome `GenuineDivisionOK V H inp D` (across all three kinds
`.graph`, `.null`, and `.measured`) induces a valid proper physical
`FractionalDivisionPlan D.E inp.G (inp.totalFixedScore V D.add) (fun i => V (inp.reader i))`
ready for the Appendix B physical division compiler! -/
theorem GenuineDivisionOK.exists_proper_fractionalDivisionPlan {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {V : Fin n → CakeValuation} {H : ℕ} {inp : GenuineTrialInput n Buyer Title}
    {D : GenuineDivisionOutcome Buyer Title}
    (hk2 : 2 ≤ Fintype.card Buyer)
    (hD : GenuineDivisionOK V H inp D) :
    ∃ P : FractionalDivisionPlan D.E inp.G (inp.totalFixedScore V D.add)
        (fun i => V (inp.reader i)),
      P.IsProper := by
  classical
  let k := Fintype.card Buyer
  have hk1_card : 1 ≤ Fintype.card Buyer := by omega
  have hk1 : 1 ≤ k := hk1_card
  have : Nonempty Buyer := Fintype.card_pos_iff.mp (by omega)
  let w_star : ℝ := (N_prec (Fintype.card Buyer))⁻¹ ^ TK.c_r_trial
  have hw_star_pos : 0 < w_star :=
    TK.inv_N_prec_pow_pos TK.c_r_trial hk1_card
  have hres_ge : ∀ r : Fin D.E.segs.length, w_star ≤ D.residualFn r := hD.residual_ge
  have hw_nn : ∀ r, 0 ≤ D.residualFn r := fun r => hw_star_pos.le.trans (hres_ge r)
  have hw_le1 : ∀ r, D.residualFn r ≤ 1 := by
    intro r
    unfold GenuineDivisionOutcome.residualFn
    have : 0 ≤ ∑ l : Title, D.refund l r := Finset.sum_nonneg fun l _ => hD.refund_nonneg l r
    linarith
  let τ_eff : ℝ := tauParam k * w_star
  have hτ_eff_nn : 0 ≤ τ_eff := mul_nonneg (tauParam_nonneg k) hw_star_pos.le
  -- Suffices to construct a proper WeightedDivisionPlan on (D.E, D.residualFn) at tolerance τ_eff,
  -- then translateRefundPlan converts it to a physical FractionalDivisionPlan!
  suffices heff : ∃ P_eff : WeightedDivisionPlan D.E D.residualFn inp.G (D.effScore V inp)
      (fun i => V (inp.reader i)) τ_eff, P_eff.IsProper by
    obtain ⟨P_eff, hprop⟩ := heff
    let P_phys := translateRefundPlan D.E hD.E_valid D.refund D.residualFn w_star inp.G
      (inp.totalFixedScore V D.add) (fun i => V (inp.reader i)) (tauParam k)
      hD.refund_nonneg (fun _ => rfl) hw_star_pos hres_ge (tauParam_nonneg k) P_eff
    have hpart_eq : P_phys.part = P_eff.part := rfl
    exact ⟨P_phys, by unfold WeightedDivisionPlan.IsProper at hprop ⊢; rwa [hpart_eq]⟩
  -- Case 1: Some buyer has effective bank value U_i = 0 (covers `.null`, plus any null row!)
  by_cases hex_null : ∃ i : Buyer, D.effBankVal V inp i = 0
  · have hpos_short : ∀ (i : Buyer) (l : Title),
        0 < D.effBankVal V inp i → (i, l) ∈ inp.G.edges →
        D.effScore V inp i l - D.effScore V inp i (D.M' i) ≤
          (1 / (100 * (k : ℝ) ^ (3 : ℕ))) * D.effBankVal V inp i := by
      intro i l hpos hedge
      have h1 := (inp.G.sub_le_rowShortfall (D.effScore V inp) D.M' hedge).trans (hD.eff_shortfall i)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (TK.a_tol_one_div_k_le_null_tol hk1) hpos.le)
    obtain ⟨P_eff, _, _, _, hprop⟩ := separateBankNullBuyers D.E D.residualFn inp.G
      (D.effScore V inp) (fun i => V (inp.reader i)) D.M' hw_nn hD.is_matching
      hD.null_open_favorite hpos_short hex_null hD.exists_pos_eff hτ_eff_nn
    exact ⟨P_eff, hprop⟩
  · -- Case 2: Every buyer has positive effective bank value `0 < U_i`!
    push Not at hex_null
    have hU_pos : ∀ i : Buyer, 0 < D.effBankVal V inp i := fun i =>
      lt_of_le_of_ne (stepIntegral_nonneg D.E hw_nn _) (Ne.symm (hex_null i))
    have hwit := hD.witness
    cases hkind : D.kind
    · -- `.graph`
      rw [hkind] at hwit
      rcases hwit with ⟨hG'_sub, hM'_G', hnot_elem, hguard⟩
      exact TK.graph_division_all_pos_plan V inp D hk2 hD.E_valid hw_nn hw_le1
        hU_pos hD.eff_shortfall hG'_sub hM'_G' hnot_elem hguard hτ_eff_nn
    · -- `.null`: impossible since `hex_null` was negated!
      rw [hkind] at hwit
      exact False.elim ((hex_null D.i₁) hwit.1)
    · -- `.measured`
      rw [hkind] at hwit
      rcases hwit with ⟨hQ_bds, _, _, hgap⟩
      let U : Buyer → ℝ := D.effBankVal V inp
      let a_norm : Buyer → Title → ℝ := fun i l => D.effScore V inp i l / U i
      let t₀ : ℝ := a_tol TK.A_trial k 1 / (k : ℝ)
      have ht₀_nn : 0 ≤ t₀ := by
        have h1 : 0 ≤ (8 : ℝ)⁻¹ ^ 1 := by norm_num
        have h2 : 0 ≤ (N_prec k)⁻¹ ^ TK.A_trial :=
          (TK.inv_N_prec_pow_pos TK.A_trial hk1).le
        exact div_nonneg (mul_nonneg h1 h2) (Nat.cast_nonneg k)
      have hshort_norm : ∀ i : Buyer, inp.G.rowShortfall a_norm D.M' i ≤ t₀ := by
        intro i
        have hUi := hU_pos i
        unfold BipOpenGraph.rowShortfall
        split_ifs with hne
        · refine Finset.sup'_le hne _ fun l hl => ?_
          have h1 := (inp.G.sub_le_rowShortfall (D.effScore V inp) D.M'
            (inp.G.mem_neighbors.mp hl)).trans (hD.eff_shortfall i)
          dsimp [a_norm]
          rw [← sub_div, div_le_iff₀ hUi]
          exact h1
        · exact ht₀_nn
      obtain ⟨M_star, p, hM_star, hp_supp, _, hp_sum⟩ :=
        exists_supporting_subsidy_of_shortfall inp.G a_norm D.M' hD.is_matching ht₀_nn hshort_norm
      have hp_quarter : (∑ l : Title, p l) ≤ 1 / 4 := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have h1 : (k : ℝ) ^ (2 : ℕ) * t₀ = (k : ℝ) * a_tol TK.A_trial k 1 := by
          dsimp [t₀]; field_simp [hk_pos.ne']
        exact hp_sum.trans (h1.symm ▸ TK.k_mul_a_tol_one_le_quarter hk1)
      let r_range : ℝ := (N_prec (Fintype.card Buyer))⁻¹ ^ TK.c_gap_trial
      have hr_pos : 0 < r_range :=
        TK.inv_N_prec_pow_pos TK.c_gap_trial hk1_card
      have hgap' : r_range ≤
          |stepIntegral D.E (fun r => D.residualFn r * D.Q r) (V (inp.reader D.i₁)) /
              D.effBankVal V inp D.i₁ -
            stepIntegral D.E (fun r => D.residualFn r * D.Q r) (V (inp.reader D.i₂)) /
              D.effBankVal V inp D.i₂| := hgap
      let mean_fn : Buyer → ℝ := fun i =>
        stepIntegral D.E (fun r => D.residualFn r * D.Q r) (V (inp.reader i)) / U i
      by_cases hord : mean_fn D.i₁ ≤ mean_fn D.i₂
      · have hrange : r_range ≤ mean_fn D.i₂ - mean_fn D.i₁ := by
          have : |mean_fn D.i₁ - mean_fn D.i₂| = mean_fn D.i₂ - mean_fn D.i₁ := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord)]
          linarith [hgap']
        obtain ⟨P_eff, _, _, _, hprop⟩ :=
          lemma_A1_of_mean_range D.E D.residualFn inp.G (D.effScore V inp)
            (fun i => V (inp.reader i)) M_star p D.Q hw_nn hU_pos hM_star hp_supp hp_quarter
            hQ_bds hr_pos hrange hτ_eff_nn
        exact ⟨P_eff, hprop⟩
      · have hrange : r_range ≤ mean_fn D.i₁ - mean_fn D.i₂ := by
          have hgt : mean_fn D.i₂ ≤ mean_fn D.i₁ := le_of_not_ge hord
          have : |mean_fn D.i₁ - mean_fn D.i₂| = mean_fn D.i₁ - mean_fn D.i₂ :=
            abs_of_nonneg (sub_nonneg.mpr hgt)
          linarith [hgap']
        obtain ⟨P_eff, _, _, _, hprop⟩ :=
          lemma_A1_of_mean_range D.E D.residualFn inp.G (D.effScore V inp)
            (fun i => V (inp.reader i)) M_star p D.Q hw_nn hU_pos hM_star hp_supp hp_quarter
            hQ_bds hr_pos hrange hτ_eff_nn
        exact ⟨P_eff, hprop⟩

/-! ## Part 8: Verified Phase Progress Events & `GlobalComplexity.PhaseLedger` Charging -/

/-- Atomic verified progress events at level `j` (`1 ≤ j ≤ H + 1`) inside a genuine trial started
at root scale `j₀`, aligned 1-to-1 with the nine event counters of `GlobalComplexity.PhaseLedger`
(Sections 3.4 & 3.5, lines 835–960). -/
inductive TrialProgressEvent {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (K H j₀ : ℕ) :
    ℕ → BipOpenGraph Buyer Title → BipOpenGraph Buyer Title → Type
  /-- Genuine division or completion at root level `j = j₀`, charged `w_{j₀} ≤ w_1`. -/
  | divOrComp (G : BipOpenGraph Buyer Title) :
      TrialProgressEvent K H j₀ j₀ G G
  /-- Ordinary batch at level `1 ≤ j ≤ H + 1` (including the enclosed bottom `j = H + 1` with
      cutoff `d_H = d_{min(j, H)}`) deleting `≥ c_ord * d_{min(j, H)}` incidences, either at
      `j = 1`, at a direct root entrance (`j = j₀`, where `|G| ≤ 500 A_{j - 1}`), or at titles
      public at the preceding cutoff `(d_{j - 1}, ⌊100 K / T_{j - 1}⌋)`. -/
  | ordinaryBatch (j : ℕ) (G G' : BipOpenGraph Buyer Title) (S : Finset (Buyer × Title))
      (hj1 : 1 ≤ j) (hjH1 : j ≤ H + 1)
      (hsub : G'.edges ⊆ G.edges)
      (hS : S ⊆ G.edges \ G'.edges)
      (hcard : TK.c_ord_trial * (d_heavy K (min j H) : ℝ) ≤ (S.card : ℝ))
      (helig :
        j = 1 ∨
        (j = j₀ ∧ (G.numEdges : ℝ) ≤ 500 * A_budget K (j - 1)) ∨
        ∀ e ∈ S,
          ¬ GlobalComplexity.IsRetainedComp G (GlobalComplexity.cutoffD K (j - 1))
              (100 * K / GlobalComplexity.scaleT (j - 1)) (Sum.inr e.2)) :
      TrialProgressEvent K H j₀ j G G'
  /-- Factor-`K^{1/2}` certificate potential decrease `Φ(G') ≤ K^{-1/2} Φ(G)` (`1 ≤ j ≤ H`). -/
  | certDrop (j : ℕ) (G G' : BipOpenGraph Buyer Title)
      (hj1 : 1 ≤ j) (hjH : j ≤ H)
      (hssub : G'.edges ⊂ G.edges)
      (hdrop : certPotential K G' ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * certPotential K G) :
      TrialProgressEvent K H j₀ j G G'
  /-- Private-price batch (Lemma D.1) at level `1 ≤ j ≤ H + 1` deleting reciprocal-degree weight
      `> 1 / 8` at titles of degree `≥ d_{min(j, H)}`. -/
  | privatePrice (j : ℕ) (G G' : BipOpenGraph Buyer Title) (S : Finset (Buyer × Title))
      (hj1 : 1 ≤ j) (hjH1 : j ≤ H + 1)
      (hsub : G'.edges ⊆ G.edges)
      (hS : S ⊆ G.edges \ G'.edges)
      (hheavy : ∀ e ∈ S, d_heavy K (min j H) ≤ G.titleDeg e.2)
      (hwt : (1 : ℝ) / 8 < ∑ e ∈ S, G.edgeWeight e) :
      TrialProgressEvent K H j₀ j G G'
  /-- Local stopping event at level `1 ≤ j ≤ H`: heavy-structure change, heavy-degree drop to
      `≤ 1` or `0` (pendant deletion), or crossing `500 A_j`. -/
  | localStop (j : ℕ) (G G' : BipOpenGraph Buyer Title)
      (hj1 : 1 ≤ j) (hjH : j ≤ H)
      (hssub : G'.edges ⊂ G.edges)
      (hev :
        ((G'.numEdges : ℝ) ≤ 500 * A_budget K j ∧ 500 * A_budget K j < (G.numEdges : ℝ)) ∨
        VerifiedReturns.heavyStructure G' (d_heavy K j) (100 * (K : ℝ) / (T_scale j : ℝ)) ≠
          VerifiedReturns.heavyStructure G (d_heavy K j) (100 * (K : ℝ) / (T_scale j : ℝ)) ∨
        (∃ i : Buyer,
          (1 < GlobalComplexity.heavyDeg G (d_heavy K j) i ∧
            GlobalComplexity.heavyDeg G' (d_heavy K j) i ≤ 1) ∨
          (0 < GlobalComplexity.heavyDeg G (d_heavy K j) i ∧
            GlobalComplexity.heavyDeg G' (d_heavy K j) i = 0))) :
      TrialProgressEvent K H j₀ j G G'
  /-- Cumulative edge-loss stop `|G| - |G'| ≥ A_H` at level `1 ≤ j ≤ H`. -/
  | cumLossStop (j : ℕ) (G G' : BipOpenGraph Buyer Title)
      (hj1 : 1 ≤ j) (hjH : j ≤ H)
      (hsub : G'.edges ⊆ G.edges)
      (hloss : A_budget K H ≤ (G.numEdges : ℝ) - (G'.numEdges : ℝ)) :
      TrialProgressEvent K H j₀ j G G'
  /-- Sparse-bottom title degree halving at level `j = H + 1` (Section C.4). -/
  | sparseHalving (G G' : BipOpenGraph Buyer Title) (l : Title)
      (hsub : G'.edges ⊆ G.edges)
      (hpos : 1 ≤ G.titleDeg l)
      (hhalf : 2 * G'.titleDeg l ≤ G.titleDeg l) :
      TrialProgressEvent K H j₀ (H + 1) G G'
  /-- Sparse-bottom batch with `|G| - |G'| ≥ c_sp * m_H` (`Δ ≥ m_H`, `|G| ≤ 500 A_H`) at `j = H + 1`. -/
  | sparseLargeBatch (G G' : BipOpenGraph Buyer Title) (S : Finset (Buyer × Title))
      (hsub : G'.edges ⊆ G.edges)
      (hS : S ⊆ G.edges \ G'.edges)
      (he0 : (G.numEdges : ℝ) ≤ 500 * A_budget K H)
      (hlarge : TK.c_sp_trial * (m_stock K H : ℝ) ≤ (S.card : ℝ)) :
      TrialProgressEvent K H j₀ (H + 1) G G'
  /-- Sparse-bottom batch with `Δ < m_H` contracting `|G'| ≤ (1 - c_sp / K) |G|` at `j = H + 1`. -/
  | sparseSmallBatch (G G' : BipOpenGraph Buyer Title) (S : Finset (Buyer × Title))
      (hsub : G'.edges ⊆ G.edges)
      (hS : S.Nonempty)
      (hS_sub : S ⊆ G.edges \ G'.edges)
      (h1 : 1 ≤ G.numEdges)
      (hcontract : (G'.numEdges : ℝ) ≤ (1 - TK.c_sp_trial / (K : ℝ)) * (G.numEdges : ℝ)) :
      TrialProgressEvent K H j₀ (H + 1) G G'

lemma TrialProgressEvent.edges_subset {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ j : ℕ} {G G' : BipOpenGraph Buyer Title}
    (ev : TrialProgressEvent K H j₀ j G G') :
    G'.edges ⊆ G.edges := by
  cases ev with
  | divOrComp _ => exact Finset.Subset.refl _
  | ordinaryBatch _ _ _ _ _ _ hsub _ _ _ => exact hsub
  | certDrop _ _ _ _ _ hssub _ => exact hssub.1
  | privatePrice _ _ _ _ _ _ hsub _ _ _ => exact hsub
  | localStop _ _ _ _ _ hssub _ => exact hssub.1
  | cumLossStop _ _ _ _ _ hsub _ => exact hsub
  | sparseHalving _ _ _ hsub _ _ => exact hsub
  | sparseLargeBatch _ _ _ hsub _ _ _ => exact hsub
  | sparseSmallBatch _ _ _ hsub _ _ _ _ => exact hsub

/-- Retained-list charge tree of a genuine trial at phase size `K`: either a single verified
`TrialProgressEvent` at level `j` (receiving charge `w_j`), or a full list of `128^3` sequential
child continuations at level `j + 1` (each receiving `w_{j+1} = w_j / 128^3`, summing to `w_j`!). -/
inductive TrialProgressTree {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (K H j₀ : ℕ) :
    ℕ → BipOpenGraph Buyer Title → BipOpenGraph Buyer Title → Type
  | leaf {j : ℕ} {G G' : BipOpenGraph Buyer Title}
      (ev : TrialProgressEvent K H j₀ j G G') :
      TrialProgressTree K H j₀ j G G'
  | full {j : ℕ} (hj1 : 1 ≤ j) (hjH : j ≤ H)
      (Gs : Fin (128 ^ 3 + 1) → BipOpenGraph Buyer Title)
      (children : ∀ p : Fin (128 ^ 3),
        TrialProgressTree K H j₀ (j + 1) (Gs p.castSucc) (Gs p.succ)) :
      TrialProgressTree K H j₀ j (Gs 0) (Gs (Fin.last (128 ^ 3)))

/-- Total `PhaseLedger`-compatible charge distributed to the leaf events of a `TrialProgressTree`. -/
noncomputable def TrialProgressTree.ledgerCharge {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} (Cw : ℝ) :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title},
      TrialProgressTree K H j₀ j G G' → ℝ
  | j, _, _, .leaf ev =>
      match ev with
      | .divOrComp _ => GlobalComplexity.trialW Cw K 1
      | .certDrop _ _ _ _ _ _ _ => GlobalComplexity.trialW Cw K 1
      | _ => GlobalComplexity.trialW Cw K j
  | _, _, _, .full _ _ _ children =>
      ∑ p : Fin (128 ^ 3), (children p).ledgerCharge Cw

/-- **Exact Charge Conservation & Domination Theorem (Section 3.4(b))**:
For every `Cw ≥ 0` and every `TrialProgressTree` rooted at level `j ≥ 1`, `w_j = trialW Cw K j`
is bounded above by the `PhaseLedger` charges of its leaf progress events (`w_j = ∑ w_{leaf}`,
with `divOrComp` and `certDrop` receiving `w_1 ≥ w_j`!). -/
theorem TrialProgressTree.trialW_le_ledgerCharge {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title}
      (T : TrialProgressTree K H j₀ j G G'),
      1 ≤ j →
      GlobalComplexity.trialW Cw K j ≤ T.ledgerCharge Cw
  | j, _, _, .leaf ev, _ => by
      cases ev <;> simp only [TrialProgressTree.ledgerCharge]
      · exact GlobalComplexity.trialW_le_trialW_one hCw K j₀
      · exact le_rfl
      · exact GlobalComplexity.trialW_le_trialW_one hCw K j
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
  | j, _, _, .full hj1 _ _ children, _ => by
      simp only [TrialProgressTree.ledgerCharge]
      calc GlobalComplexity.trialW Cw K j
          = (128 : ℝ) ^ 3 * GlobalComplexity.trialW Cw K (j + 1) := by
              rw [GlobalComplexity.trialW_succ Cw K hj1]
              field_simp
        _ = ∑ _p : Fin (128 ^ 3), GlobalComplexity.trialW Cw K (j + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
        _ ≤ ∑ p : Fin (128 ^ 3), (children p).ledgerCharge Cw :=
              Finset.sum_le_sum fun p _ =>
                TrialProgressTree.trialW_le_ledgerCharge hCw (children p) (by omega)

/-! ### Phase-Level Aggregation into `GlobalComplexity.PhaseLedger` -/

/-- Above `K_0_trial`, `GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K`
(directly discharging hypothesis `hTH` of `lemma_3_5_1_total_queries_cubic_of_ledgers`). -/
theorem scaleT_levelsH_le_of_K_0_trial {K : ℕ} (hK : TK.K_0_trial ≤ K) :
    GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K := by
  have h25 : 25600 ^ 50 ≤ K := le_trans TK.cutoff_25600_le_K_0_trial hK
  have h1 : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) h25
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr h1
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hTH := T_scale_H_levels_le_half_rpow h25
  have hrpow : (K : ℝ) ^ ((1 : ℝ) / 5) ≤ (K : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
    rwa [Real.rpow_one] at this
  have hreal : (T_scale (H_levels K) : ℝ) ≤ (K : ℝ) := by
    have := Real.rpow_nonneg hK_pos.le ((1 : ℝ) / 5)
    linarith
  exact Nat.cast_le.mp hreal

/-- One flattened atomic progress step along a phase shrinking chain. -/
structure FlatProgressStep (K H : ℕ) (Buyer Title : Type)
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] where
  j₀ : ℕ
  j : ℕ
  G : BipOpenGraph Buyer Title
  G' : BipOpenGraph Buyer Title
  ev : TrialProgressEvent K H j₀ j G G'

/-- Single-step ledger charge matching `TrialProgressTree.ledgerCharge`. -/
noncomputable def FlatProgressStep.charge {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (Cw : ℝ) : FlatProgressStep K H Buyer Title → ℝ
  | ⟨_, j, _, _, ev⟩ =>
      match ev with
      | .divOrComp _ => GlobalComplexity.trialW Cw K 1
      | .certDrop _ _ _ _ _ _ _ => GlobalComplexity.trialW Cw K 1
      | _ => GlobalComplexity.trialW Cw K j

/-- Whether a `FlatProgressStep` is a `.divOrComp` event. -/
def FlatProgressStep.isDivOrComp {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .divOrComp _ => true
      | _ => false

/-- Contiguous chain invariant on a list of `FlatProgressStep`s from `G_start` to `G_end`. -/
def IsFlatStepChain {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    List (FlatProgressStep K H Buyer Title) →
      BipOpenGraph Buyer Title → BipOpenGraph Buyer Title → Prop
  | [], G_s, G_e => G_s = G_e
  | st :: rest, G_s, G_e => st.G = G_s ∧ IsFlatStepChain rest st.G' G_e

lemma IsFlatStepChain.append {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    ∀ {l₁ l₂ : List (FlatProgressStep K H Buyer Title)}
      {G₁ G₂ G₃ : BipOpenGraph Buyer Title},
      IsFlatStepChain l₁ G₁ G₂ → IsFlatStepChain l₂ G₂ G₃ →
      IsFlatStepChain (l₁ ++ l₂) G₁ G₃
  | [], _, _, _, _, rfl, h2 => h2
  | _ :: _, _, _, _, _, ⟨rfl, h1⟩, h2 => ⟨rfl, IsFlatStepChain.append h1 h2⟩

namespace TK

/-- Symbolic `Fin m`-indexed list concatenation avoiding kernel reduction of large `m` (`128^3`). -/
def finFlatMap {α : Type*} : {m : ℕ} → (Fin m → List α) → List α
  | 0, _ => []
  | _ + 1, f => finFlatMap (fun p => f p.castSucc) ++ f (Fin.last _)

lemma finFlatMap_isChain {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H : ℕ} :
    ∀ {m : ℕ} (Gs : Fin (m + 1) → BipOpenGraph Buyer Title)
      (f : Fin m → List (FlatProgressStep K H Buyer Title)),
      (∀ p : Fin m, IsFlatStepChain (f p) (Gs p.castSucc) (Gs p.succ)) →
      IsFlatStepChain (finFlatMap f) (Gs 0) (Gs (Fin.last m))
  | 0, _, _, _ => rfl
  | m + 1, Gs, f, hf => by
      simp only [finFlatMap]
      have ih := finFlatMap_isChain (fun i : Fin (m + 1) => Gs i.castSucc)
        (fun p : Fin m => f p.castSucc)
        (fun p : Fin m => hf p.castSucc)
      have hlast : Gs (Fin.last m).castSucc = (fun i : Fin (m + 1) => Gs i.castSucc) (Fin.last m) := rfl
      exact ih.append (hlast ▸ hf (Fin.last m))

lemma sum_map_finFlatMap {α : Type*} (g : α → ℝ) :
    ∀ {m : ℕ} (f : Fin m → List α),
      ((finFlatMap f).map g).sum = ∑ p : Fin m, ((f p).map g).sum
  | 0, _ => by simp [finFlatMap]
  | m + 1, f => by
      simp only [finFlatMap, List.map_append, List.sum_append,
        sum_map_finFlatMap g (fun p : Fin m => f p.castSucc), Fin.sum_univ_castSucc]

attribute [irreducible] finFlatMap

end TK

/-- Flatten any `TrialProgressTree` into a contiguous shrinking chain of `FlatProgressStep`s. -/
def TrialProgressTree.toFlatSteps {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title},
      TrialProgressTree K H j₀ j G G' → List (FlatProgressStep K H Buyer Title)
  | j, G, G', .leaf ev => [⟨j₀, j, G, G', ev⟩]
  | _, _, _, .full _ _ _ children =>
      TK.finFlatMap fun p => (children p).toFlatSteps

theorem TrialProgressTree.toFlatSteps_isChain {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title}
      (T : TrialProgressTree K H j₀ j G G'),
      IsFlatStepChain T.toFlatSteps G G'
  | _, _, _, .leaf _ => ⟨rfl, rfl⟩
  | _, _, _, .full _ _ Gs children => by
      simp only [TrialProgressTree.toFlatSteps]
      exact TK.finFlatMap_isChain Gs (fun p => (children p).toFlatSteps)
        (fun p => (children p).toFlatSteps_isChain)

theorem TrialProgressTree.sum_toFlatSteps_charge {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} (Cw : ℝ) :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title}
      (T : TrialProgressTree K H j₀ j G G'),
      (T.toFlatSteps.map (FlatProgressStep.charge Cw)).sum = T.ledgerCharge Cw
  | _, _, _, .leaf ev => by
      cases ev <;> simp [TrialProgressTree.toFlatSteps, FlatProgressStep.charge,
        TrialProgressTree.ledgerCharge]
  | _, _, _, .full _ _ _ children => by
      simp only [TrialProgressTree.toFlatSteps, TrialProgressTree.ledgerCharge,
        TK.sum_map_finFlatMap]
      exact Finset.sum_congr rfl fun p _ => (children p).sum_toFlatSteps_charge Cw

namespace TK

def FlatStepOrdAt {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (j_target : ℕ) : FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .ordinaryBatch j _ _ _ _ _ _ _ _ _ => decide (j = j_target)
      | _ => false

def FlatStepPrivAt {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (j_target : ℕ) : FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .privatePrice j _ _ _ _ _ _ _ _ _ => decide (j = j_target)
      | _ => false

def FlatStepStopAt {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (j_target : ℕ) : FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .localStop j _ _ _ _ _ _ => decide (j = j_target)
      | _ => false

def FlatStepLossAt {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (j_target : ℕ) : FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .cumLossStop j _ _ _ _ _ _ => decide (j = j_target)
      | _ => false

def FlatStepIsCert {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .certDrop _ _ _ _ _ _ _ => true
      | _ => false

def FlatStepIsHalf {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .sparseHalving _ _ _ _ _ _ => true
      | _ => false

def FlatStepIsBig {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .sparseLargeBatch _ _ _ _ _ _ _ => true
      | _ => false

def FlatStepIsSmall {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    FlatProgressStep K H Buyer Title → Bool
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .sparseSmallBatch _ _ _ _ _ _ _ _ => true
      | _ => false

def FlatStepBatchSet {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    FlatProgressStep K H Buyer Title → Finset (Buyer × Title)
  | ⟨_, _, _, _, ev⟩ =>
      match ev with
      | .ordinaryBatch _ _ _ S _ _ _ _ _ _ => S
      | .privatePrice _ _ _ S _ _ _ _ _ _ => S
      | .sparseLargeBatch _ _ S _ _ _ _ => S
      | .sparseSmallBatch _ _ S _ _ _ _ _ => S
      | _ => ∅

def chainGraph {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G_end : BipOpenGraph Buyer Title)
    (steps : List (FlatProgressStep K H Buyer Title)) (t : ℕ) :
    BipOpenGraph Buyer Title :=
  if h : t < steps.length then (steps[t]).G else G_end

lemma chainGraph_zero {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {steps : List (FlatProgressStep K H Buyer Title)}
    {G_start G_end : BipOpenGraph Buyer Title}
    (hchain : IsFlatStepChain steps G_start G_end) :
    chainGraph G_end steps 0 = G_start := by
  cases steps with
  | nil =>
      change G_start = G_end at hchain
      simp [chainGraph, hchain]
  | cons st rest =>
      simp [chainGraph, hchain.1]

lemma chainGraph_step {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] :
    ∀ (steps : List (FlatProgressStep K H Buyer Title))
      {G_start G_end : BipOpenGraph Buyer Title},
      IsFlatStepChain steps G_start G_end →
      ∀ (t : ℕ) (ht : t < steps.length),
        chainGraph G_end steps t = (steps[t]).G ∧
        chainGraph G_end steps (t + 1) = (steps[t]).G'
  | [], _, _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | st :: rest, _, G_end, ⟨_, hrest⟩, 0, _ => by
      refine ⟨by simp [chainGraph], ?_⟩
      cases rest with
      | nil =>
          change st.G' = G_end at hrest
          simp [chainGraph, hrest]
      | cons st₂ rest' =>
          simp [chainGraph, hrest.1]
  | st :: rest, _, G_end, ⟨_, hrest⟩, t + 1, ht => by
      have ht' : t < rest.length := Nat.lt_of_succ_lt_succ ht
      have ih := chainGraph_step rest hrest t ht'
      refine ⟨?_, ?_⟩
      · simp only [chainGraph, ht, ↓reduceDIte]
      · have hsucc : chainGraph G_end (st :: rest) (t + 2) = chainGraph G_end rest (t + 1) := by
          by_cases h1 : t + 1 < rest.length
          · have h2 : t + 2 < (st :: rest).length := Nat.succ_lt_succ h1
            simp only [chainGraph, h2, h1, ↓reduceDIte]
            rfl
          · have h2 : ¬ t + 2 < (st :: rest).length := fun h => h1 (Nat.lt_of_succ_lt_succ h)
            simp only [chainGraph, h2, h1, ↓reduceDIte]
        rw [hsucc, ih.2]
        rfl

lemma chainGraph_isShrinking {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {steps : List (FlatProgressStep K H Buyer Title)}
    {G_start G_end : BipOpenGraph Buyer Title}
    (hchain : IsFlatStepChain steps G_start G_end) :
    GlobalComplexity.IsShrinking (chainGraph G_end steps) := by
  intro t
  by_cases ht : t < steps.length
  · obtain ⟨h0, h1⟩ := chainGraph_step steps hchain t ht
    rw [h0, h1]
    exact (steps[t]).ev.edges_subset
  · have ht1 : ¬ t + 1 < steps.length := by omega
    simp [chainGraph, ht, ht1]

private lemma verified_heavyDeg_eq_global {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) :
    VerifiedReturns.heavyDeg G d i = GlobalComplexity.heavyDeg G d i := by
  unfold VerifiedReturns.heavyDeg GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  congr 1
  ext l
  simp [BipOpenGraph.mem_neighbors]

private lemma isRetainedAt_iff_isRetainedComp {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (K j d : ℕ) (v : Buyer ⊕ Title) :
    VerifiedReturns.IsRetainedAt G d (100 * (K : ℝ) / (T_scale j : ℝ)) v ↔
      GlobalComplexity.IsRetainedComp G d (100 * K / GlobalComplexity.scaleT j) v := by
  unfold VerifiedReturns.IsRetainedAt GlobalComplexity.IsRetainedComp
  have hT_pos : 0 < T_scale j := T_scale_pos j
  have hTr_pos : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_eq : GlobalComplexity.scaleT j = T_scale j := rfl
  have hG_eq : VerifiedReturns.heavyGraph G d = GlobalComplexity.heavyGraph G d := rfl
  constructor
  · rintro ⟨i, hr, hlt⟩
    rw [hG_eq] at hr
    rw [verified_heavyDeg_eq_global, div_lt_iff₀ hTr_pos] at hlt
    have hnat : 100 * K < GlobalComplexity.heavyDeg G d i * T_scale j := by
      exact_mod_cast hlt
    exact ⟨i, hr, hT_eq ▸ (Nat.div_lt_iff_lt_mul hT_pos).mpr hnat⟩
  · rintro ⟨i, hr, hlt⟩
    refine ⟨i, hG_eq.symm ▸ hr, ?_⟩
    rw [verified_heavyDeg_eq_global, div_lt_iff₀ hTr_pos]
    rw [hT_eq, Nat.div_lt_iff_lt_mul hT_pos] at hlt
    exact_mod_cast hlt

private lemma heavyStructure_ne_imp_isLevelStop {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : ℕ → BipOpenGraph Buyer Title} (hG : GlobalComplexity.IsShrinking G)
    (K j t : ℕ)
    (hne : VerifiedReturns.heavyStructure (G (t + 1)) (d_heavy K j)
        (100 * (K : ℝ) / (T_scale j : ℝ)) ≠
      VerifiedReturns.heavyStructure (G t) (d_heavy K j)
        (100 * (K : ℝ) / (T_scale j : ℝ))) :
    GlobalComplexity.IsLevelStop G (d_heavy K j)
      (100 * K / GlobalComplexity.scaleT j) (500 * A_budget K j) t := by
  classical
  let d := d_heavy K j
  let θ_r : ℝ := 100 * (K : ℝ) / (T_scale j : ℝ)
  let hs1 := VerifiedReturns.heavyStructure (G (t + 1)) d θ_r
  let hs0 := VerifiedReturns.heavyStructure (G t) d θ_r
  have hsub_t : (G (t + 1)).edges ⊆ (G t).edges := hG t
  by_cases h1 : hs1.heavy ≠ hs0.heavy
  · left
    have hsub_h : hs1.heavy ⊆ hs0.heavy := by
      intro l hl
      simp only [hs1, hs0, VerifiedReturns.heavyStructure, VerifiedReturns.heavyTitles,
        Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact le_trans hl (GlobalComplexity.titleDeg_le_of_subset hsub_t l)
    have hnot : ¬ hs0.heavy ⊆ hs1.heavy := fun h => h1 (Finset.Subset.antisymm hsub_h h)
    rw [Finset.not_subset] at hnot
    obtain ⟨l, hl0, hl1⟩ := hnot
    simp only [hs1, hs0, VerifiedReturns.heavyStructure, VerifiedReturns.heavyTitles,
      Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl0 hl1
    exact ⟨l, hl0, hl1⟩
  · push Not at h1
    by_cases h2 : hs1.comp ≠ hs0.comp
    · right; right; left
      have hnot_all : ∃ u v : Buyer ⊕ Title, (v ∈ hs1.comp u) ≠ (v ∈ hs0.comp u) := by
        by_contra hall
        push Not at hall
        apply h2
        funext u
        exact Set.ext fun v => eq_iff_iff.mp (hall u v)
      obtain ⟨u, v, huv⟩ := hnot_all
      have himp : (GlobalComplexity.heavyGraph (G (t + 1)) d).Reachable u v →
          (GlobalComplexity.heavyGraph (G t) d).Reachable u v :=
        fun hr => hr.mono (GlobalComplexity.heavyGraph_mono hsub_t d)
      have h0 : (GlobalComplexity.heavyGraph (G t) d).Reachable u v := by
        by_contra hn0
        have hn1 : ¬ (GlobalComplexity.heavyGraph (G (t + 1)) d).Reachable u v :=
          fun hr => hn0 (himp hr)
        apply huv
        change ((GlobalComplexity.heavyGraph (G (t + 1)) d).Reachable u v) =
          ((GlobalComplexity.heavyGraph (G t) d).Reachable u v)
        simp [hn1, hn0]
      have hn1 : ¬ (GlobalComplexity.heavyGraph (G (t + 1)) d).Reachable u v := by
        intro hr1
        apply huv
        change ((GlobalComplexity.heavyGraph (G (t + 1)) d).Reachable u v) =
          ((GlobalComplexity.heavyGraph (G t) d).Reachable u v)
        simp [hr1, h0]
      exact ⟨u, v, h0, hn1⟩
    · push Not at h2
      have h_ext : ∀ (a b : VerifiedReturns.HeavyStructure Buyer Title),
          a.heavy = b.heavy → a.comp = b.comp → a.retained = b.retained → a = b := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ e1 e2 e3
        simp only at e1 e2 e3
        subst e1 e2 e3
        rfl
      have h3 : hs1.retained ≠ hs0.retained := fun h3 => hne (h_ext hs1 hs0 h1 h2 h3)
      right; right; right; left
      have hnot_all : ∃ v : Buyer ⊕ Title, (v ∈ hs1.retained) ≠ (v ∈ hs0.retained) := by
        by_contra hall
        push Not at hall
        apply h3
        exact Set.ext fun v => eq_iff_iff.mp (hall v)
      obtain ⟨v, hv⟩ := hnot_all
      have hiff1 := isRetainedAt_iff_isRetainedComp (G (t + 1)) K j d v
      have hiff0 := isRetainedAt_iff_isRetainedComp (G t) K j d v
      have himp : GlobalComplexity.IsRetainedComp (G (t + 1)) d
            (100 * K / GlobalComplexity.scaleT j) v →
          GlobalComplexity.IsRetainedComp (G t) d
            (100 * K / GlobalComplexity.scaleT j) v := by
        intro hr1
        by_contra hn0
        exact GlobalComplexity.not_isRetainedComp_of_subset hsub_t hn0 hr1
      have h0 : GlobalComplexity.IsRetainedComp (G t) d
          (100 * K / GlobalComplexity.scaleT j) v := by
        by_contra hn0
        have hn1 : ¬ GlobalComplexity.IsRetainedComp (G (t + 1)) d
            (100 * K / GlobalComplexity.scaleT j) v := fun hr1 => hn0 (himp hr1)
        apply hv
        change VerifiedReturns.IsRetainedAt (G (t + 1)) d θ_r v =
          VerifiedReturns.IsRetainedAt (G t) d θ_r v
        rw [eq_iff_iff, hiff1, hiff0]
        tauto
      have hn1 : ¬ GlobalComplexity.IsRetainedComp (G (t + 1)) d
          (100 * K / GlobalComplexity.scaleT j) v := by
        intro hr1
        apply hv
        change VerifiedReturns.IsRetainedAt (G (t + 1)) d θ_r v =
          VerifiedReturns.IsRetainedAt (G t) d θ_r v
        rw [eq_iff_iff, hiff1, hiff0]
        tauto
      exact ⟨v, h0, hn1⟩

lemma FlatStepOrdAt_spec {K H j : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepOrdAt j st = true) :
    FlatStepBatchSet st ⊆ st.G.edges \ st.G'.edges ∧
    c_ord_trial * (d_heavy K (min j H) : ℝ) ≤ (FlatStepBatchSet st).card ∧
    (j = 1 ∨
      (j = st.j₀ ∧ (st.G.numEdges : ℝ) ≤ 500 * A_budget K (j - 1)) ∨
      ∀ e ∈ FlatStepBatchSet st,
        ¬ GlobalComplexity.IsRetainedComp st.G (GlobalComplexity.cutoffD K (j - 1))
            (100 * K / GlobalComplexity.scaleT (j - 1)) (Sum.inr e.2)) := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | ordinaryBatch _ _ _ S _ _ _ hS hcard helig =>
      simp only [FlatStepOrdAt, decide_eq_true_eq] at h
      subst h
      exact ⟨hS, hcard, helig⟩
  | _ => simp [FlatStepOrdAt] at h

lemma FlatStepPrivAt_spec {K H j : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepPrivAt j st = true) :
    FlatStepBatchSet st ⊆ st.G.edges \ st.G'.edges ∧
    (∀ e ∈ FlatStepBatchSet st, d_heavy K (min j H) ≤ st.G.titleDeg e.2) ∧
    (1 : ℝ) / 8 ≤ ∑ e ∈ FlatStepBatchSet st, st.G.edgeWeight e := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | privatePrice _ _ _ S _ _ _ hS hheavy hwt =>
      simp only [FlatStepPrivAt, decide_eq_true_eq] at h
      subst h
      exact ⟨hS, hheavy, hwt.le⟩
  | _ => simp [FlatStepPrivAt] at h

lemma FlatStepStopAt_spec {K H j : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepStopAt j st = true) :
    ((st.G'.numEdges : ℝ) ≤ 500 * A_budget K j ∧ 500 * A_budget K j < (st.G.numEdges : ℝ)) ∨
    VerifiedReturns.heavyStructure st.G' (d_heavy K j) (100 * (K : ℝ) / (T_scale j : ℝ)) ≠
      VerifiedReturns.heavyStructure st.G (d_heavy K j) (100 * (K : ℝ) / (T_scale j : ℝ)) ∨
    (∃ i : Buyer,
      (1 < GlobalComplexity.heavyDeg st.G (d_heavy K j) i ∧
        GlobalComplexity.heavyDeg st.G' (d_heavy K j) i ≤ 1) ∨
      (0 < GlobalComplexity.heavyDeg st.G (d_heavy K j) i ∧
        GlobalComplexity.heavyDeg st.G' (d_heavy K j) i = 0)) := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | localStop _ _ _ _ _ _ hev =>
      simp only [FlatStepStopAt, decide_eq_true_eq] at h
      subst h
      exact hev
  | _ => simp [FlatStepStopAt] at h

lemma FlatStepLossAt_spec {K H j : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepLossAt j st = true) :
    A_budget K H ≤ (st.G.numEdges : ℝ) - (st.G'.numEdges : ℝ) := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | cumLossStop _ _ _ _ _ _ hloss => exact hloss
  | _ => simp [FlatStepLossAt] at h

lemma FlatStepIsCert_spec {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepIsCert st = true) :
    certPotential K st.G' ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * certPotential K st.G := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | certDrop _ _ _ _ _ _ hdrop => exact hdrop
  | _ => simp [FlatStepIsCert] at h

lemma FlatStepIsHalf_spec {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepIsHalf st = true) :
    ∃ l : Title, 1 ≤ st.G.titleDeg l ∧ 2 * st.G'.titleDeg l ≤ st.G.titleDeg l := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | sparseHalving _ _ l _ hpos hhalf => exact ⟨l, hpos, hhalf⟩
  | _ => simp [FlatStepIsHalf] at h

lemma FlatStepIsBig_spec {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepIsBig st = true) :
    (st.G.numEdges : ℝ) ≤ 500 * A_budget K H ∧
    c_sp_trial * (m_stock K H : ℝ) ≤ (st.G.numEdges : ℝ) - (st.G'.numEdges : ℝ) := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | sparseLargeBatch _ _ S hsubS hS he0 hlarge =>
      refine ⟨he0, ?_⟩
      have hcard_sdiff : S.card + G'.edges.card ≤ G.edges.card := by
        have hdisj : Disjoint S G'.edges :=
          Finset.disjoint_left.mpr fun x hxS hxG' => (Finset.mem_sdiff.mp (hS hxS)).2 hxG'
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset
          (fun x hx => (Finset.mem_sdiff.mp (hS hx)).1) hsubS)
      have hdiff_r : (S.card : ℝ) ≤ (G.numEdges : ℝ) - (G'.numEdges : ℝ) := by
        unfold BipOpenGraph.numEdges
        have : ((S.card + G'.edges.card : ℕ) : ℝ) ≤ (G.edges.card : ℝ) :=
          Nat.cast_le.mpr hcard_sdiff
        push_cast at this
        linarith
      exact hlarge.trans hdiff_r
  | _ => simp [FlatStepIsBig] at h

lemma FlatStepIsSmall_spec {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {st : FlatProgressStep K H Buyer Title}
    (h : FlatStepIsSmall st = true) :
    1 ≤ (st.G.numEdges : ℝ) ∧
    (st.G'.numEdges : ℝ) ≤ (1 - c_sp_trial / (K : ℝ)) * (st.G.numEdges : ℝ) := by
  rcases st with ⟨j₀, j', G, G', ev⟩
  cases ev with
  | sparseSmallBatch _ _ _ _ _ _ h1 hcon => exact ⟨Nat.one_le_cast.mpr h1, hcon⟩
  | _ => simp [FlatStepIsSmall] at h

lemma FlatStep_charge_eq_sum {K H : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (Cw : ℝ) (st : FlatProgressStep K H Buyer Title) :
    st.charge Cw =
      (∑ j ∈ Finset.Icc 1 (H + 1),
        ((if FlatStepOrdAt j st = true then (1 : ℝ) else 0) +
         (if FlatStepPrivAt j st = true then (1 : ℝ) else 0) +
         (if FlatStepStopAt j st = true then (1 : ℝ) else 0) +
         (if FlatStepLossAt j st = true then (1 : ℝ) else 0)) *
          GlobalComplexity.trialW Cw K j) +
      ((if FlatStepIsCert st = true then (1 : ℝ) else 0) +
       (if st.isDivOrComp = true then (1 : ℝ) else 0)) *
        GlobalComplexity.trialW Cw K 1 +
      ((if FlatStepIsHalf st = true then (1 : ℝ) else 0) +
       (if FlatStepIsBig st = true then (1 : ℝ) else 0) +
       (if FlatStepIsSmall st = true then (1 : ℝ) else 0)) *
        GlobalComplexity.trialW Cw K (H + 1) := by
  rcases st with ⟨j₀_st, j_st, G_st, G'_st, ev⟩
  cases ev with
  | divOrComp _ =>
      rw [Finset.sum_eq_zero fun j _ => by
        simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt]]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | ordinaryBatch _ _ _ _ hj1 hjH1 _ _ _ _ =>
      rw [Finset.sum_eq_single j_st
        (fun j _ hne => by
          have hne' : j_st ≠ j := Ne.symm hne
          simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt, hne'])
        (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hj1, hjH1⟩) hnot)]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | certDrop _ _ _ _ _ _ _ =>
      rw [Finset.sum_eq_zero fun j _ => by
        simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt]]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | privatePrice _ _ _ _ hj1 hjH1 _ _ _ _ =>
      rw [Finset.sum_eq_single j_st
        (fun j _ hne => by
          have hne' : j_st ≠ j := Ne.symm hne
          simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt, hne'])
        (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hj1, hjH1⟩) hnot)]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | localStop _ _ _ hj1 hjH _ _ =>
      rw [Finset.sum_eq_single j_st
        (fun j _ hne => by
          have hne' : j_st ≠ j := Ne.symm hne
          simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt, hne'])
        (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) hnot)]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | cumLossStop _ _ _ hj1 hjH _ _ =>
      rw [Finset.sum_eq_single j_st
        (fun j _ hne => by
          have hne' : j_st ≠ j := Ne.symm hne
          simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt, hne'])
        (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) hnot)]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | sparseHalving _ _ _ _ _ _ =>
      rw [Finset.sum_eq_zero fun j _ => by
        simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt]]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | sparseLargeBatch _ _ _ _ _ _ _ =>
      rw [Finset.sum_eq_zero fun j _ => by
        simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt]]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]
  | sparseSmallBatch _ _ _ _ _ _ _ _ =>
      rw [Finset.sum_eq_zero fun j _ => by
        simp [FlatStepOrdAt, FlatStepPrivAt, FlatStepStopAt, FlatStepLossAt]]
      simp [FlatProgressStep.charge, FlatProgressStep.isDivOrComp,
        FlatStepIsCert, FlatStepIsHalf, FlatStepIsBig, FlatStepIsSmall]

end TK

/-- **Master Phase-Ledger Aggregation Theorem (Sections 3.4 & 3.5)**:
Any contiguous sequence `steps` of flattened `TrialProgressTree` leaf events along a phase of
size `K ≥ K_0_trial` (`|Buyer| = |Title| = K`, ending at a graph `G_end` with a perfect matching
and containing at most `K` divisions/completion) aggregates directly into a verified
`L : GlobalComplexity.PhaseLedger c_ord_trial C_Phi_trial c_sp_trial K` whose `L.charge Cw`
equals (and bounds) the total `FlatProgressStep.charge Cw` across the entire phase! -/
theorem exists_phaseLedger_of_flatSteps {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK0 : TK.K_0_trial ≤ K)
    (hB : Fintype.card Buyer = K) (hT : Fintype.card Title = K)
    {G_start G_end : BipOpenGraph Buyer Title}
    (hM_end : G_end.perfectMatchings.Nonempty)
    (steps : List (FlatProgressStep K (H_levels K) Buyer Title))
    (hchain : IsFlatStepChain steps G_start G_end)
    (hdiv : (steps.filter fun st => st.isDivOrComp).length ≤ K) :
    ∃ L : GlobalComplexity.PhaseLedger
        TK.c_ord_trial TK.C_Phi_trial TK.c_sp_trial K,
      ∀ Cw : ℝ, (steps.map (FlatProgressStep.charge Cw)).sum = L.charge Cw := by
  classical
  have hK2 : 2 ≤ K := le_trans TK.two_le_K_0_trial hK0
  have hK1 : 1 ≤ K := by omega
  have hTH : GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K :=
    scaleT_levelsH_le_of_K_0_trial hK0
  let H := H_levels K
  have hH_eq : GlobalComplexity.levelsH K = H := rfl
  let M := steps.length
  let G : ℕ → BipOpenGraph Buyer Title := TK.chainGraph G_end steps
  have hG : GlobalComplexity.IsShrinking G := TK.chainGraph_isShrinking hchain
  have hG_step : ∀ (t : ℕ) (ht : t < M),
      G t = (steps[t]).G ∧ G (t + 1) = (steps[t]).G' :=
    TK.chainGraph_step steps hchain
  have hGM : G M = G_end := by simp [G, TK.chainGraph, M]
  let S_ord : ℕ → Finset ℕ := fun j =>
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepOrdAt j (steps[t]) = true else False
  let S_priv : ℕ → Finset ℕ := fun j =>
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepPrivAt j (steps[t]) = true else False
  let S_stop : ℕ → Finset ℕ := fun j =>
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepStopAt j (steps[t]) = true else False
  let S_loss : ℕ → Finset ℕ := fun j =>
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepLossAt j (steps[t]) = true else False
  let S_cert : Finset ℕ :=
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepIsCert (steps[t]) = true else False
  let S_div : Finset ℕ :=
    (Finset.range M).filter fun t =>
      if h : t < M then (steps[t]).isDivOrComp = true else False
  let S_half : Finset ℕ :=
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepIsHalf (steps[t]) = true else False
  let S_big : Finset ℕ :=
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepIsBig (steps[t]) = true else False
  let S_small : Finset ℕ :=
    (Finset.range M).filter fun t =>
      if h : t < M then TK.FlatStepIsSmall (steps[t]) = true else False
  let B_fn : ℕ → Finset (Buyer × Title) := fun t =>
    if h : t < M then TK.FlatStepBatchSet (steps[t]) else ∅
  -- 1. Ordinary batches bound per level `1 ≤ j ≤ H + 1`
  have hord_le : ∀ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      ((S_ord j).card : ℝ) ≤ GlobalComplexity.ordCountConst TK.c_ord_trial * K := by
    intro j hj
    rw [hH_eq, Finset.mem_Icc] at hj
    have hH1 : 1 ≤ H := one_le_H_levels K
    have hmin_H : min j H ≤ H := min_le_right j H
    have hT_min_le_K : GlobalComplexity.scaleT (min j H) ≤ K :=
      le_trans (T_scale_mono hmin_H) hTH
    by_cases hj_one : j = 1
    · subst hj_one
      have hmin1 : min 1 H = 1 := Nat.min_eq_left hH1
      have hD1 : (K : ℝ) / (2 * (GlobalComplexity.scaleT 1 : ℝ)) ≤
          (d_heavy K (min 1 H) : ℝ) := by
        rw [hmin1]
        exact GlobalComplexity.half_le_cutoffD (hmin1 ▸ hT_min_le_K)
      refine GlobalComplexity.ordinary_batches_count_le_level_one hG hK1 hB hT
        TK.c_ord_trial_pos hD1 (S_ord 1) B_fn ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_range] at ht
        rcases ht with ⟨htM, hcond⟩
        simp only [htM, ↓reduceDIte] at hcond
        obtain ⟨hGt, hGt1⟩ := hG_step t htM
        rw [hGt, hGt1]; simp only [B_fn, htM, ↓reduceDIte]
        exact (TK.FlatStepOrdAt_spec hcond).1
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_range] at ht
        rcases ht with ⟨htM, hcond⟩
        simp only [htM, ↓reduceDIte] at hcond
        simp only [B_fn, htM, ↓reduceDIte]
        exact (TK.FlatStepOrdAt_spec hcond).2.1
    · have hj2 : 2 ≤ j := by omega
      let p := j - 1
      have hDj : (K : ℝ) / (2 * 128 ^ 5 * (GlobalComplexity.scaleT p : ℝ)) ≤
          (d_heavy K (min j H) : ℝ) := by
        by_cases hj_le_H : j ≤ H
        · rw [Nat.min_eq_left hj_le_H]
          exact GlobalComplexity.cutoffD_ge_level (by omega)
            (le_trans (T_scale_mono hj_le_H) hTH)
        · have hj_eq : j = H + 1 := by omega
          have hp_eq : p = H := by omega
          rw [hj_eq, hp_eq, Nat.min_eq_right (by omega)]
          exact GlobalComplexity.cutoffD_ge_bottom hTH
      by_cases hex_F : ∃ t : ℕ, ((G t).numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K p
      · let t0 := Nat.find hex_F
        have ht0 : ((G t0).numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K p :=
          Nat.find_spec hex_F
        refine GlobalComplexity.ordinary_batches_count_le hG hK1 hB hT
          TK.c_ord_trial_pos hDj (G t0).edges ht0 (S_ord j) B_fn ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htM, hcond⟩
          simp only [htM, ↓reduceDIte] at hcond
          obtain ⟨hGt, hGt1⟩ := hG_step t htM
          rw [hGt, hGt1]; simp only [B_fn, htM, ↓reduceDIte]
          exact (TK.FlatStepOrdAt_spec hcond).1
        · intro t ht e he
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htM, hcond⟩
          simp only [htM, ↓reduceDIte] at hcond
          obtain ⟨hGt, _⟩ := hG_step t htM
          simp only [B_fn, htM, ↓reduceDIte] at he
          obtain ⟨hS, _, helig⟩ := TK.FlatStepOrdAt_spec hcond
          rcases helig with rfl | ⟨_, hnum⟩ | hpub
          · exact absurd rfl hj_one
          · left
            have hnum' : ((G t).numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K p := by
              rw [hGt]; exact hnum
            have hle_t : t0 ≤ t := Nat.find_min' hex_F hnum'
            have he_Gt : e ∈ (G t).edges := by
              rw [hGt]; exact (Finset.mem_sdiff.mp (hS he)).1
            exact hG.edges_subset hle_t he_Gt
          · right
            refine ⟨t, le_rfl, ?_⟩
            rw [hGt]
            exact hpub e he
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htM, hcond⟩
          simp only [htM, ↓reduceDIte] at hcond
          simp only [B_fn, htM, ↓reduceDIte]
          exact (TK.FlatStepOrdAt_spec hcond).2.1
      · refine GlobalComplexity.ordinary_batches_count_le hG hK1 hB hT
          TK.c_ord_trial_pos hDj ∅
          (by simp only [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (by norm_num) (A_budget_nonneg K p))
          (S_ord j) B_fn ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htM, hcond⟩
          simp only [htM, ↓reduceDIte] at hcond
          obtain ⟨hGt, hGt1⟩ := hG_step t htM
          rw [hGt, hGt1]; simp only [B_fn, htM, ↓reduceDIte]
          exact (TK.FlatStepOrdAt_spec hcond).1
        · intro t ht e he
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htM, hcond⟩
          simp only [htM, ↓reduceDIte] at hcond
          obtain ⟨hGt, _⟩ := hG_step t htM
          simp only [B_fn, htM, ↓reduceDIte] at he
          obtain ⟨_, _, helig⟩ := TK.FlatStepOrdAt_spec hcond
          rcases helig with rfl | ⟨_, hnum⟩ | hpub
          · exact absurd rfl hj_one
          · exfalso
            exact hex_F ⟨t, hGt ▸ hnum⟩
          · right
            refine ⟨t, le_rfl, ?_⟩
            rw [hGt]
            exact hpub e he
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htM, hcond⟩
          simp only [htM, ↓reduceDIte] at hcond
          simp only [B_fn, htM, ↓reduceDIte]
          exact (TK.FlatStepOrdAt_spec hcond).2.1
  -- 2. Private-price batches bound per level `1 ≤ j ≤ H + 1`
  have hpriv_le : ∀ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      ((S_priv j).card : ℝ) ≤ 200 * K * (1 + (j : ℝ)) := by
    intro j hj
    rw [hH_eq, Finset.mem_Icc] at hj
    let d := d_heavy K (min j H)
    have hmin_H : min j H ≤ H := min_le_right j H
    have hT_min_le_K : T_scale (min j H) ≤ K := le_trans (T_scale_mono hmin_H) hTH
    have hd1 : 1 ≤ d := (Nat.one_le_div_iff (T_scale_pos _)).mpr hT_min_le_K
    have hdK : d ≤ K := Nat.div_le_self K _
    have hdj : (K : ℝ) / (2 * (GlobalComplexity.scaleT j : ℝ)) ≤ (d : ℝ) := by
      have h1 : (K : ℝ) / (2 * (GlobalComplexity.scaleT j : ℝ)) ≤
          (K : ℝ) / (2 * (GlobalComplexity.scaleT (min j H) : ℝ)) := by
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg K) ?_ ?_
        · have : (0 : ℝ) < (GlobalComplexity.scaleT (min j H) : ℝ) :=
            Nat.cast_pos.mpr (T_scale_pos _)
          positivity
        · have : T_scale (min j H) ≤ T_scale j := T_scale_mono (min_le_left j H)
          have : (GlobalComplexity.scaleT (min j H) : ℝ) ≤ (GlobalComplexity.scaleT j : ℝ) :=
            Nat.cast_le.mpr this
          linarith
      exact h1.trans (GlobalComplexity.half_le_cutoffD hT_min_le_K)
    let m := (S_priv j).card
    let emb := (S_priv j).orderEmbOfFin rfl
    let τ : ℕ → ℕ := fun k => if hk : k < m then emb ⟨k, hk⟩ else M + k
    have hτ : StrictMono τ := by
      intro a b hab
      dsimp [τ]
      split_ifs with ha hb hb
      · exact emb.strictMono (Fin.mk_lt_mk.mpr hab)
      · have hmem_a : emb ⟨a, ha⟩ ∈ S_priv j := Finset.orderEmbOfFin_mem (S_priv j) rfl ⟨a, ha⟩
        have hltM : emb ⟨a, ha⟩ < M :=
          Finset.mem_range.mp (Finset.mem_of_subset (Finset.filter_subset _ _) hmem_a)
        omega
      · omega
      · omega
    refine GlobalComplexity.private_payment_count_le_level hG hd1 hdK hB hT hdj τ hτ
      (fun k => B_fn (τ k)) ?_ ?_ ?_
    · intro k hk
      have hmem : τ k ∈ S_priv j := by
        simp only [τ, m, hk, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem (S_priv j) rfl ⟨k, hk⟩
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with ⟨htM, hcond⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step (τ k) htM
      rw [hGt, hGt1]; simp only [B_fn, htM, ↓reduceDIte]
      exact (TK.FlatStepPrivAt_spec hcond).1
    · intro k hk e he
      have hmem : τ k ∈ S_priv j := by
        simp only [τ, m, hk, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem (S_priv j) rfl ⟨k, hk⟩
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with ⟨htM, hcond⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, _⟩ := hG_step (τ k) htM
      rw [hGt]; simp only [B_fn, htM, ↓reduceDIte] at he
      exact (TK.FlatStepPrivAt_spec hcond).2.1 e he
    · intro k hk
      have hmem : τ k ∈ S_priv j := by
        simp only [τ, m, hk, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem (S_priv j) rfl ⟨k, hk⟩
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with ⟨htM, hcond⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, _⟩ := hG_step (τ k) htM
      rw [hGt]; simp only [B_fn, htM, ↓reduceDIte]
      exact (TK.FlatStepPrivAt_spec hcond).2.2
  -- 3. Local stops bound per level `1 ≤ j ≤ H + 1`
  have hstop_le : ∀ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      ((S_stop j).card : ℝ) ≤ 6 * K := by
    intro j _
    have hsub_stop : S_stop j ⊆ (Finset.range M).filter
        (GlobalComplexity.IsLevelStop G (d_heavy K j)
          (100 * K / GlobalComplexity.scaleT j) (500 * A_budget K j)) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with ⟨htM, hcond⟩
      refine ⟨htM, ?_⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step t htM
      rcases TK.FlatStepStopAt_spec hcond with ⟨hc1, hc2⟩ | hstr | hdeg
      · right; right; right; right
        rw [hGt, hGt1]; exact ⟨hc2, hc1⟩
      · refine TK.heavyStructure_ne_imp_isLevelStop hG K j t ?_
        rwa [hGt, hGt1]
      · right; left
        rwa [hGt, hGt1]
    have hcard := le_trans (Finset.card_le_card hsub_stop)
      (GlobalComplexity.level_stops_card_le hG hK1 hB hT (d_heavy K j)
        (100 * K / GlobalComplexity.scaleT j) (500 * A_budget K j) M)
    exact_mod_cast hcard
  -- 4. Cumulative-loss stops bound per level `1 ≤ j ≤ H + 1`
  have hloss_le : ∀ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      ((S_loss j).card : ℝ) ≤ GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := by
    intro j _
    let e_fn : ℕ → ℝ := fun t => ((G t).numEdges : ℝ)
    have he_mono : ∀ t, e_fn (t + 1) ≤ e_fn t := fun t =>
      Nat.cast_le.mpr (Finset.card_le_card (hG t))
    have he_nn : ∀ t, 0 ≤ e_fn t := fun t => Nat.cast_nonneg _
    have he0 : e_fn 0 ≤ (K : ℝ) ^ 2 := by
      have h1 : (G 0).numEdges ≤ K ^ 2 := by
        calc (G 0).edges.card ≤ Fintype.card (Buyer × Title) := Finset.card_le_univ _
          _ = K ^ 2 := by rw [Fintype.card_prod, hB, hT, sq]
      have h2 : ((G 0).numEdges : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      simpa [e_fn] using h2
    let m := (S_loss j).card
    let emb := (S_loss j).orderEmbOfFin rfl
    let a : ℕ → ℕ := fun k => if hk : k < m then emb ⟨k, hk⟩ else M
    let b : ℕ → ℕ := fun k => if hk : k < m then emb ⟨k, hk⟩ + 1 else M
    have hab : ∀ k < m, a k ≤ b k := fun k hk => by simp [a, b, hk]
    have hba : ∀ k, k + 1 < m → b k ≤ a (k + 1) := fun k hk => by
      have hk0 : k < m := by omega
      simp only [a, b, hk0, hk, ↓reduceDIte]
      exact Nat.succ_le_of_lt (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hloss_step : ∀ k < m,
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤ e_fn (a k) - e_fn (b k) := by
      intro k hk
      simp only [a, b, hk, ↓reduceDIte, e_fn]
      have hmem : emb ⟨k, hk⟩ ∈ S_loss j := Finset.orderEmbOfFin_mem (S_loss j) rfl ⟨k, hk⟩
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with ⟨htM, hcond⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step (emb ⟨k, hk⟩) htM
      rw [hGt, hGt1]
      exact TK.FlatStepLossAt_spec hcond
    exact GlobalComplexity.cumulative_loss_stops_le he_mono he_nn hK1 he0 hab hba hloss_step
  -- 5. Certificate drops bound
  have hcert_le : (S_cert.card : ℝ) ≤ 4 * TK.C_Phi_trial * K := by
    let Φ : ℕ → ℝ := fun t => certPotential K (G t)
    have hΦ_mono : ∀ t < M, Φ (t + 1) ≤ Φ t := fun t _ =>
      TK.certPotential_mono_of_subset K (hG t)
    have hΦ_low : 1 ≤ Φ M := by
      dsimp [Φ]; rw [hGM]; exact one_le_certPotential hK1 G_end hM_end
    have hΦ_start : Φ 0 ≤ (2 * (K : ℝ)) ^ (TK.C_Phi_trial * (K : ℝ)) :=
      TK.certPotential_le_two_mul_K_rpow hK1 (G 0) hB.le hT.le
    have hsub_cert : S_cert ⊆ (Finset.range M).filter
        (fun t => Φ (t + 1) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * Φ t) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with ⟨htM, hcond⟩
      refine ⟨htM, ?_⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step t htM
      dsimp [Φ]; rw [hGt, hGt1]
      exact TK.FlatStepIsCert_spec hcond
    have h1 : (S_cert.card : ℝ) ≤
        (((Finset.range M).filter
          (fun t => Φ (t + 1) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * Φ t)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_cert)
    exact h1.trans (GlobalComplexity.certificate_drops_card_le hK2
      TK.C_Phi_trial_pos.le hΦ_mono hΦ_low hΦ_start)
  -- 6. Divisions & completion bound
  have hdiv_le : (S_div.card : ℝ) ≤ K := by
    have hcard_eq : S_div.card ≤ (steps.filter fun st => st.isDivOrComp).length := by
      have hinj : ∀ t ∈ S_div, t < steps.length := fun t ht =>
        Finset.mem_range.mp (Finset.mem_of_subset (Finset.filter_subset _ _) ht)
      have hsub_fin : S_div.image (fun t => if h : t < M then some (⟨t, h⟩ : Fin M) else none) ⊆
          (Finset.univ.filter fun i : Fin M => (steps[i]).isDivOrComp = true).image some := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at ht
        rcases ht with ⟨htM, hcond⟩
        simp only [htM, ↓reduceDIte] at hcond ⊢
        exact Finset.mem_image_of_mem some (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
      have hc1 : S_div.card =
          (S_div.image (fun t => if h : t < M then some (⟨t, h⟩ : Fin M) else none)).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro a ha b hb hab
        have haM : a < M := hinj a ha
        have hbM : b < M := hinj b hb
        simp only [haM, hbM, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hab
        exact hab
      have hc2 : ((Finset.univ.filter fun i : Fin M => (steps[i]).isDivOrComp = true).image some).card =
          (Finset.univ.filter fun i : Fin M => (steps[i]).isDivOrComp = true).card :=
        Finset.card_image_of_injective _ (Option.some_injective (Fin M))
      have hc3_gen : ∀ (l : List (FlatProgressStep K (H_levels K) Buyer Title)),
          (Finset.univ.filter fun i : Fin l.length => (l[i.1]).isDivOrComp = true).card =
            (l.filter fun st => st.isDivOrComp).length := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.length_cons]
            rw [Fin.card_filter_univ_succ', List.filter_cons]
            cases h : hd.isDivOrComp
            · simp only [Fin.val_zero, List.getElem_cons_zero, h, Bool.false_eq_true, ↓reduceIte,
                Fin.val_succ, List.getElem_cons_succ, zero_add, ih]
            · simp only [Fin.val_zero, List.getElem_cons_zero, h, ↓reduceIte,
                Fin.val_succ, List.getElem_cons_succ, List.length_cons, ih]
              omega
      have hc3 : (Finset.univ.filter fun i : Fin M => (steps[i]).isDivOrComp = true).card =
          (steps.filter fun st => st.isDivOrComp).length := hc3_gen steps
      calc S_div.card ≤ ((Finset.univ.filter fun i : Fin M => (steps[i]).isDivOrComp = true).image some).card :=
            hc1 ▸ Finset.card_le_card hsub_fin
        _ = (steps.filter fun st => st.isDivOrComp).length := hc2.trans hc3
    exact_mod_cast le_trans hcard_eq hdiv
  -- 7. Sparse degree halvings bound
  have hhalf_le : (S_half.card : ℝ) ≤ K * (((Nat.log 2 K : ℕ) : ℝ) + 1) := by
    have hsub_half : S_half ⊆ Finset.univ.biUnion fun l : Title =>
        (Finset.range M).filter (fun t => 1 ≤ (G t).titleDeg l ∧
          2 * (G (t + 1)).titleDeg l ≤ (G t).titleDeg l) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨htM, hcond⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step t htM
      obtain ⟨l, hpos, hhalf⟩ := TK.FlatStepIsHalf_spec hcond
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htM, hGt ▸ hpos, by rwa [hGt, hGt1]⟩⟩
    have h1 : S_half.card ≤ ∑ l : Title, ((Finset.range M).filter (fun t =>
        1 ≤ (G t).titleDeg l ∧ 2 * (G (t + 1)).titleDeg l ≤ (G t).titleDeg l)).card :=
      le_trans (Finset.card_le_card hsub_half) Finset.card_biUnion_le
    have h2 := le_trans h1 (GlobalComplexity.title_halvings_total_le hG hB hT M)
    exact_mod_cast h2
  -- 8. Sparse large batches bound
  have hbig_le : (S_big.card : ℝ) ≤ 500 * K / TK.c_sp_trial := by
    let e_cap : ℕ → ℝ := fun t => min ((G t).numEdges : ℝ) (500 * A_budget K H)
    have hcap_mono : ∀ t, e_cap (t + 1) ≤ e_cap t := fun t =>
      min_le_min_right _ (Nat.cast_le.mpr (Finset.card_le_card (hG t)))
    have hcap_nn : ∀ t, 0 ≤ e_cap t := fun t =>
      le_min (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (A_budget_nonneg K H))
    have hcap0 : e_cap 0 ≤ 500 * GlobalComplexity.budgetA K H := min_le_right _ _
    have hsub_big : S_big ⊆ (Finset.range M).filter
        (fun t => TK.c_sp_trial * (GlobalComplexity.stockM K H : ℝ) ≤
          e_cap t - e_cap (t + 1)) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with ⟨htM, hcond⟩
      refine ⟨htM, ?_⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step t htM
      obtain ⟨he0, hdiff⟩ := TK.FlatStepIsBig_spec hcond
      have he1 : ((G (t + 1)).numEdges : ℝ) ≤ 500 * A_budget K H :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card (hG t))) (hGt ▸ he0)
      have hcap_t : e_cap t = ((G t).numEdges : ℝ) := min_eq_left (hGt ▸ he0)
      have hcap_t1 : e_cap (t + 1) = ((G (t + 1)).numEdges : ℝ) := min_eq_left he1
      rw [hcap_t, hcap_t1, hGt, hGt1]
      exact hdiff
    have h1 : (S_big.card : ℝ) ≤ (((Finset.range M).filter
        (fun t => TK.c_sp_trial * (GlobalComplexity.stockM K H : ℝ) ≤
          e_cap t - e_cap (t + 1))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_big)
    exact h1.trans (GlobalComplexity.sparse_large_batches_card_le hcap_mono hcap_nn hK1
      TK.c_sp_trial_pos hcap0 M)
  -- 9. Sparse small batches bound
  have hsmall_le : (S_small.card : ℝ) ≤
      1 + 2 * K * Real.log (2 * (K : ℝ)) / TK.c_sp_trial := by
    let e_fn : ℕ → ℝ := fun t => ((G t).numEdges : ℝ)
    have he_mono : ∀ t, e_fn (t + 1) ≤ e_fn t := fun t =>
      Nat.cast_le.mpr (Finset.card_le_card (hG t))
    have he0 : e_fn 0 ≤ (K : ℝ) ^ 2 := by
      have h1 : (G 0).numEdges ≤ K ^ 2 := by
        calc (G 0).edges.card ≤ Fintype.card (Buyer × Title) := Finset.card_le_univ _
          _ = K ^ 2 := by rw [Fintype.card_prod, hB, hT, sq]
      have h2 : ((G 0).numEdges : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      simpa [e_fn] using h2
    have hsub_sm : S_small ⊆ (Finset.range M).filter
        (fun t => 1 ≤ e_fn t ∧
          e_fn (t + 1) ≤ (1 - TK.c_sp_trial / K) * e_fn t) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with ⟨htM, hcond⟩
      refine ⟨htM, ?_⟩
      simp only [htM, ↓reduceDIte] at hcond
      obtain ⟨hGt, hGt1⟩ := hG_step t htM
      dsimp [e_fn]; rw [hGt, hGt1]
      exact TK.FlatStepIsSmall_spec hcond
    have h1 : (S_small.card : ℝ) ≤ (((Finset.range M).filter
        (fun t => 1 ≤ e_fn t ∧
          e_fn (t + 1) ≤ (1 - TK.c_sp_trial / K) * e_fn t)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_sm)
    exact h1.trans (GlobalComplexity.sparse_small_batches_card_le he_mono hK2
      TK.c_sp_trial_pos (by unfold TK.c_sp_trial; norm_num) he0 M)
  -- Assemble the PhaseLedger and prove exact charge identity!
  refine ⟨{
    ord := fun j => ((S_ord j).card : ℝ)
    priv := fun j => ((S_priv j).card : ℝ)
    stop := fun j => ((S_stop j).card : ℝ)
    loss := fun j => ((S_loss j).card : ℝ)
    cert := (S_cert.card : ℝ)
    div := (S_div.card : ℝ)
    half := (S_half.card : ℝ)
    big := (S_big.card : ℝ)
    small := (S_small.card : ℝ)
    ord_le := hord_le
    priv_le := hpriv_le
    stop_le := hstop_le
    loss_le := hloss_le
    cert_le := hcert_le
    div_le := hdiv_le
    half_le := hhalf_le
    big_le := hbig_le
    small_le := hsmall_le
  }, fun Cw => ?_⟩
  unfold GlobalComplexity.PhaseLedger.charge
  dsimp only
  have hlist_sum : (steps.map (FlatProgressStep.charge Cw)).sum =
      ∑ t ∈ Finset.range M,
        (if ht : t < M then (steps[t]).charge Cw else 0) := by
    clear * -
    induction steps with
    | nil => simp [M]
    | cons hd tl ih =>
        simp only [M, List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
          Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
        rw [add_comm (hd.charge Cw)]
        congr 1
        rw [ih]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht1 : t < tl.length := Finset.mem_range.mp ht
        have ht2 : t + 1 < tl.length + 1 := Nat.succ_lt_succ ht1
        simp only [ht1, ht2, ↓reduceDIte, List.getElem_cons_succ]
  rw [hlist_sum, hH_eq]
  have hcard_boole : ∀ (S : Finset ℕ), S ⊆ Finset.range M →
      (S.card : ℝ) = ∑ t ∈ Finset.range M, (if t ∈ S then (1 : ℝ) else 0) := by
    intro S hS
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [hcard_boole S_cert (Finset.filter_subset _ _),
      hcard_boole S_div (Finset.filter_subset _ _),
      hcard_boole S_half (Finset.filter_subset _ _),
      hcard_boole S_big (Finset.filter_subset _ _),
      hcard_boole S_small (Finset.filter_subset _ _)]
  have hsum_j : ∑ j ∈ Finset.Icc 1 (H + 1),
      (((S_ord j).card : ℝ) + ((S_priv j).card : ℝ) +
        ((S_stop j).card : ℝ) + ((S_loss j).card : ℝ)) * GlobalComplexity.trialW Cw K j =
      ∑ t ∈ Finset.range M, ∑ j ∈ Finset.Icc 1 (H + 1),
        ((if t ∈ S_ord j then (1 : ℝ) else 0) +
         (if t ∈ S_priv j then (1 : ℝ) else 0) +
         (if t ∈ S_stop j then (1 : ℝ) else 0) +
         (if t ∈ S_loss j then (1 : ℝ) else 0)) * GlobalComplexity.trialW Cw K j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcard_boole (S_ord j) (Finset.filter_subset _ _),
        hcard_boole (S_priv j) (Finset.filter_subset _ _),
        hcard_boole (S_stop j) (Finset.filter_subset _ _),
        hcard_boole (S_loss j) (Finset.filter_subset _ _),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.sum_mul]
  have hcert_div_sum :
      ((∑ t ∈ Finset.range M, if t ∈ S_cert then (1 : ℝ) else 0) +
       (∑ t ∈ Finset.range M, if t ∈ S_div then (1 : ℝ) else 0)) *
        GlobalComplexity.trialW Cw K 1 =
      ∑ t ∈ Finset.range M,
        ((if t ∈ S_cert then (1 : ℝ) else 0) + (if t ∈ S_div then (1 : ℝ) else 0)) *
          GlobalComplexity.trialW Cw K 1 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
  have hsparse_sum :
      ((∑ t ∈ Finset.range M, if t ∈ S_half then (1 : ℝ) else 0) +
       (∑ t ∈ Finset.range M, if t ∈ S_big then (1 : ℝ) else 0) +
       (∑ t ∈ Finset.range M, if t ∈ S_small then (1 : ℝ) else 0)) *
        GlobalComplexity.trialW Cw K (H + 1) =
      ∑ t ∈ Finset.range M,
        ((if t ∈ S_half then (1 : ℝ) else 0) + (if t ∈ S_big then (1 : ℝ) else 0) +
         (if t ∈ S_small then (1 : ℝ) else 0)) *
          GlobalComplexity.trialW Cw K (H + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsum_j, hcert_div_sum, hsparse_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htM : t < M := Finset.mem_range.mp ht
  simp only [htM, ↓reduceDIte, S_ord, S_priv, S_stop, S_loss, S_cert, S_div, S_half, S_big,
    S_small, Finset.mem_filter, ht, true_and]
  exact TK.FlatStep_charge_eq_sum Cw (steps[t])

/-! ## Part 9A: Internal `CakeSlot` & `WeightedSlot` Calculus, Recut/Settlement/Payment, & Memoized Stock -/

namespace TK

/-! ### 1. `List CakeSlot` Calculus & Sub-Slot Splitting -/

/-- Point-set union `⋃ S ∈ L, S.toSet` of a list of `CakeSlot`s. -/
def slotListSet (L : List CakeSlot) : Set ℝ :=
  ⋃ S ∈ L, S.toSet

@[simp]
lemma slotListSet_nil : slotListSet [] = ∅ := by
  simp [slotListSet]

@[simp]
lemma slotListSet_singleton (S : CakeSlot) : slotListSet [S] = S.toSet := by
  simp [slotListSet]

lemma slotListSet_cons (S : CakeSlot) (rest : List CakeSlot) :
    slotListSet (S :: rest) = S.toSet ∪ slotListSet rest := by
  ext x; simp [slotListSet]

lemma slotListSet_append (L₁ L₂ : List CakeSlot) :
    slotListSet (L₁ ++ L₂) = slotListSet L₁ ∪ slotListSet L₂ := by
  induction L₁ with
  | nil => simp
  | cons S rest ih =>
      rw [List.cons_append, slotListSet_cons, slotListSet_cons, ih, Set.union_assoc]

lemma measurableSet_slotListSet (L : List CakeSlot) :
    MeasurableSet (slotListSet L) := by
  induction L with
  | nil => simp
  | cons S rest ih =>
      rw [slotListSet_cons]
      exact S.measurableSet.union ih

lemma slotListSet_subset_Ioc (L : List CakeSlot) :
    slotListSet L ⊆ Set.Ioc 0 1 := by
  induction L with
  | nil => simp
  | cons S rest ih =>
      rw [slotListSet_cons]
      refine Set.union_subset ?_ ih
      intro x hx
      exact ⟨lt_of_le_of_lt S.hLeft hx.1, hx.2.trans S.hRight⟩

lemma isCakeBundle_slotListSet (L : List CakeSlot) :
    IsCakeBundle (slotListSet L) := by
  refine ⟨L.map CakeSlot.toSet, fun I hI => ?_, ?_⟩
  · rcases List.mem_map.mp hI with ⟨S, _, rfl⟩
    exact LastScale.isCakeInterval_Ioc S.hLeft S.hRight
  · ext x
    simp [slotListSet]

lemma val_slotListSet_eq_sum (v : CakeValuation) :
    ∀ (L : List CakeSlot),
      L.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
      v.val (slotListSet L) = (L.map fun S => v.val S.toSet).sum
  | [], _ => by simp
  | S :: rest, hpw => by
      obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
      have hdisj : Disjoint S.toSet (slotListSet rest) := by
        rw [Set.disjoint_left]
        intro x hxS hxr
        simp only [slotListSet, Set.mem_iUnion] at hxr
        rcases hxr with ⟨T, hT, hxT⟩
        exact Set.disjoint_left.mp (hhead T hT) hxS hxT
      rw [slotListSet_cons, v.val_union_disjoint hdisj (measurableSet_slotListSet rest),
        List.map_cons, List.sum_cons, val_slotListSet_eq_sum v rest hrest]

/-- Split a `CakeSlot` `S = (a, b]` against `X = (u, v]` into three disjoint `CakeSlot`s
`(outL, inMid, outR)` with `inMid.toSet = S.toSet ∩ X.toSet` and
`outL.toSet ∪ inMid.toSet ∪ outR.toSet = S.toSet`. -/
def splitSlotBy (S X : CakeSlot) : CakeSlot × CakeSlot × CakeSlot :=
  let outL := S.prefixAt X.leftEnd
  let midRem := S.suffixAt X.leftEnd
  let inMid := midRem.prefixAt X.rightEnd
  let outR := midRem.suffixAt X.rightEnd
  (outL, inMid, outR)

lemma cakeSlot_prefix_suffix_disjoint (S : CakeSlot) (x : ℝ) :
    Disjoint (S.prefixAt x).toSet (S.suffixAt x).toSet := by
  apply CakeSlot.disjoint_of_right_le_left
  rfl

lemma cakeSlot_prefix_suffix_union (S : CakeSlot) (x : ℝ) :
    (S.prefixAt x).toSet ∪ (S.suffixAt x).toSet = S.toSet := by
  ext y
  simp only [CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp,
    Set.mem_union, Set.mem_Ioc]
  have h1 : S.leftEnd ≤ max S.leftEnd (min x S.rightEnd) := le_max_left _ _
  have h2 : max S.leftEnd (min x S.rightEnd) ≤ S.rightEnd :=
    max_le S.hLe (min_le_right _ _)
  constructor
  · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
    · exact ⟨hL, hR.trans h2⟩
    · exact ⟨lt_of_le_of_lt h1 hL, hR⟩
  · rintro ⟨hL, hR⟩
    by_cases hy : y ≤ max S.leftEnd (min x S.rightEnd)
    · exact Or.inl ⟨hL, hy⟩
    · exact Or.inr ⟨lt_of_not_ge hy, hR⟩

lemma splitSlotBy_spec (S X : CakeSlot) :
    let (outL, inMid, outR) := splitSlotBy S X
    Disjoint outL.toSet inMid.toSet ∧
    Disjoint outL.toSet outR.toSet ∧
    Disjoint inMid.toSet outR.toSet ∧
    outL.toSet ∪ inMid.toSet ∪ outR.toSet = S.toSet ∧
    inMid.toSet = S.toSet ∩ X.toSet ∧
    Disjoint (outL.toSet ∪ outR.toSet) X.toSet := by
  dsimp [splitSlotBy]
  set outL := S.prefixAt X.leftEnd
  set midRem := S.suffixAt X.leftEnd
  set inMid := midRem.prefixAt X.rightEnd
  set outR := midRem.suffixAt X.rightEnd
  have hd_LR : Disjoint outL.toSet midRem.toSet := cakeSlot_prefix_suffix_disjoint S X.leftEnd
  have hu_LR : outL.toSet ∪ midRem.toSet = S.toSet := cakeSlot_prefix_suffix_union S X.leftEnd
  have hd_MO : Disjoint inMid.toSet outR.toSet := cakeSlot_prefix_suffix_disjoint midRem X.rightEnd
  have hu_MO : inMid.toSet ∪ outR.toSet = midRem.toSet := cakeSlot_prefix_suffix_union midRem X.rightEnd
  have hsub_M : inMid.toSet ⊆ midRem.toSet := by
    rw [← hu_MO]; exact Set.subset_union_left
  have hsub_O : outR.toSet ⊆ midRem.toSet := by
    rw [← hu_MO]; exact Set.subset_union_right
  refine ⟨hd_LR.mono_right hsub_M, hd_LR.mono_right hsub_O, hd_MO, ?_, ?_, ?_⟩
  · rw [Set.union_assoc, hu_MO, hu_LR]
  · ext y
    simp only [inMid, midRem, CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp,
      Set.mem_inter_iff, Set.mem_Ioc]
    have hX : X.leftEnd ≤ X.rightEnd := X.hLe
    have hS : S.leftEnd ≤ S.rightEnd := S.hLe
    constructor
    · rintro ⟨hy1, hy2⟩
      have hSl : S.leftEnd < y := lt_of_le_of_lt (le_max_left _ _) hy1
      have hXl : X.leftEnd < y := by
        have hm : min X.leftEnd S.rightEnd < y := lt_of_le_of_lt (le_max_right _ _) hy1
        rcases min_cases X.leftEnd S.rightEnd with ⟨heq, _⟩ | ⟨heq, _⟩
        · rwa [heq] at hm
        · rw [heq] at hm
          have hSr : y ≤ S.rightEnd := by
            rcases max_cases (max S.leftEnd (min X.leftEnd S.rightEnd))
                (min X.rightEnd S.rightEnd) with ⟨heq2, _⟩ | ⟨heq2, _⟩
            · rw [heq2, heq, max_eq_right hS] at hy2; exact hy2
            · exact hy2.trans (heq2.le.trans (min_le_right _ _))
          exact False.elim (lt_irrefl _ (lt_of_lt_of_le hm hSr))
      have hSr : y ≤ S.rightEnd := by
        refine hy2.trans (max_le (max_le hS (min_le_right _ _)) (min_le_right _ _))
      have hXr : y ≤ X.rightEnd := by
        rcases le_or_gt S.rightEnd X.leftEnd with hdis | hlt
        · exact False.elim (lt_irrefl _ ((lt_of_le_of_lt hdis hXl).trans_le hSr))
        · have hmin1 : min X.leftEnd S.rightEnd = X.leftEnd := min_eq_left hlt.le
          rw [hmin1] at hy2
          rcases max_cases (max S.leftEnd X.leftEnd) (min X.rightEnd S.rightEnd) with
            ⟨heq2, _⟩ | ⟨heq2, _⟩
          · rw [heq2] at hy2
            exact False.elim (not_lt_of_ge hy2 (max_lt hSl hXl))
          · rw [heq2] at hy2
            exact hy2.trans (min_le_left _ _)
      exact ⟨⟨hSl, hSr⟩, ⟨hXl, hXr⟩⟩
    · rintro ⟨⟨hSl, hSr⟩, ⟨hXl, hXr⟩⟩
      refine ⟨max_lt hSl (lt_of_le_of_lt (min_le_left _ _) hXl), ?_⟩
      exact le_trans (le_min hXr hSr) (le_max_right _ _)
  · rw [Set.disjoint_left]
    intro y hyU hyX
    rcases hyU with hyL | hyR
    · simp only [outL, CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.clamp, Set.mem_Ioc] at hyL
      have hSl : S.leftEnd < y := hyL.1
      have hmax : y ≤ max S.leftEnd (min X.leftEnd S.rightEnd) := hyL.2
      rcases max_cases S.leftEnd (min X.leftEnd S.rightEnd) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hmax; exact not_lt_of_ge hmax hSl
      · rw [heq] at hmax
        have : y ≤ X.leftEnd := hmax.trans (min_le_left _ _)
        exact not_lt_of_ge this hyX.1
    · simp only [outR, midRem, CakeSlot.toSet, CakeSlot.suffixAt, CakeSlot.clamp,
        Set.mem_Ioc] at hyR
      have hgt : min X.rightEnd S.rightEnd < y := lt_of_le_of_lt (le_max_right _ _) hyR.1
      rcases min_cases X.rightEnd S.rightEnd with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hgt; exact not_lt_of_ge hyX.2 hgt
      · rw [heq] at hgt; exact not_lt_of_ge hyR.2 hgt

/-- Convert a `ChartSeg` box inside `W = slotToChart W_slot` into an exact sub-`CakeSlot` of `W_slot`
with identical `CakeValuation` measure and preserved disjointness. -/
noncomputable def chartBoxToSlot (W_slot : CakeSlot) (box : ChartSeg) : CakeSlot :=
  let a := max W_slot.leftEnd (min box.a W_slot.rightEnd)
  let b := max a (min box.b W_slot.rightEnd)
  {
    leftEnd := a
    rightEnd := b
    hLeft := W_slot.hLeft.trans (le_max_left _ _)
    hLe := le_max_left _ _
    hRight := (max_le (max_le W_slot.hLe (min_le_right _ _)) (min_le_right _ _)).trans W_slot.hRight
  }

lemma chartBoxToSlot_subset (W_slot : CakeSlot) (box : ChartSeg) :
    (chartBoxToSlot W_slot box).toSet ⊆ W_slot.toSet := by
  intro x hx
  simp only [chartBoxToSlot, CakeSlot.toSet, Set.mem_Ioc] at hx ⊢
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1,
    hx.2.trans (max_le (max_le W_slot.hLe (min_le_right _ _)) (min_le_right _ _))⟩

lemma chartBoxToSlot_val (v : CakeValuation) (W_slot : CakeSlot) {box : ChartSeg}
    (hbox : box.Valid) :
    v.val (chartBoxToSlot W_slot box).toSet =
      v.val ((slotToChart W_slot).restrict box).toSet := by
  set S := chartBoxToSlot W_slot box
  have hIoo_eq : Set.Ioo S.leftEnd S.rightEnd ⊆ ((slotToChart W_slot).restrict box).toSet ∧
      ((slotToChart W_slot).restrict box).toSet ⊆ Set.Icc S.leftEnd S.rightEnd := by
    rw [Chart.restrict_toSet, slotToChart_toSet]
    constructor
    · intro x ⟨h1, h2⟩
      dsimp [S, chartBoxToSlot] at h1 h2
      have hWl : W_slot.leftEnd < x := lt_of_le_of_lt (le_max_left _ _) h1
      have hWr : x < W_slot.rightEnd :=
        lt_of_lt_of_le h2 (max_le (max_le W_slot.hLe (min_le_right _ _)) (min_le_right _ _))
      have hba : box.a < x := by
        have hm := lt_of_le_of_lt (le_max_right _ _) h1
        rcases min_cases box.a W_slot.rightEnd with ⟨heq, _⟩ | ⟨heq, _⟩
        · rwa [heq] at hm
        · rw [heq] at hm; exact False.elim (lt_irrefl _ (hm.trans hWr))
      have hbb : x < box.b := by
        by_contra hge
        have hbx : box.b ≤ x := le_of_not_gt hge
        have hmin_b : min box.b W_slot.rightEnd = box.b := min_eq_left (hbx.trans hWr.le)
        have hmin_a : min box.a W_slot.rightEnd = box.a := min_eq_left (hbox.2.1.trans (hbx.trans hWr.le))
        rw [hmin_a, hmin_b] at h2
        have hmax : max (max W_slot.leftEnd box.a) box.b = max W_slot.leftEnd box.b := by
          rw [max_assoc, max_eq_right hbox.2.1]
        rw [hmax] at h2
        rcases max_cases W_slot.leftEnd box.b with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at h2; exact lt_irrefl _ (hWl.trans h2)
        · rw [heq] at h2; exact not_lt_of_ge hbx h2
      refine ⟨⟨hWl.le, hWr⟩, ?_⟩
      unfold ChartSeg.toSet
      split_ifs
      · exact ⟨hba.le, hbb.le⟩
      · exact ⟨hba.le, hbb⟩
    · intro x ⟨⟨hWl, hWr⟩, hbx⟩
      have hba : box.a ≤ x := (ChartSeg.mem_toSet_bounds hbx).1
      have hbb : x ≤ box.b := (ChartSeg.mem_toSet_bounds hbx).2
      dsimp [S, chartBoxToSlot]
      refine ⟨max_le hWl (le_trans (min_le_left _ _) hba), ?_⟩
      exact le_trans (le_min hbb hWr.le) (le_max_right _ _)
  rw [CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc v S.hLe]
  apply le_antisymm
  · rw [← LeanCubic.UpperBound.val_Ioo_eq_val_Icc v S.hLe]
    exact v.val_mono hIoo_eq.1
  · exact v.val_mono hIoo_eq.2

lemma chartBoxToSlot_disjoint (W_slot : CakeSlot) {b₁ b₂ : ChartSeg}
    (hb₁ : b₁.Valid) (hb₂ : b₂.Valid)
    (hd : Disjoint ((slotToChart W_slot).restrict b₁).toSet
                   ((slotToChart W_slot).restrict b₂).toSet) :
    Disjoint (chartBoxToSlot W_slot b₁).toSet (chartBoxToSlot W_slot b₂).toSet := by
  set S₁ := chartBoxToSlot W_slot b₁
  set S₂ := chartBoxToSlot W_slot b₂
  -- Reuse the open-interior subset fact: `Ioo S_k.leftEnd S_k.rightEnd ⊆ (restrict b_k).toSet`
  have hsub : ∀ (box : ChartSeg), box.Valid →
      Set.Ioo (chartBoxToSlot W_slot box).leftEnd (chartBoxToSlot W_slot box).rightEnd ⊆
        ((slotToChart W_slot).restrict box).toSet := by
    intro box hbox x ⟨h1, h2⟩
    rw [Chart.restrict_toSet, slotToChart_toSet]
    dsimp [chartBoxToSlot] at h1 h2
    have hWl : W_slot.leftEnd < x := lt_of_le_of_lt (le_max_left _ _) h1
    have hWr : x < W_slot.rightEnd :=
      lt_of_lt_of_le h2 (max_le (max_le W_slot.hLe (min_le_right _ _)) (min_le_right _ _))
    have hba : box.a < x := by
      have hm := lt_of_le_of_lt (le_max_right _ _) h1
      rcases min_cases box.a W_slot.rightEnd with ⟨heq, _⟩ | ⟨heq, _⟩
      · rwa [heq] at hm
      · rw [heq] at hm; exact False.elim (lt_irrefl _ (hm.trans hWr))
    have hbb : x < box.b := by
      by_contra hge
      have hbx : box.b ≤ x := le_of_not_gt hge
      have hmin_b : min box.b W_slot.rightEnd = box.b := min_eq_left (hbx.trans hWr.le)
      have hmin_a : min box.a W_slot.rightEnd = box.a := min_eq_left (hbox.2.1.trans (hbx.trans hWr.le))
      rw [hmin_a, hmin_b] at h2
      have hmax : max (max W_slot.leftEnd box.a) box.b = max W_slot.leftEnd box.b := by
        rw [max_assoc, max_eq_right hbox.2.1]
      rw [hmax] at h2
      rcases max_cases W_slot.leftEnd box.b with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at h2; exact lt_irrefl _ (hWl.trans h2)
      · rw [heq] at h2; exact not_lt_of_ge hbx h2
    refine ⟨⟨hWl.le, hWr⟩, ?_⟩
    unfold ChartSeg.toSet
    split_ifs
    · exact ⟨hba.le, hbb.le⟩
    · exact ⟨hba.le, hbb⟩
  have hd_ioo : Disjoint (Set.Ioo S₁.leftEnd S₁.rightEnd) (Set.Ioo S₂.leftEnd S₂.rightEnd) :=
    hd.mono (hsub b₁ hb₁) (hsub b₂ hb₂)
  by_cases h1 : S₁.leftEnd < S₁.rightEnd
  · by_cases h2 : S₂.leftEnd < S₂.rightEnd
    · have hsep : S₁.rightEnd ≤ S₂.leftEnd ∨ S₂.rightEnd ≤ S₁.leftEnd := by
        by_contra hnot
        push Not at hnot
        let lo := max S₁.leftEnd S₂.leftEnd
        let hi := min S₁.rightEnd S₂.rightEnd
        have hlo_hi : lo < hi := max_lt (lt_min h1 hnot.2) (lt_min hnot.1 h2)
        let mid := (lo + hi) / 2
        have hlo_mid : lo < mid := by dsimp [mid]; linarith
        have hmid_hi : mid < hi := by dsimp [mid]; linarith
        have hm1 : mid ∈ Set.Ioo S₁.leftEnd S₁.rightEnd :=
          ⟨lt_of_le_of_lt (le_max_left S₁.leftEnd S₂.leftEnd) hlo_mid,
           lt_of_lt_of_le hmid_hi (min_le_left S₁.rightEnd S₂.rightEnd)⟩
        have hm2 : mid ∈ Set.Ioo S₂.leftEnd S₂.rightEnd :=
          ⟨lt_of_le_of_lt (le_max_right S₁.leftEnd S₂.leftEnd) hlo_mid,
           lt_of_lt_of_le hmid_hi (min_le_right S₁.rightEnd S₂.rightEnd)⟩
        exact Set.disjoint_left.mp hd_ioo hm1 hm2
      rcases hsep with hL | hR
      · exact CakeSlot.disjoint_of_right_le_left hL
      · exact (CakeSlot.disjoint_of_right_le_left hR).symm
    · have heq : S₂.leftEnd = S₂.rightEnd := le_antisymm S₂.hLe (le_of_not_gt h2)
      simp [CakeSlot.toSet, heq]
  · have heq : S₁.leftEnd = S₁.rightEnd := le_antisymm S₁.hLe (le_of_not_gt h1)
    simp [CakeSlot.toSet, heq]

/-! ### 2. `WeightedSlot` Unspent Account Calculus & Direct Lemma F.2 -/

/-- A `CakeSlot` annotated with constant step refund rates `refund : Title → ℝ` and
constant step statistic value `stat : ℝ`. -/
structure WeightedSlot (Title : Type) where
  slot : CakeSlot
  refund : Title → ℝ
  stat : ℝ

/-- Underlying physical set of an unspent account `E : List (WeightedSlot Title)`. -/
def wslotSet {Title : Type} (E : List (WeightedSlot Title)) : Set ℝ :=
  slotListSet (E.map WeightedSlot.slot)

/-- Residual unrefunded density `1 - ∑_l refund l` on one `WeightedSlot`. -/
noncomputable def wslotResidual {Title : Type} [Fintype Title] (e : WeightedSlot Title) : ℝ :=
  1 - ∑ l : Title, e.refund l

/-- Effective bank value `U_i = ∫_E r dv` on `E : List (WeightedSlot Title)`. -/
noncomputable def wslotEffVal {Title : Type} [Fintype Title]
    (v : CakeValuation) (E : List (WeightedSlot Title)) : ℝ :=
  (E.map fun e => wslotResidual e * v.val e.slot.toSet).sum

/-- Promised refund value `∫_E g_l dv` of title `l` on `E : List (WeightedSlot Title)`. -/
noncomputable def wslotRefundVal {Title : Type}
    (v : CakeValuation) (E : List (WeightedSlot Title)) (l : Title) : ℝ :=
  (E.map fun e => e.refund l * v.val e.slot.toSet).sum

/-- Weighted statistic integral `∫_E r * Q dv` on `E : List (WeightedSlot Title)`. -/
noncomputable def wslotStatInt {Title : Type} [Fintype Title]
    (v : CakeValuation) (E : List (WeightedSlot Title)) : ℝ :=
  (E.map fun e => wslotResidual e * e.stat * v.val e.slot.toSet).sum

lemma wslotEffVal_append {Title : Type} [Fintype Title]
    (v : CakeValuation) (E₁ E₂ : List (WeightedSlot Title)) :
    wslotEffVal v (E₁ ++ E₂) = wslotEffVal v E₁ + wslotEffVal v E₂ := by
  simp [wslotEffVal]

lemma wslotRefundVal_append {Title : Type}
    (v : CakeValuation) (E₁ E₂ : List (WeightedSlot Title)) (l : Title) :
    wslotRefundVal v (E₁ ++ E₂) l = wslotRefundVal v E₁ l + wslotRefundVal v E₂ l := by
  simp [wslotRefundVal]

lemma wslotStatInt_append {Title : Type} [Fintype Title]
    (v : CakeValuation) (E₁ E₂ : List (WeightedSlot Title)) :
    wslotStatInt v (E₁ ++ E₂) = wslotStatInt v E₁ + wslotStatInt v E₂ := by
  simp [wslotStatInt]

lemma wslotEffVal_bounds {Title : Type} [Fintype Title]
    (v : CakeValuation) {E : List (WeightedSlot Title)} {r_star : ℝ}
    (hpw : (E.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hr_lo : ∀ e ∈ E, r_star ≤ wslotResidual e)
    (hr_hi : ∀ e ∈ E, wslotResidual e ≤ 1) :
    r_star * v.val (wslotSet E) ≤ wslotEffVal v E ∧
    wslotEffVal v E ≤ v.val (wslotSet E) := by
  unfold wslotSet
  rw [val_slotListSet_eq_sum v _ hpw, List.map_map]
  unfold wslotEffVal
  clear hpw
  induction E with
  | nil => simp
  | cons e rest ih =>
      have ih' := ih (fun x hx => hr_lo x (List.mem_cons_of_mem e hx))
        (fun x hx => hr_hi x (List.mem_cons_of_mem e hx))
      have hv_nn : 0 ≤ v.val e.slot.toSet := v.val_nonneg _
      have h1 : r_star * v.val e.slot.toSet ≤ wslotResidual e * v.val e.slot.toSet :=
        mul_le_mul_of_nonneg_right (hr_lo e List.mem_cons_self) hv_nn
      have h2 : wslotResidual e * v.val e.slot.toSet ≤ 1 * v.val e.slot.toSet :=
        mul_le_mul_of_nonneg_right (hr_hi e List.mem_cons_self) hv_nn
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
      exact ⟨by linarith [ih'.1], by linarith [ih'.2]⟩

/-- Refine one `(slot, refund, q_flag)` entry against a single `X : CakeSlot` (`q_flag = true`
means already inside the indicator set; `q_flag = false` splits `slot` into outside/inside parts). -/
def splitFlaggedBy {Title : Type} (e : CakeSlot × (Title → ℝ) × Bool) (X : CakeSlot) :
    List (CakeSlot × (Title → ℝ) × Bool) :=
  if e.2.2 then
    [e]
  else
    let (outL, inMid, outR) := splitSlotBy e.1 X
    [(outL, e.2.1, false), (inMid, e.2.1, true), (outR, e.2.1, false)]

/-- Refine a list of flagged slots against a pairwise-disjoint list `Xs : List CakeSlot` so that
every resulting entry with `flag = true` lies in `slotListSet Xs` and `flag = false` is disjoint
from `slotListSet Xs`. -/
def splitFlaggedByList {Title : Type} :
    List (CakeSlot × (Title → ℝ) × Bool) → List CakeSlot →
      List (CakeSlot × (Title → ℝ) × Bool)
  | acc, [] => acc
  | acc, X :: Xs => splitFlaggedByList (acc.flatMap fun e => splitFlaggedBy e X) Xs

/-- Build the Lemma F.2 unspent-account measurement `E'` for the indicator `1_{slotListSet Xs}`
on an existing `E : List (WeightedSlot Title)` (`Xs` pairwise disjoint with
`slotListSet Xs ⊆ wslotSet E`), setting `stat := (1 + (w_star / r) * (1_Xs - m)) / 2`. -/
noncomputable def buildIndicatorUnspent {Title : Type} [Fintype Title]
    (E : List (WeightedSlot Title)) (Xs : List CakeSlot) (w_star m : ℝ) :
    List (WeightedSlot Title) :=
  let init : List (CakeSlot × (Title → ℝ) × Bool) :=
    E.map fun e => (e.slot, e.refund, false)
  let refined := splitFlaggedByList init Xs
  refined.map fun p =>
    let q : ℝ := if p.2.2 then 1 else 0
    let r : ℝ := 1 - ∑ l : Title, p.2.1 l
    {
      slot := p.1
      refund := p.2.1
      stat := (1 + (w_star / r) * (q - m)) / 2
    }

private lemma splitFlaggedBy_step_props {Title : Type} [Fintype Title]
    (v : CakeValuation) (X : CakeSlot) (S_prev : Set ℝ)
    (acc : List (CakeSlot × (Title → ℝ) × Bool))
    (hpw : (acc.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hpart : (⋃ p ∈ acc.filter (fun p => p.2.2), p.1.toSet) =
      slotListSet (acc.map Prod.fst) ∩ S_prev)
    (hdisj_false : ∀ p ∈ acc, p.2.2 = false → Disjoint p.1.toSet S_prev) :
    let acc' := acc.flatMap fun e => splitFlaggedBy e X
    (acc'.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
    slotListSet (acc'.map Prod.fst) = slotListSet (acc.map Prod.fst) ∧
    (∀ f : (Title → ℝ) → ℝ,
      (acc'.map fun p => f p.2.1 * v.val p.1.toSet).sum =
        (acc.map fun p => f p.2.1 * v.val p.1.toSet).sum) ∧
    (∀ p' ∈ acc', ∃ p ∈ acc, p'.2.1 = p.2.1) ∧
    (⋃ p ∈ acc'.filter (fun p => p.2.2), p.1.toSet) =
      slotListSet (acc.map Prod.fst) ∩ (S_prev ∪ X.toSet) ∧
    (∀ p' ∈ (acc.flatMap fun e => splitFlaggedBy e X), p'.2.2 = false →
      Disjoint p'.1.toSet (S_prev ∪ X.toSet)) := by
  dsimp only
  induction acc with
  | nil =>
      simp [slotListSet_nil]
  | cons e rest ih =>
      obtain ⟨hhead, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hdisj_e_rest : Disjoint e.1.toSet (slotListSet (rest.map Prod.fst)) := by
        rw [Set.disjoint_left]
        intro y hye hyr
        simp only [slotListSet, List.mem_map, Set.mem_iUnion] at hyr
        rcases hyr with ⟨S, ⟨p, hp, rfl⟩, hyS⟩
        exact Set.disjoint_left.mp (hhead p.1 (List.mem_map_of_mem hp)) hye hyS
      have hpart_rest : (⋃ p ∈ rest.filter (fun p => p.2.2), p.1.toSet) =
          slotListSet (rest.map Prod.fst) ∩ S_prev := by
        ext y
        constructor
        · intro hy
          have hy_all : y ∈ ⋃ p ∈ (e :: rest).filter (fun p => p.2.2), p.1.toSet := by
            simp only [Set.mem_iUnion] at hy ⊢
            rcases hy with ⟨p, hp, hyp⟩
            rw [List.mem_filter] at hp
            exact ⟨p, List.mem_filter.mpr ⟨List.mem_cons_of_mem e hp.1, hp.2⟩, hyp⟩
          rw [hpart] at hy_all
          have hy_in_rest : y ∈ slotListSet (rest.map Prod.fst) := by
            simp only [Set.mem_iUnion] at hy
            rcases hy with ⟨p, hp, hyp⟩
            simp only [slotListSet, List.mem_map, Set.mem_iUnion]
            exact ⟨p.1, ⟨p, (List.mem_filter.mp hp).1, rfl⟩, hyp⟩
          exact ⟨hy_in_rest, hy_all.2⟩
        · rintro ⟨hy_rest, hy_S⟩
          have hy_all : y ∈ slotListSet ((e :: rest).map Prod.fst) ∩ S_prev := by
            rw [List.map_cons, slotListSet_cons]
            exact ⟨Or.inr hy_rest, hy_S⟩
          rw [← hpart] at hy_all
          simp only [Set.mem_iUnion] at hy_all ⊢
          rcases hy_all with ⟨p, hp, hyp⟩
          rw [List.mem_filter] at hp
          rcases List.mem_cons.mp hp.1 with rfl | hmem
          · exact False.elim (Set.disjoint_left.mp hdisj_e_rest hyp hy_rest)
          · exact ⟨p, List.mem_filter.mpr ⟨hmem, hp.2⟩, hyp⟩
      have hpart_e : (if e.2.2 then e.1.toSet else ∅) = e.1.toSet ∩ S_prev := by
        cases hflag : e.2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (Set.disjoint_iff_inter_eq_empty.mp
            (hdisj_false e List.mem_cons_self hflag)).symm
        · simp only [↓reduceIte]
          ext y
          constructor
          · intro hye
            have hy_all : y ∈ ⋃ p ∈ (e :: rest).filter (fun p => p.2.2), p.1.toSet := by
              simp only [Set.mem_iUnion]
              exact ⟨e, List.mem_filter.mpr ⟨List.mem_cons_self, hflag⟩, hye⟩
            rw [hpart] at hy_all
            exact ⟨hye, hy_all.2⟩
          · exact fun h => h.1
      obtain ⟨ih_pw, ih_set, ih_sum, ih_mem, ih_true, ih_false⟩ :=
        ih hpw_rest hpart_rest (fun p hp => hdisj_false p (List.mem_cons_of_mem e hp))
      -- Local properties of `splitFlaggedBy e X`
      have he_props :
          ((splitFlaggedBy e X).map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
          slotListSet ((splitFlaggedBy e X).map Prod.fst) = e.1.toSet ∧
          (∀ f : (Title → ℝ) → ℝ,
            ((splitFlaggedBy e X).map fun p => f p.2.1 * v.val p.1.toSet).sum =
              f e.2.1 * v.val e.1.toSet) ∧
          (∀ p' ∈ splitFlaggedBy e X, p'.2.1 = e.2.1) ∧
          (⋃ p ∈ (splitFlaggedBy e X).filter (fun p => p.2.2), p.1.toSet) =
            e.1.toSet ∩ (S_prev ∪ X.toSet) ∧
          (∀ p' ∈ splitFlaggedBy e X, p'.2.2 = false → Disjoint p'.1.toSet (S_prev ∪ X.toSet)) := by
        unfold splitFlaggedBy
        cases hflag : e.2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hd12, hd13, hd23, hunion, hinMid, hd_outX⟩ := splitSlotBy_spec e.1 X
          set outL := e.1.prefixAt X.leftEnd
          set inMid := (e.1.suffixAt X.leftEnd).prefixAt X.rightEnd
          set outR := (e.1.suffixAt X.leftEnd).suffixAt X.rightEnd
          have hsplit_eq : splitSlotBy e.1 X = (outL, inMid, outR) := rfl
          rw [hsplit_eq]
          have hpw3 : ([outL, inMid, outR] : List CakeSlot).Pairwise
              (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) := by
            refine List.pairwise_cons.mpr ⟨fun u hu => ?_,
              List.pairwise_cons.mpr ⟨fun u hu => ?_, List.pairwise_singleton _ _⟩⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hd12
              · exact hd13
            · simp only [List.mem_singleton] at hu; subst hu; exact hd23
          have hset3 : slotListSet [outL, inMid, outR] = e.1.toSet := by
            rw [slotListSet_cons, slotListSet_cons, slotListSet_singleton, ← Set.union_assoc, hunion]
          have hval3 : v.val outL.toSet + (v.val inMid.toSet + v.val outR.toSet) = v.val e.1.toSet := by
            have hv := val_slotListSet_eq_sum v [outL, inMid, outR] hpw3
            rw [hset3] at hv
            simpa using hv.symm
          have hdis_e_S : Disjoint e.1.toSet S_prev := hdisj_false e List.mem_cons_self hflag
          refine ⟨hpw3, hset3,
            fun f => by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              rw [← mul_add, ← mul_add, hval3],
            fun p' hp' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
              rcases hp' with rfl | rfl | rfl <;> rfl,
            ?_, ?_⟩
          · have hflt : ([(outL, e.2.1, false), (inMid, e.2.1, true), (outR, e.2.1, false)].filter
                fun p => p.2.2) = [(inMid, e.2.1, true)] := rfl
            rw [hflt]
            simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
            rw [Set.inter_union_distrib_left, Set.disjoint_iff_inter_eq_empty.mp hdis_e_S,
              Set.empty_union, hinMid]
          · intro p' hp' hpf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl
            · exact Disjoint.union_right
                (hdis_e_S.mono_left (by rw [← hunion]; exact Set.subset_union_left.trans Set.subset_union_left))
                (hd_outX.mono_left Set.subset_union_left)
            · cases hpf
            · exact Disjoint.union_right
                (hdis_e_S.mono_left (by rw [← hunion]; exact Set.subset_union_right))
                (hd_outX.mono_left Set.subset_union_right)
        · simp only [↓reduceIte]
          have he_sub_S : e.1.toSet ⊆ S_prev := by
            have := hpart_e
            simp only [hflag, ↓reduceIte] at this
            rw [this]; exact Set.inter_subset_right
          refine ⟨List.pairwise_singleton _ _, slotListSet_singleton e.1,
            fun f => by simp,
            fun p' hp' => by simp only [List.mem_singleton] at hp'; subst hp'; rfl,
            ?_, ?_⟩
          · have hflt : ([e].filter fun p => p.2.2) = [e] := by simp [hflag]
            rw [hflt]
            simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
            exact (Set.inter_eq_left.mpr (he_sub_S.trans Set.subset_union_left)).symm
          · intro p' hp' hpf
            simp only [List.mem_singleton] at hp'; subst hp'
            rw [hflag] at hpf; cases hpf
      obtain ⟨he_pw, he_set, he_sum, he_mem, he_true, he_false⟩ := he_props
      rw [List.flatMap_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.pairwise_append]
        refine ⟨he_pw, ih_pw, fun S₁ hS₁ S₂ hS₂ => ?_⟩
        have h1 : S₁.toSet ⊆ e.1.toSet := by
          rw [← he_set]; intro y hy; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S₁, hS₁, hy⟩
        have h2 : S₂.toSet ⊆ slotListSet (rest.map Prod.fst) := by
          rw [← ih_set]; intro y hy; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S₂, hS₂, hy⟩
        exact hdisj_e_rest.mono h1 h2
      · rw [List.map_append, slotListSet_append, he_set, ih_set, List.map_cons, slotListSet_cons]
      · intro f
        rw [List.map_append, List.sum_append, he_sum f, ih_sum f, List.map_cons, List.sum_cons]
      · intro p' hp'
        rcases List.mem_append.mp hp' with h1 | h2
        · exact ⟨e, List.mem_cons_self, he_mem p' h1⟩
        · obtain ⟨p, hp, hEq⟩ := ih_mem p' h2
          exact ⟨p, List.mem_cons_of_mem e hp, hEq⟩
      · rw [List.filter_append]
        have hu : (⋃ p ∈ (splitFlaggedBy e X).filter (fun p => p.2.2) ++
            (rest.flatMap fun e' => splitFlaggedBy e' X).filter (fun p => p.2.2), p.1.toSet) =
            (⋃ p ∈ (splitFlaggedBy e X).filter (fun p => p.2.2), p.1.toSet) ∪
            (⋃ p ∈ (rest.flatMap fun e' => splitFlaggedBy e' X).filter (fun p => p.2.2), p.1.toSet) := by
          ext y
          simp only [Set.mem_iUnion, List.mem_append, Set.mem_union]
          exact ⟨fun ⟨p, hp, hy⟩ =>
              hp.elim (fun h => Or.inl ⟨p, h, hy⟩) (fun h => Or.inr ⟨p, h, hy⟩),
            fun h => h.elim (fun ⟨p, hp, hy⟩ => ⟨p, Or.inl hp, hy⟩)
              (fun ⟨p, hp, hy⟩ => ⟨p, Or.inr hp, hy⟩)⟩
        rw [hu, he_true, ih_true, List.map_cons, slotListSet_cons, Set.union_inter_distrib_right]
      · intro p' hp' hpf
        rcases List.mem_append.mp hp' with h1 | h2
        · exact he_false p' h1 hpf
        · exact ih_false p' h2 hpf

private lemma splitFlaggedByList_spec {Title : Type} [Fintype Title]
    (E : List (WeightedSlot Title)) (Xs : List CakeSlot)
    (hpw : (E.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hXs_sub : slotListSet Xs ⊆ wslotSet E)
    (va : CakeValuation) :
    let ref := splitFlaggedByList (E.map fun e => (e.slot, e.refund, false)) Xs
    (ref.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
    slotListSet (ref.map Prod.fst) = wslotSet E ∧
    (∀ v : CakeValuation, ∀ f : (Title → ℝ) → ℝ,
      (ref.map fun p => f p.2.1 * v.val p.1.toSet).sum =
        (E.map fun e => f e.refund * v.val e.slot.toSet).sum) ∧
    (∀ p ∈ ref, ∃ e ∈ E, p.2.1 = e.refund) ∧
    (⋃ p ∈ ref.filter (fun p => p.2.2), p.1.toSet) = slotListSet Xs := by
  dsimp only
  let init : List (CakeSlot × (Title → ℝ) × Bool) :=
    E.map fun e => (e.slot, e.refund, false)
  have hloop : ∀ (Ys : List CakeSlot) (S_prev : Set ℝ)
      (acc : List (CakeSlot × (Title → ℝ) × Bool)),
      (acc.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
      slotListSet (acc.map Prod.fst) = wslotSet E →
      (∀ v : CakeValuation, ∀ f : (Title → ℝ) → ℝ,
        (acc.map fun p => f p.2.1 * v.val p.1.toSet).sum =
          (E.map fun e => f e.refund * v.val e.slot.toSet).sum) →
      (∀ p ∈ acc, ∃ e ∈ E, p.2.1 = e.refund) →
      (⋃ p ∈ acc.filter (fun p => p.2.2), p.1.toSet) = wslotSet E ∩ S_prev →
      (∀ p ∈ acc, p.2.2 = false → Disjoint p.1.toSet S_prev) →
      ((splitFlaggedByList acc Ys).map Prod.fst).Pairwise
        (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
      slotListSet ((splitFlaggedByList acc Ys).map Prod.fst) = wslotSet E ∧
      (∀ v : CakeValuation, ∀ f : (Title → ℝ) → ℝ,
        ((splitFlaggedByList acc Ys).map fun p => f p.2.1 * v.val p.1.toSet).sum =
          (E.map fun e => f e.refund * v.val e.slot.toSet).sum) ∧
      (∀ p ∈ splitFlaggedByList acc Ys, ∃ e ∈ E, p.2.1 = e.refund) ∧
      (⋃ p ∈ (splitFlaggedByList acc Ys).filter (fun p => p.2.2), p.1.toSet) =
        wslotSet E ∩ (S_prev ∪ slotListSet Ys) := by
    intro Ys
    induction Ys with
    | nil =>
        intro S_prev acc h1 h2 h3 h4 h5 _
        simp only [splitFlaggedByList, slotListSet_nil, Set.union_empty]
        exact ⟨h1, h2, h3, h4, h5⟩
    | cons Y Yrest ih =>
        intro S_prev acc h1 h2 h3 h4 h5 h6
        have hstep_pw_set := splitFlaggedBy_step_props va Y S_prev acc h1 (by rwa [h2]) h6
        have hstep_sum : ∀ v : CakeValuation, ∀ f : (Title → ℝ) → ℝ,
            ((acc.flatMap fun e => splitFlaggedBy e Y).map fun p => f p.2.1 * v.val p.1.toSet).sum =
              (E.map fun e => f e.refund * v.val e.slot.toSet).sum := by
          intro v f
          rw [(splitFlaggedBy_step_props v Y S_prev acc h1 (by rwa [h2]) h6).2.2.1 f, h3 v f]
        have hstep_mem : ∀ p' ∈ acc.flatMap (fun e => splitFlaggedBy e Y), ∃ e ∈ E, p'.2.1 = e.refund := by
          intro p' hp'
          obtain ⟨p, hp, hEq⟩ := hstep_pw_set.2.2.2.1 p' hp'
          obtain ⟨e, he, hEq2⟩ := h4 p hp
          exact ⟨e, he, hEq.trans hEq2⟩
        have hstep_true : (⋃ p ∈ (acc.flatMap fun e => splitFlaggedBy e Y).filter (fun p => p.2.2),
            p.1.toSet) = wslotSet E ∩ (S_prev ∪ Y.toSet) := by
          rw [hstep_pw_set.2.2.2.2.1, h2]
        have hres := ih (S_prev ∪ Y.toSet) (acc.flatMap fun e => splitFlaggedBy e Y)
          hstep_pw_set.1 (hstep_pw_set.2.1.trans h2) hstep_sum hstep_mem hstep_true
          hstep_pw_set.2.2.2.2.2
        simpa [splitFlaggedByList, slotListSet_cons, Set.union_assoc] using hres
  have hinit_map : init.map Prod.fst = E.map WeightedSlot.slot := by
    simp [init]
  have hinit_true : (⋃ p ∈ init.filter (fun p => p.2.2), p.1.toSet) = wslotSet E ∩ ∅ := by
    have hf : ∀ (xs : List (WeightedSlot Title)),
        ((xs.map fun e => (e.slot, e.refund, false)).filter fun p => p.2.2) = [] := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ rest_e ih =>
          rw [List.map_cons, List.filter_cons_of_neg (by simp)]
          exact ih
    simp [init, hf E]
  have hinit_sum : ∀ v : CakeValuation, ∀ f : (Title → ℝ) → ℝ,
      (init.map fun p => f p.2.1 * v.val p.1.toSet).sum =
        (E.map fun e => f e.refund * v.val e.slot.toSet).sum := by
    intro v f
    dsimp [init]
    rw [List.map_map]
    rfl
  obtain ⟨href_pw, href_set, href_sum, href_mem, href_true⟩ :=
    hloop Xs ∅ init (by rwa [hinit_map]) (by rw [hinit_map, wslotSet])
      hinit_sum
      (fun p hp => by rcases List.mem_map.mp hp with ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩)
      hinit_true (fun _ _ _ => disjoint_bot_right)
  rw [Set.empty_union, Set.inter_eq_right.mpr hXs_sub] at href_true
  exact ⟨href_pw, href_set, href_sum, href_mem, href_true⟩

/-- **Direct Lemma F.2 on `List (WeightedSlot Title)`**. -/
theorem wslot_lemma_F2_full_bank {Title : Type} [Fintype Title]
    {E : List (WeightedSlot Title)} (Xs : List CakeSlot)
    {w_star : ℝ} (hw_pos : 0 < w_star)
    (hpw : (E.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hXs_sub : slotListSet Xs ⊆ wslotSet E)
    (hres_lo : ∀ e ∈ E, w_star ≤ wslotResidual e)
    (hres_hi : ∀ e ∈ E, wslotResidual e ≤ 1)
    (href_nn : ∀ e ∈ E, ∀ l : Title, 0 ≤ e.refund l)
    (va vb : CakeValuation)
    (hva_pos : 0 < va.val (wslotSet E))
    (hvb_pos : 0 < vb.val (wslotSet E)) :
    let qa := va.val (slotListSet Xs) / va.val (wslotSet E)
    let qb := vb.val (slotListSet Xs) / vb.val (wslotSet E)
    let m := (qa + qb) / 2
    let E' := buildIndicatorUnspent E Xs w_star m
    (E'.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
    wslotSet E' = wslotSet E ∧
    (∀ v : CakeValuation, wslotEffVal v E' = wslotEffVal v E) ∧
    (∀ v : CakeValuation, ∀ l : Title, wslotRefundVal v E' l = wslotRefundVal v E l) ∧
    (∀ e' ∈ E', ∃ e ∈ E, e'.refund = e.refund) ∧
    (∀ e' ∈ E', ∀ l : Title, 0 ≤ e'.refund l) ∧
    (∀ e' ∈ E', w_star ≤ wslotResidual e' ∧ wslotResidual e' ≤ 1) ∧
    (∀ e' ∈ E', 0 ≤ e'.stat ∧ e'.stat ≤ 1) ∧
    0 < wslotEffVal va E' ∧
    0 < wslotEffVal vb E' ∧
    w_star * |qa - qb| / 2 ≤
      |wslotStatInt va E' / wslotEffVal va E' - wslotStatInt vb E' / wslotEffVal vb E'| := by
  dsimp only
  set qa : ℝ := va.val (slotListSet Xs) / va.val (wslotSet E)
  set qb : ℝ := vb.val (slotListSet Xs) / vb.val (wslotSet E)
  set m : ℝ := (qa + qb) / 2
  set E' : List (WeightedSlot Title) := buildIndicatorUnspent E Xs w_star m
  obtain ⟨href_pw, href_set, href_sum, href_mem, href_true⟩ :=
    splitFlaggedByList_spec E Xs hpw hXs_sub va
  set ref := splitFlaggedByList (E.map fun e => (e.slot, e.refund, false)) Xs
  have hE'_map_slot : E'.map WeightedSlot.slot = ref.map Prod.fst := by
    dsimp [E', buildIndicatorUnspent, ref]
    rw [List.map_map]
    rfl
  have hE'_set : wslotSet E' = wslotSet E := by
    change slotListSet (E'.map WeightedSlot.slot) = wslotSet E
    rw [hE'_map_slot, href_set]
  have hE'_eff : ∀ v : CakeValuation, wslotEffVal v E' = wslotEffVal v E := by
    intro v
    unfold wslotEffVal
    have h1 : (E'.map fun e => wslotResidual e * v.val e.slot.toSet) =
        (ref.map fun p => (1 - ∑ l : Title, p.2.1 l) * v.val p.1.toSet) := by
      dsimp [E', buildIndicatorUnspent, ref, wslotResidual]
      rw [List.map_map]
      rfl
    rw [h1, href_sum v (fun g => 1 - ∑ l : Title, g l)]
    rfl
  have hE'_ref : ∀ v : CakeValuation, ∀ l : Title, wslotRefundVal v E' l = wslotRefundVal v E l := by
    intro v l
    unfold wslotRefundVal
    have h1 : (E'.map fun e => e.refund l * v.val e.slot.toSet) =
        (ref.map fun p => p.2.1 l * v.val p.1.toSet) := by
      dsimp [E', buildIndicatorUnspent, ref]
      rw [List.map_map]
      rfl
    rw [h1, href_sum v (fun g => g l)]
  have hE'_mem : ∀ e' ∈ E', ∃ e ∈ E, e'.refund = e.refund := by
    intro e' he'
    rcases List.mem_map.mp he' with ⟨p, hp, rfl⟩
    exact href_mem p hp
  have hE'_rnn : ∀ e' ∈ E', ∀ l : Title, 0 ≤ e'.refund l := by
    intro e' he' l
    obtain ⟨e, he, hEq⟩ := hE'_mem e' he'
    rw [hEq]; exact href_nn e he l
  have hE'_res : ∀ e' ∈ E', w_star ≤ wslotResidual e' ∧ wslotResidual e' ≤ 1 := by
    intro e' he'
    obtain ⟨e, he, hEq⟩ := hE'_mem e' he'
    have hres_eq : wslotResidual e' = wslotResidual e := by
      unfold wslotResidual; simp [hEq]
    rw [hres_eq]
    exact ⟨hres_lo e he, hres_hi e he⟩
  have hqa_bounds : 0 ≤ qa ∧ qa ≤ 1 :=
    ⟨div_nonneg (va.val_nonneg _) hva_pos.le,
     (div_le_one hva_pos).mpr (va.val_mono hXs_sub)⟩
  have hqb_bounds : 0 ≤ qb ∧ qb ≤ 1 :=
    ⟨div_nonneg (vb.val_nonneg _) hvb_pos.le,
     (div_le_one hvb_pos).mpr (vb.val_mono hXs_sub)⟩
  have hm_bounds : 0 ≤ m ∧ m ≤ 1 := by
    dsimp [m]; constructor <;> linarith
  have hE'_stat : ∀ e' ∈ E', 0 ≤ e'.stat ∧ e'.stat ≤ 1 := by
    intro e' he'
    have hr_lo : w_star ≤ wslotResidual e' := (hE'_res e' he').1
    have hr_pos : 0 < wslotResidual e' := lt_of_lt_of_le hw_pos hr_lo
    have hrat_nn : 0 ≤ w_star / wslotResidual e' := div_nonneg hw_pos.le hr_pos.le
    have hrat_le : w_star / wslotResidual e' ≤ 1 := (div_le_one hr_pos).mpr hr_lo
    rcases List.mem_map.mp he' with ⟨p, hp, rfl⟩
    set r_p : ℝ := 1 - ∑ l : Title, p.2.1 l
    have hrp_eq : wslotResidual (WeightedSlot.mk p.1 p.2.1
        ((1 + (w_star / r_p) * ((if p.2.2 then (1 : ℝ) else 0) - m)) / 2)) = r_p := rfl
    rw [hrp_eq] at hr_lo hr_pos hrat_nn hrat_le
    change 0 ≤ (1 + (w_star / r_p) * ((if p.2.2 then (1 : ℝ) else 0) - m)) / 2 ∧
      (1 + (w_star / r_p) * ((if p.2.2 then (1 : ℝ) else 0) - m)) / 2 ≤ 1
    set q : ℝ := if p.2.2 then 1 else 0
    have hq_bounds : 0 ≤ q ∧ q ≤ 1 := by
      dsimp [q]; split_ifs <;> constructor <;> norm_num
    have hqm_abs : |q - m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod_abs : |(w_star / r_p) * (q - m)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hrat_nn]
      calc (w_star / r_p) * |q - m| ≤ 1 * 1 :=
            mul_le_mul hrat_le hqm_abs (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨hlo, hhi⟩ := abs_le.mp hprod_abs
    constructor <;> linarith
  have hUa_bounds := wslotEffVal_bounds va hpw hres_lo hres_hi
  have hUb_bounds := wslotEffVal_bounds vb hpw hres_lo hres_hi
  have hUa_pos : 0 < wslotEffVal va E := lt_of_lt_of_le (mul_pos hw_pos hva_pos) hUa_bounds.1
  have hUb_pos : 0 < wslotEffVal vb E := lt_of_lt_of_le (mul_pos hw_pos hvb_pos) hUb_bounds.1
  have hUa'_pos : 0 < wslotEffVal va E' := by rwa [hE'_eff va]
  have hUb'_pos : 0 < wslotEffVal vb E' := by rwa [hE'_eff vb]
  -- Exact formula for `wslotStatInt v E'`!
  have hstat_formula : ∀ v : CakeValuation,
      wslotStatInt v E' =
        wslotEffVal v E / 2 +
          (w_star / 2) * (v.val (slotListSet Xs) - m * v.val (wslotSet E)) := by
    intro v
    have hterm : ∀ p ∈ ref,
        let e' : WeightedSlot Title :=
          { slot := p.1, refund := p.2.1,
            stat := (1 + (w_star / (1 - ∑ l : Title, p.2.1 l)) *
              ((if p.2.2 then (1 : ℝ) else 0) - m)) / 2 }
        wslotResidual e' * e'.stat * v.val e'.slot.toSet =
          ((1 - ∑ l : Title, p.2.1 l) / 2) * v.val p.1.toSet +
          (w_star / 2) * ((if p.2.2 then (1 : ℝ) else 0) * v.val p.1.toSet) -
          (w_star * m / 2) * v.val p.1.toSet := by
      intro p hp
      obtain ⟨e, he, hEq⟩ := href_mem p hp
      have hr_pos : 0 < 1 - ∑ l : Title, p.2.1 l := by
        have : w_star ≤ wslotResidual e := hres_lo e he
        unfold wslotResidual at this
        rw [← hEq] at this
        linarith
      dsimp only [wslotResidual]
      field_simp [hr_pos.ne']
      ring
    unfold wslotStatInt
    have hmap_eq : (E'.map fun e' => wslotResidual e' * e'.stat * v.val e'.slot.toSet) =
        (ref.map fun p =>
          ((1 - ∑ l : Title, p.2.1 l) / 2) * v.val p.1.toSet +
          (w_star / 2) * ((if p.2.2 then (1 : ℝ) else 0) * v.val p.1.toSet) -
          (w_star * m / 2) * v.val p.1.toSet) := by
      dsimp only [E', buildIndicatorUnspent, ref]
      rw [List.map_map]
      exact List.map_congr_left hterm
    rw [hmap_eq]
    have hsplit_sum : ∀ (xs : List (CakeSlot × (Title → ℝ) × Bool)),
        (xs.map fun p =>
          ((1 - ∑ l : Title, p.2.1 l) / 2) * v.val p.1.toSet +
          (w_star / 2) * ((if p.2.2 then (1 : ℝ) else 0) * v.val p.1.toSet) -
          (w_star * m / 2) * v.val p.1.toSet).sum =
        (xs.map fun p => ((1 - ∑ l : Title, p.2.1 l) / 2) * v.val p.1.toSet).sum +
        (w_star / 2) * ((xs.filter fun p => p.2.2).map fun p => v.val p.1.toSet).sum -
        (xs.map fun p => (w_star * m / 2) * v.val p.1.toSet).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          rw [List.map_cons, List.sum_cons, ih]
          by_cases hx : x.2.2 = true
          · simp [hx]; ring
          · have hxf : x.2.2 = false := Bool.eq_false_iff.mpr hx
            simp [hxf]; ring
    rw [hsplit_sum ref, href_sum v (fun g => (1 - ∑ l : Title, g l) / 2),
        href_sum v (fun _ => w_star * m / 2)]
    have h1_sum : (E.map fun e => ((1 - ∑ l : Title, e.refund l) / 2) * v.val e.slot.toSet).sum =
        wslotEffVal v E / 2 := by
      unfold wslotEffVal wslotResidual
      clear * -
      induction E with
      | nil => simp
      | cons e rest ih => simp [List.map_cons, List.sum_cons, ih]; ring
    have h2_pw : ((ref.filter fun p => p.2.2).map Prod.fst).Pairwise
        (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
      href_pw.sublist (List.filter_sublist.map Prod.fst)
    have h2_set : slotListSet ((ref.filter fun p => p.2.2).map Prod.fst) = slotListSet Xs := by
      rw [← href_true]; ext y; simp [slotListSet]
    have h2_sum : ((ref.filter fun p => p.2.2).map fun p => v.val p.1.toSet).sum =
        v.val (slotListSet Xs) := by
      have hv := val_slotListSet_eq_sum v _ h2_pw
      rw [h2_set, List.map_map] at hv
      exact hv.symm
    have h3_sum : (E.map fun e => (w_star * m / 2) * v.val e.slot.toSet).sum =
        (w_star * m / 2) * v.val (wslotSet E) := by
      unfold wslotSet
      rw [val_slotListSet_eq_sum v _ hpw, List.map_map]
      set c_m : ℝ := w_star * m / 2
      clear_value c_m
      clear * -
      induction E with
      | nil => simp
      | cons e rest ih =>
          rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
          dsimp only [Function.comp_apply]
          ring
    rw [h1_sum, h2_sum, h3_sum]
    ring
  refine ⟨by rwa [hE'_map_slot], hE'_set, hE'_eff, hE'_ref, hE'_mem, hE'_rnn, hE'_res, hE'_stat,
    hUa'_pos, hUb'_pos, ?_⟩
  -- Compute the effective mean difference between `a` and `b`!
  rw [hstat_formula va, hstat_formula vb, hE'_eff va, hE'_eff vb]
  have hqa_diff : va.val (slotListSet Xs) - m * va.val (wslotSet E) =
      ((qa - qb) / 2) * va.val (wslotSet E) := by
    have h1 : va.val (slotListSet Xs) = qa * va.val (wslotSet E) :=
      (div_mul_cancel₀ _ hva_pos.ne').symm
    rw [h1]; dsimp [m]; ring
  have hqb_diff : vb.val (slotListSet Xs) - m * vb.val (wslotSet E) =
      -((qa - qb) / 2) * vb.val (wslotSet E) := by
    have h1 : vb.val (slotListSet Xs) = qb * vb.val (wslotSet E) :=
      (div_mul_cancel₀ _ hvb_pos.ne').symm
    rw [h1]; dsimp [m]; ring
  rw [hqa_diff, hqb_diff]
  have hmean_a : (wslotEffVal va E / 2 + (w_star / 2) * (((qa - qb) / 2) * va.val (wslotSet E))) /
      wslotEffVal va E =
      1 / 2 + (w_star * (qa - qb) / 4) * (va.val (wslotSet E) / wslotEffVal va E) := by
    field_simp [hUa_pos.ne']; ring
  have hmean_b : (wslotEffVal vb E / 2 + (w_star / 2) * (-((qa - qb) / 2) * vb.val (wslotSet E))) /
      wslotEffVal vb E =
      1 / 2 - (w_star * (qa - qb) / 4) * (vb.val (wslotSet E) / wslotEffVal vb E) := by
    field_simp [hUb_pos.ne']; ring
  rw [hmean_a, hmean_b]
  have hdiff_eq : (1 / 2 + (w_star * (qa - qb) / 4) * (va.val (wslotSet E) / wslotEffVal va E)) -
      (1 / 2 - (w_star * (qa - qb) / 4) * (vb.val (wslotSet E) / wslotEffVal vb E)) =
      (w_star * (qa - qb) / 4) *
        (va.val (wslotSet E) / wslotEffVal va E + vb.val (wslotSet E) / wslotEffVal vb E) := by
    ring
  rw [hdiff_eq]
  have hrat_a : 1 ≤ va.val (wslotSet E) / wslotEffVal va E :=
    (one_le_div hUa_pos).mpr hUa_bounds.2
  have hrat_b : 1 ≤ vb.val (wslotSet E) / wslotEffVal vb E :=
    (one_le_div hUb_pos).mpr hUb_bounds.2
  have hrat_sum : 2 ≤ va.val (wslotSet E) / wslotEffVal va E + vb.val (wslotSet E) / wslotEffVal vb E :=
    by linarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < va.val (wslotSet E) / wslotEffVal va E +
    vb.val (wslotSet E) / wslotEffVal vb E),
    abs_div, abs_mul, abs_of_pos hw_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc w_star * |qa - qb| / 2
      = (w_star * |qa - qb| / 4) * 2 := by ring
    _ ≤ (w_star * |qa - qb| / 4) *
        (va.val (wslotSet E) / wslotEffVal va E + vb.val (wslotSet E) / wslotEffVal vb E) :=
        mul_le_mul_of_nonneg_left hrat_sum (by positivity)

/-! ### 3. Sorting Disjoint `CakeSlot`s & `WeightedSlot`s into Valid Half-Open `Chart`s -/

noncomputable def insertSlotSorted (s : CakeSlot) : List CakeSlot → List CakeSlot
  | [] => [s]
  | t :: ts => if s.leftEnd ≤ t.leftEnd then s :: t :: ts else t :: insertSlotSorted s ts

noncomputable def sortSlots : List CakeSlot → List CakeSlot
  | [] => []
  | s :: ss => insertSlotSorted s (sortSlots ss)

lemma perm_insertSlotSorted (s : CakeSlot) :
    ∀ (L : List CakeSlot), (insertSlotSorted s L).Perm (s :: L)
  | [] => List.Perm.refl _
  | t :: ts => by
      unfold insertSlotSorted
      split_ifs
      · exact List.Perm.refl _
      · exact ((perm_insertSlotSorted s ts).cons t).trans (List.Perm.swap s t ts)

lemma perm_sortSlots : ∀ (L : List CakeSlot), (sortSlots L).Perm L
  | [] => List.Perm.refl _
  | s :: ss => (perm_insertSlotSorted s (sortSlots ss)).trans ((perm_sortSlots ss).cons s)

lemma pairwise_le_insertSlotSorted (s : CakeSlot) :
    ∀ (L : List CakeSlot), L.Pairwise (fun a b => a.leftEnd ≤ b.leftEnd) →
      (insertSlotSorted s L).Pairwise (fun a b => a.leftEnd ≤ b.leftEnd)
  | [], _ => List.pairwise_singleton _ _
  | t :: ts, hpw => by
      obtain ⟨hhead, hts⟩ := List.pairwise_cons.mp hpw
      unfold insertSlotSorted
      split_ifs with hle
      · refine List.pairwise_cons.mpr ⟨fun u hu => ?_, hpw⟩
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact hle
        · exact hle.trans (hhead u hmem)
      · have hgt : t.leftEnd ≤ s.leftEnd := le_of_not_ge hle
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, pairwise_le_insertSlotSorted s ts hts⟩
        rcases List.mem_cons.mp ((perm_insertSlotSorted s ts).mem_iff.mp hu) with rfl | hmem
        · exact hgt
        · exact hhead u hmem

lemma pairwise_le_sortSlots :
    ∀ (L : List CakeSlot), (sortSlots L).Pairwise (fun a b => a.leftEnd ≤ b.leftEnd)
  | [] => List.Pairwise.nil
  | s :: ss => pairwise_le_insertSlotSorted s (sortSlots ss) (pairwise_le_sortSlots ss)

/-- Convert any pairwise-disjoint `List CakeSlot` into a sorted valid half-open `Chart` `[a_k, b_k)`. -/
noncomputable def slotsToValidChart (L : List CakeSlot) : Chart :=
  ⟨(sortSlots (L.filter fun s => decide (s.leftEnd < s.rightEnd))).map
    fun s => ⟨s.leftEnd, s.rightEnd, false⟩⟩

lemma slotsToValidChart_valid {L : List CakeSlot}
    (hpw : L.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) :
    (slotsToValidChart L).Valid := by
  set L_pos := L.filter fun s => decide (s.leftEnd < s.rightEnd)
  set S_ord := sortSlots L_pos
  have hpw_pos : L_pos.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    hpw.sublist List.filter_sublist
  have hpw_disj : S_ord.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    hpw_pos.perm (perm_sortSlots L_pos).symm (by
      intro a b h
      exact Disjoint.symm h)
  have hpw_le : S_ord.Pairwise (fun a b => a.leftEnd ≤ b.leftEnd) :=
    pairwise_le_sortSlots L_pos
  have hpos_all : ∀ s ∈ S_ord, s.leftEnd < s.rightEnd := by
    intro s hs
    have hm : s ∈ L_pos := (perm_sortSlots L_pos).mem_iff.mp hs
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  refine ⟨?_, ?_⟩
  · intro seg hseg
    rcases List.mem_map.mp hseg with ⟨s, _, rfl⟩
    exact ⟨s.hLeft, s.hLe, s.hRight⟩
  · change ((S_ord.map fun s => (⟨s.leftEnd, s.rightEnd, false⟩ : ChartSeg))).Pairwise
      ChartSeg.Precedes
    rw [List.pairwise_map]
    suffices hgen : ∀ (xs : List CakeSlot),
        xs.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
        xs.Pairwise (fun a b => a.leftEnd ≤ b.leftEnd) →
        (∀ s ∈ xs, s.leftEnd < s.rightEnd) →
        xs.Pairwise (fun a b =>
          ChartSeg.Precedes ⟨a.leftEnd, a.rightEnd, false⟩ ⟨b.leftEnd, b.rightEnd, false⟩) from
      hgen S_ord hpw_disj hpw_le hpos_all
    intro xs
    induction xs with
    | nil => intros; exact List.Pairwise.nil
    | cons s rest ih =>
        intro h_disj h_le h_pos
        obtain ⟨hd_head, hd_rest⟩ := List.pairwise_cons.mp h_disj
        obtain ⟨hle_head, hle_rest⟩ := List.pairwise_cons.mp h_le
        refine List.pairwise_cons.mpr ⟨fun t ht => ?_,
          ih hd_rest hle_rest (fun u hu => h_pos u (List.mem_cons_of_mem s hu))⟩
        have hs_lt : s.leftEnd < s.rightEnd := h_pos s List.mem_cons_self
        have ht_lt : t.leftEnd < t.rightEnd := h_pos t (List.mem_cons_of_mem s ht)
        have hst_le : s.leftEnd ≤ t.leftEnd := hle_head t ht
        have hdis : Disjoint s.toSet t.toSet := hd_head t ht
        have hsr_le_tl : s.rightEnd ≤ t.leftEnd := by
          by_contra hnot
          have htl_lt : t.leftEnd < s.rightEnd := lt_of_not_ge hnot
          let m := min s.rightEnd t.rightEnd
          have hms : m ∈ s.toSet := ⟨lt_of_le_of_lt hst_le (lt_min htl_lt ht_lt), min_le_left _ _⟩
          have hmt : m ∈ t.toSet := ⟨lt_min htl_lt ht_lt, min_le_right _ _⟩
          exact Set.disjoint_left.mp hdis hms hmt
        rcases lt_or_eq_of_le hsr_le_tl with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, rfl⟩

lemma slotsToValidChart_toSet (L : List CakeSlot) :
    (slotsToValidChart L).toSet = ⋃ S ∈ L, (slotToChart S).toSet := by
  set L_pos := L.filter fun s => decide (s.leftEnd < s.rightEnd)
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    simp only [slotsToValidChart, Chart.toSet, List.mem_map, Set.mem_iUnion] at hx
    rcases hx with ⟨seg, ⟨S, hS, rfl⟩, hx⟩
    have hS_pos : S ∈ L_pos := (perm_sortSlots L_pos).mem_iff.mp hS
    obtain ⟨hSL, _⟩ := List.mem_filter.mp hS_pos
    refine ⟨S, hSL, ?_⟩
    rw [slotToChart_toSet]
    simpa [ChartSeg.toSet] using hx
  · rintro ⟨S, hSL, hx⟩
    rw [slotToChart_toSet] at hx
    have hlt : S.leftEnd < S.rightEnd := lt_of_le_of_lt hx.1 hx.2
    have hS_pos : S ∈ L_pos := List.mem_filter.mpr ⟨hSL, decide_eq_true hlt⟩
    have hS_ord : S ∈ sortSlots L_pos := (perm_sortSlots L_pos).mem_iff.mpr hS_pos
    simp only [slotsToValidChart, Chart.toSet, List.mem_map, Set.mem_iUnion]
    exact ⟨⟨S.leftEnd, S.rightEnd, false⟩, ⟨S, hS_ord, rfl⟩, by simpa [ChartSeg.toSet] using hx⟩

lemma slotsToValidChart_subset_Ico (L : List CakeSlot) :
    (slotsToValidChart L).toSet ⊆ Set.Ico 0 1 := by
  rw [slotsToValidChart_toSet]
  refine Set.iUnion₂_subset fun S _ => slotToChart_subset_Ico S

lemma slotsToValidChart_val (v : CakeValuation) {L : List CakeSlot}
    (hpw : L.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) :
    v.val (slotsToValidChart L).toSet = v.val (slotListSet L) := by
  have hval_chart := (slotsToValidChart_valid hpw).val_toSet v
  rw [hval_chart, val_slotListSet_eq_sum v L hpw]
  set L_pos := L.filter fun s => decide (s.leftEnd < s.rightEnd)
  have hmap : ((slotsToValidChart L).segs.map fun seg => v.val seg.toSet) =
      ((sortSlots L_pos).map fun S => v.val S.toSet) := by
    simp only [slotsToValidChart, List.map_map]
    refine List.map_congr_left fun S _ => ?_
    change v.val (⟨S.leftEnd, S.rightEnd, false⟩ : ChartSeg).toSet = v.val S.toSet
    rw [(⟨S.leftEnd, S.rightEnd, false⟩ : ChartSeg).val_toSet v S.hLe,
      CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc v S.hLe]
  rw [hmap, ((perm_sortSlots L_pos).map (fun S => v.val S.toSet)).sum_eq]
  clear hmap hval_chart hpw
  induction L with
  | nil => simp [L_pos]
  | cons S rest ih =>
      dsimp only [L_pos]
      by_cases hlt : S.leftEnd < S.rightEnd
      · simp [hlt, ih]
      · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
        have hv0 : v.val S.toSet = 0 := by simp [CakeSlot.toSet, heq]
        simp [hlt, hv0, ih]

noncomputable def insertWSlotSorted {Title : Type} (e : WeightedSlot Title) :
    List (WeightedSlot Title) → List (WeightedSlot Title)
  | [] => [e]
  | t :: ts => if e.slot.leftEnd ≤ t.slot.leftEnd then e :: t :: ts else t :: insertWSlotSorted e ts

noncomputable def sortWSlots {Title : Type} :
    List (WeightedSlot Title) → List (WeightedSlot Title)
  | [] => []
  | e :: es => insertWSlotSorted e (sortWSlots es)

lemma map_slot_insertWSlotSorted {Title : Type} (e : WeightedSlot Title) :
    ∀ (L : List (WeightedSlot Title)),
      (insertWSlotSorted e L).map WeightedSlot.slot =
        insertSlotSorted e.slot (L.map WeightedSlot.slot)
  | [] => rfl
  | t :: ts => by
      unfold insertWSlotSorted insertSlotSorted
      by_cases h : e.slot.leftEnd ≤ t.slot.leftEnd <;>
        simp [h, map_slot_insertWSlotSorted e ts]

lemma map_slot_sortWSlots {Title : Type} :
    ∀ (L : List (WeightedSlot Title)),
      (sortWSlots L).map WeightedSlot.slot = sortSlots (L.map WeightedSlot.slot)
  | [] => rfl
  | e :: es => by
      simp [sortWSlots, sortSlots, map_slot_insertWSlotSorted, map_slot_sortWSlots es]

lemma perm_insertWSlotSorted {Title : Type} (e : WeightedSlot Title) :
    ∀ (L : List (WeightedSlot Title)), (insertWSlotSorted e L).Perm (e :: L)
  | [] => List.Perm.refl _
  | t :: ts => by
      unfold insertWSlotSorted
      split_ifs
      · exact List.Perm.refl _
      · exact ((perm_insertWSlotSorted e ts).cons t).trans (List.Perm.swap e t ts)

lemma perm_sortWSlots {Title : Type} :
    ∀ (L : List (WeightedSlot Title)), (sortWSlots L).Perm L
  | [] => List.Perm.refl _
  | e :: es => (perm_insertWSlotSorted e (sortWSlots es)).trans ((perm_sortWSlots es).cons e)

/-- Sorted positive `WeightedSlot` list with `{1} = [1, 1]` appended at the right end (carrying
zero refund and zero statistic so `1 - ∑ g = 1 ≥ r_*` and `Q = 0 ∈ [0, 1]`), giving a complete
`Chart.Valid` unspent account on `[0, 1]` when combined with title grants! -/
noncomputable def sortedPosWSlots {Title : Type} (E : List (WeightedSlot Title)) :
    List (WeightedSlot Title) :=
  sortWSlots (E.filter fun e => decide (e.slot.leftEnd < e.slot.rightEnd))

noncomputable def wslotsChartWithOne {Title : Type} (E : List (WeightedSlot Title)) : Chart :=
  appendPointOne (slotsToValidChart (E.map WeightedSlot.slot))

lemma filter_map_slot_eq {Title : Type} (E : List (WeightedSlot Title)) :
    (E.filter fun e => decide (e.slot.leftEnd < e.slot.rightEnd)).map WeightedSlot.slot =
      (E.map WeightedSlot.slot).filter (fun s => decide (s.leftEnd < s.rightEnd)) := by
  induction E with
  | nil => rfl
  | cons e rest ih =>
      by_cases h : e.slot.leftEnd < e.slot.rightEnd <;> simp [h, ih]

lemma sortedPosWSlots_length_add_one_eq {Title : Type} (E : List (WeightedSlot Title)) :
    (sortedPosWSlots E).length + 1 = (wslotsChartWithOne E).segs.length := by
  unfold wslotsChartWithOne appendPointOne slotsToValidChart sortedPosWSlots
  have hlen := congrArg List.length (map_slot_sortWSlots
    (E.filter fun e => decide (e.slot.leftEnd < e.slot.rightEnd)))
  rw [List.length_map, filter_map_slot_eq E] at hlen
  simp [hlen]

noncomputable def wslotsRefundWithOne {Title : Type}
    (E : List (WeightedSlot Title)) (l : Title) : StepFn (wslotsChartWithOne E) :=
  fun r =>
    if hr : r.val < (sortedPosWSlots E).length then
      ((sortedPosWSlots E)[r.val]'hr).refund l
    else
      0

noncomputable def wslotsStatWithOne {Title : Type}
    (E : List (WeightedSlot Title)) : StepFn (wslotsChartWithOne E) :=
  fun r =>
    if hr : r.val < (sortedPosWSlots E).length then
      ((sortedPosWSlots E)[r.val]'hr).stat
    else
      0

lemma stepIntegral_wslotsWithOne {Title : Type}
    (v : CakeValuation) (E : List (WeightedSlot Title))
    (f : WeightedSlot Title → ℝ) (c_last : ℝ) :
    stepIntegral (wslotsChartWithOne E)
      (fun r => if hr : r.val < (sortedPosWSlots E).length then
        f ((sortedPosWSlots E)[r.val]'hr) else c_last) v =
      (E.map fun e => f e * v.val e.slot.toSet).sum := by
  set C := wslotsChartWithOne E
  set L := sortedPosWSlots E
  have hsegs_eq : C.segs =
      (L.map fun e => (⟨e.slot.leftEnd, e.slot.rightEnd, false⟩ : ChartSeg)) ++
        [⟨1, 1, true⟩] := by
    dsimp [C, L, wslotsChartWithOne, appendPointOne, slotsToValidChart, sortedPosWSlots]
    rw [← filter_map_slot_eq E, ← map_slot_sortWSlots, List.map_map]
    rfl
  let ws : List ℝ := (L.map f) ++ [c_last]
  have hws_len : ws.length = C.segs.length := by
    simp [ws, hsegs_eq]
  have hfn_eq : (fun r : Fin C.segs.length =>
      if hr : r.val < L.length then f (L[r.val]'hr) else c_last) =
      (fun r : Fin C.segs.length => ws.get (r.cast hws_len.symm)) := by
    funext r
    by_cases hr : r.val < L.length
    · have h1 : r.val < (L.map f).length := by simpa using hr
      simp only [hr, ↓reduceDIte, List.get_eq_getElem, Fin.val_cast]
      rw [List.getElem_append_left h1, List.getElem_map]
    · have hge : (L.map f).length ≤ r.val := by simp; omega
      simp only [hr, ↓reduceDIte, List.get_eq_getElem, Fin.val_cast]
      rw [List.getElem_append_right hge]
      have hsing : ∀ (i : ℕ) (hi : i < [c_last].length), [c_last][i]'hi = c_last := by
        intro i hi
        cases i with
        | zero => rfl
        | succ _ => simp at hi
      exact (hsing _ _).symm
  rw [hfn_eq, ← zipWith_mul_eq_stepIntegral C ws hws_len v]
  dsimp only [ws]
  rw [hsegs_eq, List.map_append]
  have hlen_L : (L.map f).length =
      ((L.map fun e => (⟨e.slot.leftEnd, e.slot.rightEnd, false⟩ : ChartSeg)).map
        fun u => v.val u.toSet).length := by simp
  rw [List.zipWith_append hlen_L, List.sum_append]
  have hlast0 : (List.zipWith (· * ·) [c_last]
      ([⟨1, 1, true⟩].map fun (u : ChartSeg) => v.val u.toSet)).sum = 0 := by
    simp [ChartSeg.toSet]
  rw [hlast0, add_zero]
  have hzip_L : (List.zipWith (· * ·) (L.map f)
      ((L.map fun e => (⟨e.slot.leftEnd, e.slot.rightEnd, false⟩ : ChartSeg)).map
        fun u => v.val u.toSet)).sum =
      (L.map fun e => f e * v.val e.slot.toSet).sum := by
    clear * -
    induction L with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
        congr 2
        rw [(⟨hd.slot.leftEnd, hd.slot.rightEnd, false⟩ : ChartSeg).val_toSet v hd.slot.hLe,
          CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc v hd.slot.hLe]
  rw [hzip_L]
  dsimp only [L, sortedPosWSlots]
  rw [((perm_sortWSlots _).map (fun e => f e * v.val e.slot.toSet)).sum_eq]
  clear * -
  induction E with
  | nil => simp
  | cons e rest ih =>
      by_cases hlt : e.slot.leftEnd < e.slot.rightEnd
      · simp [hlt, ih]
      · have heq : e.slot.leftEnd = e.slot.rightEnd := le_antisymm e.slot.hLe (le_of_not_gt hlt)
        have hv0 : v.val e.slot.toSet = 0 := by simp [CakeSlot.toSet, heq]
        simp [hlt, hv0, ih]

/-! ### 4. `cutConsecutiveSubslots`, `recutSlotPool`, `settleSingleReserveSlot`, & `payClosedComparisonsSlot` -/

/-- Cut a single `CakeSlot` `S` into `m ≥ 1` consecutive sub-`CakeSlot`s of prescribed nonnegative
measures `q : Fin m → ℝ` in `V r` (`∑ t, q t = (V r).val S.toSet`), using `m - 1` cut queries and
producing an `IsConsecutiveShellPartition hm S out`. -/
noncomputable def cutConsecutiveSubslots {n : ℕ} (r : Fin n) :
    (m : ℕ) → (hm : 1 ≤ m) → CakeSlot → (Fin m → ℝ) → RWTree n (Fin m → CakeSlot)
  | 0, hm, _, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _, S, _ => .pure (fun _ => S)
  | m + 2, _, S, q =>
      let q0 := q 0
      (if q0 ≤ 0 then .pure S.leftEnd else RWTree.cut r S.leftEnd q0 RWTree.pure).bind fun y =>
        let head := S.prefixAt y
        let tail := S.suffixAt y
        (cutConsecutiveSubslots r (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) tail
          (fun j => q j.succ)).map fun rest idx =>
            Fin.cases head rest idx

theorem cutConsecutiveSubslots_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n) :
    ∀ (m : ℕ) (hm : 1 ≤ m) (S : CakeSlot) (q : Fin m → ℝ),
      (∀ t : Fin m, 0 ≤ q t) →
      ∑ t : Fin m, q t = (V r).val S.toSet →
      RWTree.Spec V
        (fun out =>
          IsConsecutiveShellPartition hm S out ∧
          (⋃ t : Fin m, (out t).toSet) = S.toSet ∧
          ∀ t : Fin m, (V r).val (out t).toSet = q t)
        (m - 1)
        (cutConsecutiveSubslots r m hm S q)
  | 0, hm, _, _, _, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, hm, S, q, _, hsum => by
      dsimp [cutConsecutiveSubslots]
      refine .pure ⟨?_, ?_, ?_⟩
      · refine {
          hFirstLeft := rfl
          hAdj := fun a ha => absurd ha (by omega)
          hLastRight := rfl
        }
      · ext x; simp
      · intro t
        have ht0 : t = 0 := Subsingleton.elim t 0
        rw [ht0]
        have h1 : (∑ u : Fin 1, q u) = q 0 := Fin.sum_univ_one q
        linarith
  | m + 2, hm, S, q, hq_nn, hsum => by
      dsimp [cutConsecutiveSubslots]
      have hsum_split : q 0 + ∑ j : Fin (m + 1), q j.succ = (V r).val S.toSet := by
        rw [← Fin.sum_univ_succ, hsum]
      have hrest_nn : 0 ≤ ∑ j : Fin (m + 1), q j.succ :=
        Finset.sum_nonneg fun j _ => hq_nn j.succ
      have hq0_le : q 0 ≤ (V r).val S.toSet := by linarith
      have hS_le_Icc : (V r).val S.toSet ≤ (V r).val (Set.Icc S.leftEnd 1) :=
        (V r).val_mono (fun x hx => ⟨hx.1.le, hx.2.trans S.hRight⟩)
      have hhead_spec :
          RWTree.Spec V
            (fun y => S.leftEnd ≤ y ∧ y ≤ 1 ∧ (V r).val (S.prefixAt y).toSet = q 0)
            1
            (if q 0 ≤ 0 then .pure S.leftEnd else RWTree.cut r S.leftEnd (q 0) RWTree.pure) := by
        split_ifs with hle0
        · have hq0_eq : q 0 = 0 := le_antisymm hle0 (hq_nn 0)
          refine (RWTree.Spec.pure ⟨le_rfl, S.hLe.trans S.hRight, ?_⟩).mono_budget (Nat.zero_le 1)
          have hpref : (S.prefixAt S.leftEnd).toSet = ∅ := by
            simp [CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.clamp, S.hLe]
          rw [hpref, CakeValuation.val_empty, hq0_eq]
        · have hq0_pos : 0 < q 0 := lt_of_not_ge hle0
          refine RWTree.Spec.cut (S.hLeft) (S.hLe.trans S.hRight) hq0_pos.le
            (hq0_le.trans hS_le_Icc) fun y hSy hy1 hval => .pure ⟨hSy, hy1, ?_⟩
          have hclamp : S.clamp y = min y S.rightEnd := by
            unfold CakeSlot.clamp
            exact max_eq_right (le_min hSy S.hLe)
          by_cases hyR : y ≤ S.rightEnd
          · have hc : S.clamp y = y := by rw [hclamp, min_eq_left hyR]
            change (V r).val (Set.Ioc S.leftEnd (S.clamp y)) = q 0
            rw [hc, LastScale.val_Ioc_eq_val_Icc (V r) hSy, hval]
          · have hRy : S.rightEnd ≤ y := le_of_not_ge hyR
            have hc : S.clamp y = S.rightEnd := by rw [hclamp, min_eq_right hRy]
            change (V r).val (Set.Ioc S.leftEnd (S.clamp y)) = q 0
            rw [hc]
            apply le_antisymm _ hq0_le
            rw [← hval, ← LastScale.val_Ioc_eq_val_Icc (V r) hSy]
            exact (V r).val_mono (Set.Ioc_subset_Ioc le_rfl hRy)
      have hbud : 1 + ((m + 1) - 1) ≤ (m + 2) - 1 := by omega
      refine (hhead_spec.bind fun y ⟨hSy, _, hhead_val⟩ => ?_).mono_budget hbud
      set head := S.prefixAt y
      set tail := S.suffixAt y
      have hsplit_val : (V r).val head.toSet + (V r).val tail.toSet = (V r).val S.toSet := by
        rw [← (V r).val_union_disjoint (cakeSlot_prefix_suffix_disjoint S y) tail.measurableSet,
          cakeSlot_prefix_suffix_union S y]
      have htail_sum : ∑ j : Fin (m + 1), q j.succ = (V r).val tail.toSet := by linarith
      have ih := cutConsecutiveSubslots_spec V r (m + 1)
        (Nat.succ_le_succ (Nat.zero_le m)) tail (fun j => q j.succ)
        (fun j => hq_nn j.succ) htail_sum
      refine ih.map fun rest ⟨hpart_rest, hunion_rest, hval_rest⟩ => ?_
      let out : Fin (m + 2) → CakeSlot := fun idx => Fin.cases head rest idx
      refine ⟨?_, ?_, ?_⟩
      · refine {
          hFirstLeft := rfl
          hAdj := fun a ha => by
            cases a with
            | zero =>
                change head.rightEnd = (rest ⟨0, Nat.succ_pos m⟩).leftEnd
                rw [hpart_rest.hFirstLeft]
                rfl
            | succ a' =>
                have ha' : a' + 1 < m + 1 := Nat.lt_of_succ_lt_succ ha
                exact hpart_rest.hAdj a' ha'
          hLastRight := by
            have hlast : (⟨(m + 2) - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin (m + 2)) =
                (⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_le_succ (Nat.zero_le m)) Nat.zero_lt_one⟩ :
                  Fin (m + 1)).succ := by
              ext; dsimp
            change (out ⟨(m + 2) - 1, _⟩).rightEnd = S.rightEnd
            rw [hlast]
            change (rest ⟨(m + 1) - 1, _⟩).rightEnd = S.rightEnd
            rw [hpart_rest.hLastRight]
            rfl
        }
      · ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨idx, hx⟩
          rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
          · rw [← cakeSlot_prefix_suffix_union S y]
            exact Or.inl hx
          · rw [← cakeSlot_prefix_suffix_union S y]
            refine Or.inr ?_
            rw [← hunion_rest, Set.mem_iUnion]
            exact ⟨j, hx⟩
        · intro hx
          rw [← cakeSlot_prefix_suffix_union S y] at hx
          rcases hx with hxH | hxT
          · exact ⟨0, hxH⟩
          · rw [← hunion_rest, Set.mem_iUnion] at hxT
            rcases hxT with ⟨j, hxj⟩
            exact ⟨j.succ, hxj⟩
      · intro idx
        rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
        · exact hhead_val
        · exact hval_rest j

/-- Evaluate a list of `CakeSlot`s sequentially in reader `r`. -/
noncomputable def evalSlotsWithVals {n : ℕ} (r : Fin n) :
    List CakeSlot → RWTree n (List (CakeSlot × ℝ))
  | [] => .pure []
  | S :: rest =>
      (RWTree.eval r S.leftEnd S.rightEnd fun vS =>
        (evalSlotsWithVals r rest).map fun wrest => (S, vS) :: wrest)

lemma evalSlotsWithVals_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n) :
    ∀ (pool : List CakeSlot),
      RWTree.Spec V
        (fun wpool =>
          wpool.map Prod.fst = pool ∧
          ∀ p ∈ wpool, p.2 = (V r).val p.1.toSet)
        pool.length
        (evalSlotsWithVals r pool)
  | [] => .pure ⟨rfl, fun _ h => nomatch h⟩
  | S :: rest => by
      dsimp [evalSlotsWithVals]
      refine .eval S.hLeft S.hLe S.hRight ?_
      refine (evalSlotsWithVals_spec V r rest).map fun wrest h => ?_
      refine ⟨by simp [h.1], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact (LastScale.val_Ioc_eq_val_Icc (V r) S.hLe).symm
      · exact h.2 p hmem

/-- Fill one quota `q ≥ 0` from a weighted `CakeSlot` pool using at most `1` cut query. -/
noncomputable def fillOneSlotQuota {n : ℕ} (r : Fin n) :
    ℝ → List (CakeSlot × ℝ) → RWTree n (List CakeSlot × List (CakeSlot × ℝ))
  | _, [] => .pure ([], [])
  | q, (S, vS) :: rest =>
      if q ≤ 0 then
        .pure ([], (S, vS) :: rest)
      else if q < vS then
        RWTree.cut r S.leftEnd q fun x =>
          .pure ([S.prefixAt x], (S.suffixAt x, vS - q) :: rest)
      else
        (fillOneSlotQuota r (q - vS) rest).map fun res => (S :: res.1, res.2)

private lemma fillOneSlotQuota_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n) :
    ∀ (wpool : List (CakeSlot × ℝ)) (q : ℝ),
      0 ≤ q →
      q ≤ (wpool.map Prod.snd).sum →
      (∀ p ∈ wpool, p.2 = (V r).val p.1.toSet) →
      (wpool.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
      RWTree.Spec V
        (fun res =>
          res.1.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
          (res.2.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
          Disjoint (slotListSet res.1) (slotListSet (res.2.map Prod.fst)) ∧
          slotListSet res.1 ∪ slotListSet (res.2.map Prod.fst) =
            slotListSet (wpool.map Prod.fst) ∧
          (∀ p ∈ res.2, p.2 = (V r).val p.1.toSet) ∧
          (V r).val (slotListSet res.1) = q ∧
          (res.1.length - 1) + res.2.length ≤ wpool.length)
        1
        (fillOneSlotQuota r q wpool)
  | [], q, hq0, hq_le, _, _ => by
      simp only [List.map_nil, List.sum_nil] at hq_le
      have hq_eq : q = 0 := le_antisymm hq_le hq0
      subst hq_eq
      dsimp [fillOneSlotQuota]
      refine (RWTree.Spec.pure ⟨List.Pairwise.nil, List.Pairwise.nil, ?_, ?_, ?_, ?_, ?_⟩).mono_budget
        (Nat.zero_le 1)
      · simp [slotListSet_nil]
      · simp
      · intro _ h; nomatch h
      · simp [slotListSet_nil]
      · simp
  | (S, vS) :: rest, q, hq0, hq_le, hvals, hpw => by
      dsimp [fillOneSlotQuota]
      have hvS : vS = (V r).val S.toSet := hvals (S, vS) List.mem_cons_self
      have hvals_rest : ∀ p ∈ rest, p.2 = (V r).val p.1.toSet :=
        fun p hp => hvals p (List.mem_cons_of_mem _ hp)
      obtain ⟨hhead_disj, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hdisj_S_rest : Disjoint S.toSet (slotListSet (rest.map Prod.fst)) := by
        rw [Set.disjoint_left]
        intro x hxS hxr
        simp only [slotListSet, Set.mem_iUnion] at hxr
        rcases hxr with ⟨T, hT, hxT⟩
        exact Set.disjoint_left.mp (hhead_disj T hT) hxS hxT
      split_ifs with hle0 hlt
      · have hq_eq : q = 0 := le_antisymm hle0 hq0
        subst hq_eq
        refine (RWTree.Spec.pure ⟨List.Pairwise.nil, hpw, ?_, by simp, hvals,
          by simp [slotListSet_nil], by simp⟩).mono_budget (Nat.zero_le 1)
        simp [slotListSet_nil]
      · have hq_pos : 0 < q := lt_of_not_ge hle0
        have hS_le_Icc : (V r).val S.toSet ≤ (V r).val (Set.Icc S.leftEnd 1) :=
          (V r).val_mono (fun x hx => ⟨hx.1.le, hx.2.trans S.hRight⟩)
        have hq_Icc : q ≤ (V r).val (Set.Icc S.leftEnd 1) :=
          (le_of_lt (hvS ▸ hlt)).trans hS_le_Icc
        refine RWTree.Spec.cut S.hLeft (S.hLe.trans S.hRight) hq_pos.le hq_Icc
          fun x hSx hx1 hval => .pure ?_
        set P := S.prefixAt x
        set R := S.suffixAt x
        have hP_val : (V r).val P.toSet = q := by
          have hclamp : S.clamp x = min x S.rightEnd := by
            unfold CakeSlot.clamp; exact max_eq_right (le_min hSx S.hLe)
          by_cases hxR : x ≤ S.rightEnd
          · have hc : S.clamp x = x := by rw [hclamp, min_eq_left hxR]
            change (V r).val (Set.Ioc S.leftEnd (S.clamp x)) = q
            rw [hc, LastScale.val_Ioc_eq_val_Icc (V r) hSx, hval]
          · have hRx : S.rightEnd ≤ x := le_of_not_ge hxR
            have hc : S.clamp x = S.rightEnd := by rw [hclamp, min_eq_right hRx]
            change (V r).val (Set.Ioc S.leftEnd (S.clamp x)) = q
            rw [hc]
            apply le_antisymm _ (hvS ▸ hlt.le)
            rw [← hval, ← LastScale.val_Ioc_eq_val_Icc (V r) hSx]
            exact (V r).val_mono (Set.Ioc_subset_Ioc le_rfl hRx)
        have hPR_disj : Disjoint P.toSet R.toSet := cakeSlot_prefix_suffix_disjoint S x
        have hPR_union : P.toSet ∪ R.toSet = S.toSet := cakeSlot_prefix_suffix_union S x
        have hP_sub : P.toSet ⊆ S.toSet := by rw [← hPR_union]; exact Set.subset_union_left
        have hR_sub : R.toSet ⊆ S.toSet := by rw [← hPR_union]; exact Set.subset_union_right
        have hR_val : vS - q = (V r).val R.toSet := by
          have hsum : (V r).val P.toSet + (V r).val R.toSet = (V r).val S.toSet := by
            rw [← (V r).val_union_disjoint hPR_disj R.measurableSet, hPR_union]
          linarith
        refine ⟨List.pairwise_singleton _ _,
          List.pairwise_cons.mpr ⟨fun T hT => (hhead_disj T hT).mono_left hR_sub, hpw_rest⟩,
          ?_, ?_, ?_, by simp [hP_val], by simp⟩
        · rw [slotListSet_singleton, List.map_cons, slotListSet_cons]
          exact Disjoint.union_right hPR_disj (hdisj_S_rest.mono_left hP_sub)
        · rw [slotListSet_singleton, List.map_cons, slotListSet_cons, ← Set.union_assoc,
            hPR_union, List.map_cons, slotListSet_cons]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hR_val
          · exact hvals_rest p hmem
      · have hvS_le_q : vS ≤ q := le_of_not_gt hlt
        have hq'_nn : 0 ≤ q - vS := sub_nonneg.mpr hvS_le_q
        have hq'_le : q - vS ≤ (rest.map Prod.snd).sum := by
          simp only [List.map_cons, List.sum_cons] at hq_le
          linarith
        have ih := fillOneSlotQuota_spec V r rest (q - vS) hq'_nn hq'_le hvals_rest hpw_rest
        refine ih.map fun res ⟨hpw1, hpw2, hd12, hunion, hvals2, hval1, hlen⟩ => ?_
        have hsub1 : slotListSet res.1 ⊆ slotListSet (rest.map Prod.fst) := by
          rw [← hunion]; exact Set.subset_union_left
        have hsub2 : slotListSet (res.2.map Prod.fst) ⊆ slotListSet (rest.map Prod.fst) := by
          rw [← hunion]; exact Set.subset_union_right
        have hd_S1 : Disjoint S.toSet (slotListSet res.1) := hdisj_S_rest.mono_right hsub1
        have hd_S2 : Disjoint S.toSet (slotListSet (res.2.map Prod.fst)) :=
          hdisj_S_rest.mono_right hsub2
        refine ⟨List.pairwise_cons.mpr ⟨fun T hT => hd_S1.mono_right
            (fun y hy => by simp only [slotListSet, Set.mem_iUnion]; exact ⟨T, hT, hy⟩), hpw1⟩,
          hpw2,
          by rw [slotListSet_cons]; exact Disjoint.union_left hd_S2 hd12,
          by rw [slotListSet_cons, Set.union_assoc, hunion, List.map_cons, slotListSet_cons],
          hvals2,
          by rw [slotListSet_cons, (V r).val_union_disjoint hd_S1 (measurableSet_slotListSet res.1),
            ← hvS, hval1]; ring,
          ?_⟩
        cases hres1 : res.1 with
        | nil =>
            rw [hres1] at hlen
            simp at hlen ⊢
            omega
        | cons _ _ =>
            rw [hres1] at hlen
            simp at hlen ⊢
            omega

/-- Fill a list of quotas sequentially from a weighted `CakeSlot` pool. -/
noncomputable def fillSlotQuotas {n : ℕ} (r : Fin n) :
    List ℝ → List (CakeSlot × ℝ) → RWTree n (List (List CakeSlot) × List (CakeSlot × ℝ))
  | [], wpool => .pure ([], wpool)
  | q :: qs, wpool =>
      (fillOneSlotQuota r q wpool).bind fun (taken, rem) =>
        (fillSlotQuotas r qs rem).map fun (restGrants, finalRem) =>
          (taken :: restGrants, finalRem)

private lemma fillSlotQuotas_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n) :
    ∀ (qs : List ℝ) (wpool : List (CakeSlot × ℝ)),
      (∀ q ∈ qs, 0 ≤ q) →
      qs.sum ≤ (wpool.map Prod.snd).sum →
      (∀ p ∈ wpool, p.2 = (V r).val p.1.toSet) →
      (wpool.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
      RWTree.Spec V
        (fun res =>
          res.1.length = qs.length ∧
          (∀ L ∈ res.1, L.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
          (res.2.map Prod.fst).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
          res.1.Pairwise (fun L₁ L₂ => Disjoint (slotListSet L₁) (slotListSet L₂)) ∧
          (∀ L ∈ res.1, Disjoint (slotListSet L) (slotListSet (res.2.map Prod.fst))) ∧
          (⋃ L ∈ res.1, slotListSet L) ∪ slotListSet (res.2.map Prod.fst) =
            slotListSet (wpool.map Prod.fst) ∧
          res.1.map (fun L => (V r).val (slotListSet L)) = qs ∧
          (V r).val (slotListSet (res.2.map Prod.fst)) = (wpool.map Prod.snd).sum - qs.sum ∧
          (res.1.map fun L => L.length - 1).sum + res.2.length ≤ wpool.length)
        qs.length
        (fillSlotQuotas r qs wpool)
  | [], wpool, _, _, hvals, hpw => by
      dsimp [fillSlotQuotas]
      refine .pure ⟨rfl, ?_, hpw, List.Pairwise.nil, ?_, by simp, rfl, ?_, by simp⟩
      · intro _ h; nomatch h
      · intro _ h; nomatch h
      · rw [val_slotListSet_eq_sum (V r) _ hpw, List.map_map, sub_zero]
        congr 1
        exact List.map_congr_left fun p hp => (hvals p hp).symm
  | q :: qs, wpool, hqs_nn, hsum_le, hvals, hpw => by
      dsimp [fillSlotQuotas]
      rw [Nat.add_comm qs.length 1]
      have hq_nn : 0 ≤ q := hqs_nn q List.mem_cons_self
      have hqs_rest_nn : ∀ q' ∈ qs, 0 ≤ q' := fun q' hq' => hqs_nn q' (List.mem_cons_of_mem q hq')
      have hqs_sum_nn : 0 ≤ qs.sum := List.sum_nonneg hqs_rest_nn
      have hq_le_pool : q ≤ (wpool.map Prod.snd).sum := by
        simp only [List.sum_cons] at hsum_le; linarith
      refine (fillOneSlotQuota_spec V r wpool q hq_nn hq_le_pool hvals hpw).bind
        fun ⟨taken, rem⟩ ⟨hpw_t, hpw_rem, hd_t_rem, hunion_t, hvals_rem, hval_t, hlen_t⟩ => ?_
      dsimp only at hpw_t hpw_rem hd_t_rem hunion_t hvals_rem hval_t hlen_t
      have hpool_sum : (wpool.map Prod.snd).sum = (V r).val (slotListSet (wpool.map Prod.fst)) := by
        rw [val_slotListSet_eq_sum (V r) _ hpw, List.map_map]
        congr 1
        exact List.map_congr_left hvals
      have hrem_sum : (rem.map Prod.snd).sum = (V r).val (slotListSet (rem.map Prod.fst)) := by
        rw [val_slotListSet_eq_sum (V r) _ hpw_rem, List.map_map]
        congr 1
        exact List.map_congr_left hvals_rem
      have hrem_eq : (rem.map Prod.snd).sum = (wpool.map Prod.snd).sum - q := by
        have hu : (V r).val (slotListSet taken) + (V r).val (slotListSet (rem.map Prod.fst)) =
            (V r).val (slotListSet (wpool.map Prod.fst)) := by
          rw [← (V r).val_union_disjoint hd_t_rem (measurableSet_slotListSet _), hunion_t]
        linarith
      have hqs_le_rem : qs.sum ≤ (rem.map Prod.snd).sum := by
        simp only [List.sum_cons] at hsum_le; linarith
      refine (fillSlotQuotas_spec V r qs rem hqs_rest_nn hqs_le_rem hvals_rem hpw_rem).map
        fun ⟨restGrants, finalRem⟩
          ⟨hlen_r, hpw_each_r, hpw_fin, hpw_cross_r, hd_r_fin, hunion_r, hvals_r, hfin_val, hlen_r_sum⟩ => ?_
      dsimp only at hlen_r hpw_each_r hpw_fin hpw_cross_r hd_r_fin hunion_r hvals_r hfin_val hlen_r_sum
      have hsub_each : ∀ L ∈ restGrants, slotListSet L ⊆ slotListSet (rem.map Prod.fst) := by
        intro L hL
        rw [← hunion_r]
        exact fun x hx => Or.inl (Set.mem_iUnion₂.mpr ⟨L, hL, hx⟩)
      have hsub_fin : slotListSet (finalRem.map Prod.fst) ⊆ slotListSet (rem.map Prod.fst) := by
        rw [← hunion_r]; exact Set.subset_union_right
      refine ⟨by simp [hlen_r]; omega, ?_, hpw_fin, ?_, ?_, ?_, by simp [hval_t, hvals_r], ?_, ?_⟩
      · intro L hL
        rcases List.mem_cons.mp hL with rfl | hmem
        · exact hpw_t
        · exact hpw_each_r L hmem
      · refine List.pairwise_cons.mpr ⟨fun L hL => hd_t_rem.mono_right (hsub_each L hL), hpw_cross_r⟩
      · intro L hL
        rcases List.mem_cons.mp hL with rfl | hmem
        · exact hd_t_rem.mono_right hsub_fin
        · exact hd_r_fin L hmem
      · have hbi : (⋃ L ∈ taken :: restGrants, slotListSet L) =
            slotListSet taken ∪ ⋃ L ∈ restGrants, slotListSet L := by
          ext x; simp
        rw [hbi, Set.union_assoc, hunion_r, hunion_t]
      · linarith
      · simp only [List.map_cons, List.sum_cons]
        omega

private lemma list_pairwise_getElem_of_ne {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R →
      ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≠ j →
        R (L[i]'hi) (L[j]'hj)
  | [], _, _, _, hi, _, _ => nomatch hi
  | x :: xs, hpw, 0, 0, _, _, hne => absurd rfl hne
  | x :: xs, hpw, 0, j + 1, _, hj, _ =>
      (List.pairwise_cons.mp hpw).1 (xs[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
  | x :: xs, hpw, i + 1, 0, hi, _, _ =>
      hsym _ _ ((List.pairwise_cons.mp hpw).1 (xs[i]'(Nat.lt_of_succ_lt_succ hi)) (List.getElem_mem _))
  | x :: xs, hpw, i + 1, j + 1, hi, hj, hne =>
      list_pairwise_getElem_of_ne hsym (List.pairwise_cons.mp hpw).2
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hne (by omega))

/-- Recut a pairwise-disjoint `pool : List CakeSlot` into `m > 0` disjoint `List CakeSlot` grants
of exact `V r`-measures `quota : Fin m → ℝ` (`∑ t, quota t = (V r).val (slotListSet pool)`),
using `pool.length + m` queries and satisfying `(∑ t : Fin m, ((out t).length - 1)) ≤ pool.length`! -/
noncomputable def recutSlotPool {n : ℕ} (r : Fin n) (pool : List CakeSlot)
    {m : ℕ} (_hm : 0 < m) (quota : Fin m → ℝ) : RWTree n (Fin m → List CakeSlot) :=
  (evalSlotsWithVals r pool).bind fun wpool =>
    (fillSlotQuotas r (List.ofFn quota) wpool).map fun (grants, finalRem) =>
      fun t : Fin m =>
        let base := (grants[t.val]?).getD []
        if t.val = m - 1 then base ++ finalRem.map Prod.fst else base

theorem recutSlotPool_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n)
    (pool : List CakeSlot)
    (hpw : pool.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    {m : ℕ} (hm : 0 < m) (quota : Fin m → ℝ)
    (hquota_nn : ∀ t : Fin m, 0 ≤ quota t)
    (hquota_sum : ∑ t : Fin m, quota t = (V r).val (slotListSet pool)) :
    RWTree.Spec V
      (fun out =>
        (∀ t : Fin m, (out t).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
        Pairwise (fun t₁ t₂ : Fin m => Disjoint (slotListSet (out t₁)) (slotListSet (out t₂))) ∧
        (⋃ t : Fin m, slotListSet (out t)) = slotListSet pool ∧
        (∀ t : Fin m, (V r).val (slotListSet (out t)) = quota t) ∧
        (∑ t : Fin m, ((out t).length - 1)) ≤ pool.length)
      (pool.length + m)
      (recutSlotPool r pool hm quota) := by
  dsimp [recutSlotPool]
  have hofFn_len : (List.ofFn quota).length = m := List.length_ofFn
  have hofFn_sum : (List.ofFn quota).sum = ∑ t : Fin m, quota t := by
    clear * -
    induction m with
    | zero => simp
    | succ m ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]
  refine (evalSlotsWithVals_spec V r pool).bind (q₂ := m) fun wpool ⟨hfst, hvals⟩ => ?_
  have hw_len : wpool.length = pool.length := by
    have := congrArg List.length hfst; simpa using this
  have hw_sum : (wpool.map Prod.snd).sum = (V r).val (slotListSet pool) := by
    rw [val_slotListSet_eq_sum (V r) pool hpw, ← hfst, List.map_map]
    congr 1; exact List.map_congr_left hvals
  have hqs_nn : ∀ q ∈ List.ofFn quota, 0 ≤ q := by
    intro q hq; rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩; exact hquota_nn t
  have hqs_le : (List.ofFn quota).sum ≤ (wpool.map Prod.snd).sum := by
    rw [hofFn_sum, hquota_sum, hw_sum]
  have hfill := fillSlotQuotas_spec V r (List.ofFn quota) wpool hqs_nn hqs_le hvals (by rwa [hfst])
  refine (hfill.mono_budget hofFn_len.le).map fun ⟨grants, finalRem⟩
    ⟨hlen_g, hpw_each, hpw_rem, hpw_cross, hd_g_rem, hunion_g, hvals_g, hrem_val, hlen_sum⟩ => ?_
  dsimp only at hlen_g hpw_each hpw_rem hpw_cross hd_g_rem hunion_g hvals_g hrem_val hlen_sum
  rw [hofFn_len] at hlen_g
  rw [hfst] at hunion_g
  rw [hw_len] at hlen_sum
  rw [hw_sum, hofFn_sum, hquota_sum, sub_self] at hrem_val
  let outFn : Fin m → List CakeSlot := fun t =>
    let base := (grants[t.val]?).getD []
    if t.val = m - 1 then base ++ finalRem.map Prod.fst else base
  have hbase_eq : ∀ t : Fin m, (grants[t.val]?).getD [] = grants[t.val]'(by omega) := by
    intro t
    have hlt : t.val < grants.length := by omega
    simp [hlt]
  have hbase_mem : ∀ t : Fin m, grants[t.val]'(by omega) ∈ grants :=
    fun t => List.getElem_mem _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change (outFn t).Pairwise _
    dsimp only [outFn]; rw [hbase_eq t]
    split_ifs with hlast
    · rw [List.pairwise_append]
      refine ⟨hpw_each _ (hbase_mem t), hpw_rem, fun S₁ hS₁ S₂ hS₂ => ?_⟩
      exact (hd_g_rem _ (hbase_mem t)).mono
        (fun x hx => by simp only [slotListSet, Set.mem_iUnion]; exact ⟨S₁, hS₁, hx⟩)
        (fun x hx => by simp only [slotListSet, Set.mem_iUnion]; exact ⟨S₂, hS₂, hx⟩)
    · exact hpw_each _ (hbase_mem t)
  · intro t₁ t₂ hne
    have hne_val : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    have hd_base : Disjoint (slotListSet (grants[t₁.val]'(by omega)))
        (slotListSet (grants[t₂.val]'(by omega))) :=
      list_pairwise_getElem_of_ne (fun _ _ h => h.symm) hpw_cross (by omega) (by omega) hne_val
    change Disjoint (slotListSet (outFn t₁)) (slotListSet (outFn t₂))
    dsimp only [outFn]; rw [hbase_eq t₁, hbase_eq t₂]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne_val
    · rw [slotListSet_append]
      exact Disjoint.union_left hd_base (hd_g_rem _ (hbase_mem t₂)).symm
    · rw [slotListSet_append]
      exact Disjoint.union_right hd_base (hd_g_rem _ (hbase_mem t₁))
    · exact hd_base
  · rw [← hunion_g]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨t, hx⟩
      change x ∈ slotListSet (outFn t) at hx
      dsimp only [outFn] at hx; rw [hbase_eq t] at hx
      split_ifs at hx with hlast
      · rw [slotListSet_append] at hx
        rcases hx with hxL | hxR
        · exact Or.inl ⟨_, hbase_mem t, hxL⟩
        · exact Or.inr hxR
      · exact Or.inl ⟨_, hbase_mem t, hx⟩
    · rintro (⟨L, hL, hxL⟩ | hxR)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hL
        let t : Fin m := ⟨idx, by omega⟩
        refine ⟨t, ?_⟩
        change x ∈ slotListSet (outFn t)
        dsimp only [outFn]; rw [hbase_eq t]
        split_ifs
        · rw [slotListSet_append]; exact Or.inl hxL
        · exact hxL
      · let t_last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
        refine ⟨t_last, ?_⟩
        change x ∈ slotListSet (outFn t_last)
        dsimp only [outFn]; rw [hbase_eq t_last]
        have hlast : t_last.val = m - 1 := rfl
        simp only [hlast, ↓reduceIte, slotListSet_append]
        exact Or.inr hxR
  · intro t
    have hg_val : (V r).val (slotListSet (grants[t.val]'(by omega))) = quota t := by
      have h1 := congrArg (fun xs : List ℝ => xs[t.val]?) hvals_g
      have hlt_g : t.val < (grants.map fun L => (V r).val (slotListSet L)).length := by
        simp [hlen_g]
      have hlt_q : t.val < (List.ofFn quota).length := by simp
      rw [List.getElem?_eq_getElem hlt_g, List.getElem?_eq_getElem hlt_q,
        List.getElem_map, List.getElem_ofFn] at h1
      exact Option.some.inj h1
    change (V r).val (slotListSet (outFn t)) = quota t
    dsimp only [outFn]; rw [hbase_eq t]
    split_ifs with hlast
    · rw [slotListSet_append,
        (V r).val_union_disjoint (hd_g_rem _ (hbase_mem t)) (measurableSet_slotListSet _),
        hg_val, hrem_val, add_zero]
    · exact hg_val
  · -- Prove `(∑ t : Fin m, ((outFn t).length - 1)) ≤ pool.length`!
    have hsum_grants : (∑ t : Fin m, ((grants[t.val]'(by omega)).length - 1)) =
        (grants.map fun L => L.length - 1).sum := by
      suffices hgen : ∀ (k_len : ℕ) (gs : List (List CakeSlot)) (h : gs.length = k_len),
          (∑ t : Fin k_len, ((gs[t.val]'(by omega)).length - 1)) =
            (gs.map fun L => L.length - 1).sum from
        hgen m grants hlen_g
      intro k_len
      induction k_len with
      | zero =>
          intro gs h0
          cases gs with
          | nil => simp
          | cons _ _ => simp at h0
      | succ m' ih =>
          intro gs hlen
          cases gs with
          | nil => simp at hlen
          | cons hd tl =>
              have hlen' : tl.length = m' := by simp at hlen; exact hlen
              rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
              congr 1
              exact ih tl hlen'
    calc (∑ t : Fin m, ((outFn t).length - 1))
        ≤ (∑ t : Fin m, ((grants[t.val]'(by omega)).length - 1)) + finalRem.length := by
          have hlast_idx : (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m).val = m - 1 := rfl
          have hpoint : ∀ t : Fin m,
              (outFn t).length - 1 ≤
                ((grants[t.val]'(by omega)).length - 1) +
                  (if t = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ then finalRem.length else 0) := by
            intro t
            dsimp only [outFn]; rw [hbase_eq t]
            by_cases ht : t = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
            · subst ht
              simp only [↓reduceIte, List.length_append, List.length_map]
              omega
            · have htv : t.val ≠ m - 1 := fun h => ht (Fin.ext h)
              simp [ht, htv]
          calc (∑ t : Fin m, ((outFn t).length - 1))
              ≤ ∑ t : Fin m, (((grants[t.val]'(by omega)).length - 1) +
                  (if t = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ then finalRem.length else 0)) :=
                Finset.sum_le_sum fun t _ => hpoint t
            _ = (∑ t : Fin m, ((grants[t.val]'(by omega)).length - 1)) + finalRem.length := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp
      _ = (grants.map fun L => L.length - 1).sum + finalRem.length := by rw [hsum_grants]
      _ ≤ pool.length := hlen_sum

/-- Evaluate the summed value of `L : List CakeSlot` in reader `r : Fin n` (`L.length` queries). -/
noncomputable def evalSlotListForReader {n : ℕ} (r : Fin n) : List CakeSlot → RWTree n ℝ
  | [] => .pure 0
  | S :: rest =>
      RWTree.eval r S.leftEnd S.rightEnd fun vS =>
        (evalSlotListForReader r rest).map fun vRest => vS + vRest

lemma evalSlotListForReader_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n) :
    ∀ (L : List CakeSlot),
      RWTree.Spec V
        (fun val => val = (L.map fun S => (V r).val S.toSet).sum)
        L.length
        (evalSlotListForReader r L)
  | [] => .pure rfl
  | S :: rest => by
      dsimp [evalSlotListForReader]
      refine .eval S.hLeft S.hLe S.hRight ?_
      refine (evalSlotListForReader_spec V r rest).map fun vRest hvRest => ?_
      rw [hvRest, ← LastScale.val_Ioc_eq_val_Icc (V r) S.hLe]
      simp [CakeSlot.toSet]

/-- Evaluate `L : List CakeSlot` once for each distinct valuation index `r ∈ R : Finset (Fin n)`,
using `L.length * R.card` queries! -/
noncomputable def evalSlotListOnReaderList {n : ℕ} (L : List CakeSlot) :
    List (Fin n) → RWTree n (Fin n → ℝ)
  | [] => .pure (fun _ => 0)
  | r :: rs =>
      (evalSlotListForReader r L).bind fun vr =>
        (evalSlotListOnReaderList L rs).map fun fn r' =>
          if r' = r then vr else fn r'

noncomputable def evalSlotListOnFinset {n : ℕ} (L : List CakeSlot) (R : Finset (Fin n)) :
    RWTree n (Fin n → ℝ) :=
  evalSlotListOnReaderList L R.toList

lemma evalSlotListOnFinset_spec {n : ℕ} (V : Fin n → CakeValuation)
    (L : List CakeSlot) (R : Finset (Fin n)) :
    RWTree.Spec V
      (fun fn => ∀ r ∈ R, fn r = (L.map fun S => (V r).val S.toSet).sum)
      (L.length * R.card)
      (evalSlotListOnFinset L R) := by
  unfold evalSlotListOnFinset
  suffices hlist : ∀ (rs : List (Fin n)),
      RWTree.Spec V
        (fun fn => ∀ r ∈ rs, fn r = (L.map fun S => (V r).val S.toSet).sum)
        (L.length * rs.length)
        (evalSlotListOnReaderList L rs) by
    have h0 := hlist R.toList
    rw [Finset.length_toList] at h0
    exact h0.mono_post fun fn hfn r hr => hfn r (Finset.mem_toList.mpr hr)
  intro rs
  induction rs with
  | nil =>
      simp only [List.length_nil, Nat.mul_zero, evalSlotListOnReaderList]
      exact .pure (fun _ h => nomatch h)
  | cons r rest ih =>
      simp only [List.length_cons, Nat.mul_succ, Nat.add_comm _ L.length, evalSlotListOnReaderList]
      refine (evalSlotListForReader_spec V r L).bind fun vr hvr => ?_
      refine ih.map fun fn hfn r' hr' => ?_
      by_cases hrr' : r' = r
      · subst hrr'; simp [hvr]
      · rcases List.mem_cons.mp hr' with hEq | hmem
        · exact absurd hEq hrr'
        · simp [hrr', hfn r' hmem]

/-- Outcome of `settleSingleReserveSlot` on a single `CakeSlot` reserve `C`. -/
inductive SingleReserveSettleOutcome (Buyer Title : Type)
  | passed (grants : Title → CakeSlot)
  | failed (badBuyer : Buyer) (badTitle : Title) (grants : Title → CakeSlot)

/-- Settle a single `CakeSlot` reserve `C` across `k` titles in order `grantOrder : Fin k ≃ Title`,
querying only distinct incoming reader classes `(G.readers l).image rd` at each title `l`
(`(k - 1) + ∑ l : Title, ((G.readers l).image rd).card` queries total!). -/
noncomputable def settleSingleReserveSlot {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 1 ≤ k)
    (G : BipOpenGraph Buyer Title)
    (rd : Buyer → Fin n)
    (grantOrder : Fin k ≃ Title)
    (r_ref : Buyer)
    (C : CakeSlot)
    (c_val B0_val : Buyer → ℝ)
    (δ : ℝ) : RWTree n (SingleReserveSettleOutcome Buyer Title) :=
  let quota : Fin k → ℝ := fun _ => c_val r_ref / (k : ℝ)
  (cutConsecutiveSubslots (rd r_ref) k hk C quota).bind fun subslots =>
    (runFin k (fun t =>
      evalSlotListOnFinset [subslots t] ((G.readers (grantOrder t)).image rd))).map fun obs =>
      let grants : Title → CakeSlot := fun l => subslots (grantOrder.symm l)
      let obsVal : Buyer → Title → ℝ := fun i l => obs (grantOrder.symm l) (rd i)
      if hfail : ∃ e ∈ G.edges, δ * B0_val e.1 < |obsVal e.1 e.2 - c_val e.1 / (k : ℝ)| then
        let e₀ := Classical.choose hfail
        .failed e₀.1 e₀.2 grants
      else
        .passed grants

theorem settleSingleReserveSlot_spec {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation)
    (hk : 1 ≤ k)
    (G : BipOpenGraph Buyer Title)
    (rd : Buyer → Fin n)
    (grantOrder : Fin k ≃ Title)
    (r_ref : Buyer)
    (C : CakeSlot)
    (c_val B0_val : Buyer → ℝ)
    (hc_val : ∀ i : Buyer, c_val i = (V (rd i)).val C.toSet)
    (hc_le_B0 : ∀ i : Buyer, c_val i ≤ B0_val i)
    {δ : ℝ} (_hδ_pos : 0 < δ) :
    RWTree.Spec V
      (fun out =>
        let grants : Title → CakeSlot := match out with
          | .passed g => g
          | .failed _ _ g => g
        Pairwise (fun l₁ l₂ : Title => Disjoint (grants l₁).toSet (grants l₂).toSet) ∧
        (⋃ l : Title, (grants l).toSet) = C.toSet ∧
        (∀ l : Title, (grants l).toSet ⊆ C.toSet) ∧
        (∀ l : Title, (V (rd r_ref)).val (grants l).toSet = (V (rd r_ref)).val C.toSet / (k : ℝ)) ∧
        match out with
        | .passed _ =>
            (∀ i l, (i, l) ∈ G.edges →
              |(V (rd i)).val (grants l).toSet - (V (rd i)).val C.toSet / (k : ℝ)| ≤
                δ * B0_val i) ∧
            (∀ (A_pre : Buyer → Title → ℝ) (M : Buyer ≃ Title),
              M ∈ G.perfectMatchings →
              ∀ i : Buyer,
                G.rowShortfall (fun i' l' => A_pre i' l' + (V (rd i')).val (grants l').toSet) M i ≤
                  G.rowShortfall A_pre M i + 2 * δ * B0_val i)
        | .failed i_bad l_bad _ =>
            (i_bad, l_bad) ∈ G.edges ∧
            0 < B0_val i_bad ∧
            δ * B0_val i_bad <
              |(V (rd i_bad)).val (grants l_bad).toSet - (V (rd i_bad)).val C.toSet / (k : ℝ)|)
      ((k - 1) + ∑ l : Title, ((G.readers l).image rd).card)
      (settleSingleReserveSlot hk G rd grantOrder r_ref C c_val B0_val δ) := by
  dsimp [settleSingleReserveSlot]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hq_nn : ∀ _ : Fin k, 0 ≤ c_val r_ref / (k : ℝ) :=
    fun _ => div_nonneg (hc_val r_ref ▸ (V (rd r_ref)).val_nonneg _) hk_pos.le
  have hq_sum : (∑ _ : Fin k, c_val r_ref / (k : ℝ)) = (V (rd r_ref)).val C.toSet := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne', hc_val r_ref]
  have hreidx : (∑ t : Fin k, 1 * ((G.readers (grantOrder t)).image rd).card) =
      ∑ l : Title, ((G.readers l).image rd).card := by
    simp only [one_mul]
    exact Equiv.sum_comp grantOrder (fun l => ((G.readers l).image rd).card)
  rw [← hreidx]
  refine (cutConsecutiveSubslots_spec V (rd r_ref) k hk C _ hq_nn hq_sum).bind
    fun subslots ⟨hpart, hunion, hvals⟩ => ?_
  have hrun := spec_runFin (V := V) k
    (fun t fn => ∀ r ∈ (G.readers (grantOrder t)).image rd,
      fn r = (V r).val (subslots t).toSet)
    (fun t => 1 * ((G.readers (grantOrder t)).image rd).card)
    (fun t => evalSlotListOnFinset [subslots t] ((G.readers (grantOrder t)).image rd))
    (fun t => by
      have hs := evalSlotListOnFinset_spec V [subslots t] ((G.readers (grantOrder t)).image rd)
      simpa using hs)
  refine hrun.map fun obs hobs => ?_
  let grants : Title → CakeSlot := fun l => subslots (grantOrder.symm l)
  have hpw_g : Pairwise (fun l₁ l₂ : Title => Disjoint (grants l₁).toSet (grants l₂).toSet) := by
    intro l₁ l₂ hne
    exact hpart.pairwise_disjoint (grantOrder.symm.injective.ne hne)
  have hunion_g : (⋃ l : Title, (grants l).toSet) = C.toSet := by
    rw [← hunion]
    ext x; simp only [Set.mem_iUnion, grants]
    exact ⟨fun ⟨l, hx⟩ => ⟨grantOrder.symm l, hx⟩,
      fun ⟨t, hx⟩ => ⟨grantOrder t, by simpa using hx⟩⟩
  have hsub_g : ∀ l : Title, (grants l).toSet ⊆ C.toSet :=
    fun l => hpart.subset_shell (grantOrder.symm l)
  have href_g : ∀ l : Title,
      (V (rd r_ref)).val (grants l).toSet = (V (rd r_ref)).val C.toSet / (k : ℝ) := by
    intro l; rw [← hc_val r_ref]; exact hvals (grantOrder.symm l)
  have hobs_edge : ∀ i l, (i, l) ∈ G.edges →
      obs (grantOrder.symm l) (rd i) = (V (rd i)).val (grants l).toSet := by
    intro i l hil
    have hi_rd : rd i ∈ (G.readers (grantOrder (grantOrder.symm l))).image rd := by
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_image_of_mem rd (G.mem_readers.mpr hil)
    exact hobs (grantOrder.symm l) (rd i) hi_rd
  split_ifs with hfail
  · dsimp only
    set e₀ := Classical.choose hfail
    obtain ⟨he₀_mem, he₀_gt⟩ := Classical.choose_spec hfail
    rw [hobs_edge e₀.1 e₀.2 he₀_mem, hc_val e₀.1] at he₀_gt
    have hB0_pos : 0 < B0_val e₀.1 := by
      have hc_nn : 0 ≤ (V (rd e₀.1)).val C.toSet := (V (rd e₀.1)).val_nonneg _
      have hB0_nn : 0 ≤ B0_val e₀.1 :=
        hc_nn.trans (hc_val e₀.1 ▸ hc_le_B0 e₀.1)
      by_contra hle
      have h0 : B0_val e₀.1 = 0 := le_antisymm (le_of_not_gt hle) hB0_nn
      have hc0 : (V (rd e₀.1)).val C.toSet = 0 :=
        le_antisymm (by have := hc_le_B0 e₀.1; rw [hc_val e₀.1, h0] at this; exact this) hc_nn
      have hg0 : (V (rd e₀.1)).val (grants e₀.2).toSet = 0 :=
        le_antisymm (((V (rd e₀.1)).val_mono (hsub_g e₀.2)).trans_eq hc0)
          ((V (rd e₀.1)).val_nonneg _)
      rw [h0, hc0, hg0] at he₀_gt
      simp at he₀_gt
    exact ⟨hpw_g, hunion_g, hsub_g, href_g, he₀_mem, hB0_pos, he₀_gt⟩
  · dsimp only
    have hall : ∀ i l, (i, l) ∈ G.edges →
        |(V (rd i)).val (grants l).toSet - (V (rd i)).val C.toSet / (k : ℝ)| ≤ δ * B0_val i := by
      intro i l hil
      by_contra hgt
      apply hfail
      refine ⟨(i, l), hil, ?_⟩
      rw [hobs_edge i l hil, hc_val i]
      exact lt_of_not_ge hgt
    refine ⟨hpw_g, hunion_g, hsub_g, href_g, hall, ?_⟩
    intro A_pre M hM i
    have hi_M : (i, M i) ∈ G.edges := (G.mem_perfectMatchings.mp hM) i
    have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hi_M⟩
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun l hl => ?_
    have hil : (i, l) ∈ G.edges := G.mem_neighbors.mp hl
    have h1 := (abs_le.mp (hall i l hil)).2
    have h2 := (abs_le.mp (hall i (M i) hi_M)).1
    have h3 : A_pre i l - A_pre i (M i) ≤ G.rowShortfall A_pre M i :=
      G.sub_le_rowShortfall A_pre M hil
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte] at h3
    linarith

/-- Outcome of `payClosedComparisonsSlot` (Lemma A.3 with a single `CakeSlot` tail and
incoming-class deduplicated open-grant readings). -/
inductive SlotPaymentOutcome (Buyer Title : Type)
  | verified (grants : Title → List CakeSlot) (tail : CakeSlot)
      (openGrantVal : Buyer → Title → ℝ) (tailVal : Buyer → ℝ)
  | discrepant (piece : List CakeSlot) (pieceVal : Buyer → ℝ) (i₁ i₂ : Buyer)

/-- **Lemma A.3 on `CakeSlot` Pools (`payClosedComparisonsSlot`)**:
Cuts a single positive `tail : CakeSlot` inside `runSlot`, recuts `remRunSlot :: otherSlots` into
`k` disjoint `List CakeSlot` title grants, evaluates `tail` and open grants on distinct incoming
reader classes `(G.readers l).image rd` (using at most
`1 + (otherSlots.length + 1) + 3 * k + 2 * k * (otherSlots.length + 1) +
  ∑ l : Title, ((G.readers l).image rd).card` queries!), and returns either `.verified` or
`.discrepant` with normalized share gap `≥ e = paymentReadTol τ' b > 0`! -/
noncomputable def payClosedComparisonsSlot {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 0 < k)
    (rd : Buyer → Fin n)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (bankVal : Buyer → ℝ) (runRefVal : ℝ)
    (G : BipOpenGraph Buyer Title)
    (p : Title → ℝ)
    (i_ref : Buyer)
    (titleEquiv : Fin k ≃ Title)
    (h τ' : ℝ) : RWTree n (SlotPaymentOutcome Buyer Title) :=
  let refBank := bankVal i_ref
  let b := paymentRefTailFrac h runRefVal refBank
  let e := paymentReadTol τ' b
  let refFrac : Title → ℝ := fun l => p l + (1 - b - ∑ l' : Title, p l') / (k : ℝ)
  let quota : Fin k → ℝ := fun t => refFrac (titleEquiv t) * refBank
  (RWTree.cut (rd i_ref) runSlot.leftEnd (b * refBank) RWTree.pure).bind fun x_tail =>
    let tailSlot := runSlot.prefixAt x_tail
    let remPool : List CakeSlot := runSlot.suffixAt x_tail :: otherSlots
    (recutSlotPool (rd i_ref) remPool hk quota).bind fun outSlots =>
      let allReaders : Finset (Fin n) := (Finset.univ : Finset Buyer).image rd
      (evalSlotListOnFinset [tailSlot] allReaders).bind fun tailFn =>
        let tailVal : Buyer → ℝ := fun i => tailFn (rd i)
        (runFin k (fun t =>
          evalSlotListOnFinset (outSlots t) ((G.readers (titleEquiv t)).image rd))).bind fun obs =>
          let grants : Title → List CakeSlot := fun l => outSlots (titleEquiv.symm l)
          let openGrantVal : Buyer → Title → ℝ :=
            fun i l => obs (titleEquiv.symm l) (rd i)
          if hFailTail : ∃ i : Buyer, e < |tailVal i / bankVal i - b| then
            let i_bad := Classical.choose hFailTail
            .pure (.discrepant [tailSlot] tailVal i_ref i_bad)
          else if hFailEdge : ∃ il ∈ G.edges,
              e < |openGrantVal il.1 il.2 / bankVal il.1 - refFrac il.2| then
            let il_bad := Classical.choose hFailEdge
            (evalSlotListOnFinset (grants il_bad.2) allReaders).map fun pieceFn =>
              .discrepant (grants il_bad.2) (fun i => pieceFn (rd i)) i_ref il_bad.1
          else
            .pure (.verified grants tailSlot openGrantVal tailVal)

theorem payClosedComparisonsSlot_spec {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation)
    (hk : 0 < k)
    (hCardB : Fintype.card Buyer = k)
    (rd : Buyer → Fin n)
    (i_ref : Buyer)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpw_pool : (runSlot :: otherSlots).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (bankVal : Buyer → ℝ) (runRefVal : ℝ)
    (hbankVal : ∀ i : Buyer, bankVal i = (V (rd i)).val (slotListSet (runSlot :: otherSlots)))
    (hbank_pos : ∀ i : Buyer, 0 < bankVal i)
    (hrunRef : runRefVal = (V (rd i_ref)).val runSlot.toSet)
    (hrun_pos : 0 < runRefVal)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (designated : Finset (Buyer × Title))
    (titleEquiv : Fin k ≃ Title)
    {h τ' : ℝ}
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / bankVal i) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hdesig_sub : designated ⊆ G.edges)
    (hdesig_slack : ∀ i l, (i, l) ∈ designated →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => A i' l' / bankVal i') M p i l)
    (hh_pos : 0 < h)
    (hτ'_pos : 0 < τ') :
    let B_set := slotListSet (runSlot :: otherSlots)
    let refBank := bankVal i_ref
    let b := paymentRefTailFrac h runRefVal refBank
    let e := paymentReadTol τ' b
    let P_len := otherSlots.length + 1
    0 < b ∧ 0 < e ∧
    RWTree.Spec V
      (fun out =>
        match out with
        | .verified grants tail openGrantVal tailVal =>
            (∀ l : Title, (grants l).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
            tail.toSet ⊆ runSlot.toSet ∧
            Pairwise (fun l₁ l₂ : Title => Disjoint (slotListSet (grants l₁)) (slotListSet (grants l₂))) ∧
            (∀ l : Title, Disjoint (slotListSet (grants l)) tail.toSet) ∧
            (⋃ l : Title, slotListSet (grants l)) ∪ tail.toSet = B_set ∧
            (∀ i : Buyer, tailVal i = (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              openGrantVal i l = (V (rd i)).val (slotListSet (grants l))) ∧
            (∀ i : Buyer, 0 < (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              (A i l + (V (rd i)).val (slotListSet (grants l))) -
                (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) ≤
                τ' * (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ designated →
              30 * (V (rd i)).val tail.toSet <
                (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
                  (A i l + (V (rd i)).val (slotListSet (grants l))))
        | .discrepant piece pieceVal i₁ i₂ =>
            piece.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
            slotListSet piece ⊆ B_set ∧
            (∀ i : Buyer, pieceVal i = (V (rd i)).val (slotListSet piece)) ∧
            e ≤ |pieceVal i₂ / bankVal i₂ - pieceVal i₁ / bankVal i₁|)
      (1 + P_len + 3 * k + 2 * k * P_len + ∑ l : Title, ((G.readers l).image rd).card)
      (payClosedComparisonsSlot hk rd runSlot otherSlots bankVal runRefVal G p i_ref
        titleEquiv h τ') := by
  dsimp only
  set B_set := slotListSet (runSlot :: otherSlots)
  set refBank := bankVal i_ref
  set b := paymentRefTailFrac h runRefVal refBank
  set e := paymentReadTol τ' b
  set P_len := otherSlots.length + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hCardT : Fintype.card Title = k := (Fintype.card_congr titleEquiv).symm.trans (Fintype.card_fin k)
  have hrefBank_pos : 0 < refBank := hbank_pos i_ref
  have hrun_le_bank : runRefVal ≤ refBank := by
    rw [hrunRef]
    change (V (rd i_ref)).val runSlot.toSet ≤ bankVal i_ref
    rw [hbankVal i_ref]
    exact (V (rd i_ref)).val_mono (by dsimp [B_set]; rw [slotListSet_cons]; exact Set.subset_union_left)
  have hb_pos : 0 < b := by
    dsimp [b, paymentRefTailFrac]
    exact lt_min (lt_min (div_pos hh_pos (by norm_num)) (by norm_num))
      (div_pos (div_pos hrun_pos hrefBank_pos) zero_lt_two)
  have hb_le_h40 : b ≤ h / 40 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hb_le_40 : b ≤ 1 / 40 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hb_mul_le_run : b * refBank ≤ runRefVal := by
    have h1 : b ≤ (runRefVal / refBank) / 2 := min_le_right _ _
    have h2 : b * refBank ≤ ((runRefVal / refBank) / 2) * refBank :=
      mul_le_mul_of_nonneg_right h1 hrefBank_pos.le
    have h3 : ((runRefVal / refBank) / 2) * refBank = runRefVal / 2 := by
      field_simp [hrefBank_pos.ne']
    linarith
  have he_pos : 0 < e := by
    dsimp [e, paymentReadTol]
    have hm : 0 < min τ' 1 := lt_min hτ'_pos zero_lt_one
    positivity
  have he_le_b10 : e ≤ b / 10 := by
    dsimp [e, paymentReadTol]
    have : min τ' 1 ≤ 1 := min_le_right _ _
    nlinarith [hb_pos]
  have he_le_τb10 : e ≤ τ' * b / 10 := by
    dsimp [e, paymentReadTol]
    have : min τ' 1 ≤ τ' := min_le_left _ _
    nlinarith [hb_pos]
  refine ⟨hb_pos, he_pos, ?_⟩
  unfold payClosedComparisonsSlot
  set refFrac : Title → ℝ := fun l => p l + (1 - b - ∑ l' : Title, p l') / (k : ℝ)
  set quota : Fin k → ℝ := fun t => refFrac (titleEquiv t) * refBank
  have hrefFrac_nn : ∀ l : Title, 0 ≤ refFrac l := by
    intro l
    have hp0 := hp_supp.1 l
    have hsurp : 0 < 1 - b - ∑ l' : Title, p l' := by linarith
    dsimp [refFrac]
    exact add_nonneg hp0 (div_nonneg hsurp.le hk_pos.le)
  have hrefFrac_sum : ∑ l : Title, refFrac l = 1 - b := by
    dsimp [refFrac]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hCardT, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne']
    ring
  have hquota_nn : ∀ t : Fin k, 0 ≤ quota t :=
    fun t => mul_nonneg (hrefFrac_nn (titleEquiv t)) hrefBank_pos.le
  -- Step 1: Cut `x_tail` on `runSlot` (`1` query)
  have hrun_le_Icc : runRefVal ≤ (V (rd i_ref)).val (Set.Icc runSlot.leftEnd 1) := by
    rw [hrunRef]
    exact (V (rd i_ref)).val_mono (fun x hx => ⟨hx.1.le, hx.2.trans runSlot.hRight⟩)
  have hcut_spec : RWTree.Spec V
      (fun x_tail =>
        runSlot.leftEnd ≤ x_tail ∧ x_tail ≤ 1 ∧
        (V (rd i_ref)).val (runSlot.prefixAt x_tail).toSet = b * refBank)
      1
      (RWTree.cut (rd i_ref) runSlot.leftEnd (b * refBank) RWTree.pure) := by
    refine .cut runSlot.hLeft (runSlot.hLe.trans runSlot.hRight)
      (mul_pos hb_pos hrefBank_pos).le (hb_mul_le_run.trans hrun_le_Icc)
      fun x hLx hx1 hval => .pure ⟨hLx, hx1, ?_⟩
    have hclamp : runSlot.clamp x = min x runSlot.rightEnd := by
      unfold CakeSlot.clamp; exact max_eq_right (le_min hLx runSlot.hLe)
    by_cases hxR : x ≤ runSlot.rightEnd
    · have hc : runSlot.clamp x = x := by rw [hclamp, min_eq_left hxR]
      change (V (rd i_ref)).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc, LastScale.val_Ioc_eq_val_Icc (V (rd i_ref)) hLx, hval]
    · have hRx : runSlot.rightEnd ≤ x := le_of_not_ge hxR
      have hc : runSlot.clamp x = runSlot.rightEnd := by rw [hclamp, min_eq_right hRx]
      change (V (rd i_ref)).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc]
      apply le_antisymm _ (hrunRef ▸ hb_mul_le_run)
      rw [← hval, ← LastScale.val_Ioc_eq_val_Icc (V (rd i_ref)) hLx]
      exact (V (rd i_ref)).val_mono (Set.Ioc_subset_Ioc le_rfl hRx)
  -- Budget split: `1 + ((P_len + k) + (k + (q_open + (P_len + 1) * k)))`
  set q_open := (∑ l : Title, ((G.readers l).image rd).card) + k * P_len
  have hbud_total :
      1 + ((P_len + k) + (k + (q_open + (P_len + 1) * k))) ≤
        1 + P_len + 3 * k + 2 * k * P_len + ∑ l : Title, ((G.readers l).image rd).card := by
    dsimp [q_open]; nlinarith
  refine (hcut_spec.bind fun x_tail ⟨_, _, htail_ref⟩ => ?_).mono_budget hbud_total
  set tailSlot := runSlot.prefixAt x_tail
  set remRun := runSlot.suffixAt x_tail
  set remPool : List CakeSlot := remRun :: otherSlots
  obtain ⟨hdisj_run_other, hpw_other⟩ := List.pairwise_cons.mp hpw_pool
  have hPR_disj : Disjoint tailSlot.toSet remRun.toSet :=
    cakeSlot_prefix_suffix_disjoint runSlot x_tail
  have hPR_union : tailSlot.toSet ∪ remRun.toSet = runSlot.toSet :=
    cakeSlot_prefix_suffix_union runSlot x_tail
  have htail_sub_run : tailSlot.toSet ⊆ runSlot.toSet := by
    rw [← hPR_union]; exact Set.subset_union_left
  have hrem_sub_run : remRun.toSet ⊆ runSlot.toSet := by
    rw [← hPR_union]; exact Set.subset_union_right
  have hpw_remPool : remPool.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    List.pairwise_cons.mpr ⟨fun T hT => (hdisj_run_other T hT).mono_left hrem_sub_run, hpw_other⟩
  have hdisj_rem_tail : Disjoint (slotListSet remPool) tailSlot.toSet := by
    rw [slotListSet_cons]
    refine Disjoint.union_left hPR_disj.symm ?_
    rw [Set.disjoint_left]
    intro y hyO hyT
    simp only [slotListSet, Set.mem_iUnion] at hyO
    rcases hyO with ⟨S, hS, hyS⟩
    exact Set.disjoint_left.mp ((hdisj_run_other S hS).mono_left htail_sub_run) hyT hyS
  have hunion_rem_tail : slotListSet remPool ∪ tailSlot.toSet = B_set := by
    dsimp [B_set, remPool]
    rw [slotListSet_cons, slotListSet_cons, Set.union_right_comm, Set.union_comm remRun.toSet,
      hPR_union]
  have hremPool_ref : (V (rd i_ref)).val (slotListSet remPool) = (1 - b) * refBank := by
    have hu : (V (rd i_ref)).val (slotListSet remPool) + (V (rd i_ref)).val tailSlot.toSet =
        refBank := by
      rw [← (V (rd i_ref)).val_union_disjoint hdisj_rem_tail tailSlot.measurableSet,
        hunion_rem_tail]
      exact (hbankVal i_ref).symm
    linarith
  have hquota_sum : ∑ t : Fin k, quota t = (V (rd i_ref)).val (slotListSet remPool) := by
    dsimp [quota]
    rw [← Finset.sum_mul, Equiv.sum_comp titleEquiv refFrac, hrefFrac_sum, hremPool_ref]
  have hrem_len : remPool.length = P_len := rfl
  -- Step 2: Recut `remPool` (`P_len + k` queries)
  have hrecut := recutSlotPool_spec V (rd i_ref) remPool hpw_remPool hk quota hquota_nn hquota_sum
  rw [hrem_len] at hrecut
  refine hrecut.bind fun outSlots ⟨hpw_out_each, hpw_out_cross, hunion_out, hval_out, hlen_out⟩ => ?_
  set allReaders : Finset (Fin n) := (Finset.univ : Finset Buyer).image rd
  have hallR_card : allReaders.card ≤ k := by
    calc allReaders.card ≤ (Finset.univ : Finset Buyer).card := Finset.card_image_le
      _ = k := by rw [Finset.card_univ, hCardB]
  -- Step 3: Evaluate `tailSlot` on `allReaders` (`≤ k` queries)
  have htail_ev := (evalSlotListOnFinset_spec V [tailSlot] allReaders).mono_budget
    (by simpa using hallR_card)
  refine htail_ev.bind fun tailFn htailFn => ?_
  -- Step 4: Evaluate each `outSlots t` on `(G.readers (titleEquiv t)).image rd` (`≤ q_open` queries)
  have hopen_bud :
      (∑ t : Fin k, (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card) ≤ q_open := by
    have hdeg_le : ∀ t : Fin k, ((G.readers (titleEquiv t)).image rd).card ≤ k := by
      intro t
      calc ((G.readers (titleEquiv t)).image rd).card
          ≤ (Finset.univ : Finset Buyer).card :=
            (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))).trans
              Finset.card_image_le
        _ = k := by rw [Finset.card_univ, hCardB]
    have hpt : ∀ t : Fin k,
        (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card ≤
          ((G.readers (titleEquiv t)).image rd).card + ((outSlots t).length - 1) * k := by
      intro t
      have h1 : (outSlots t).length ≤ 1 + ((outSlots t).length - 1) := by omega
      calc (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card
          ≤ (1 + ((outSlots t).length - 1)) * ((G.readers (titleEquiv t)).image rd).card :=
            Nat.mul_le_mul_right _ h1
        _ = ((G.readers (titleEquiv t)).image rd).card +
            ((outSlots t).length - 1) * ((G.readers (titleEquiv t)).image rd).card := by ring
        _ ≤ ((G.readers (titleEquiv t)).image rd).card + ((outSlots t).length - 1) * k :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (hdeg_le t)) _
    calc (∑ t : Fin k, (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card)
        ≤ ∑ t : Fin k, (((G.readers (titleEquiv t)).image rd).card +
            ((outSlots t).length - 1) * k) := Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t : Fin k, ((G.readers (titleEquiv t)).image rd).card) +
          (∑ t : Fin k, ((outSlots t).length - 1)) * k := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ l : Title, ((G.readers l).image rd).card) + P_len * k := by
          rw [Equiv.sum_comp titleEquiv (fun l => ((G.readers l).image rd).card)]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right k (hrem_len ▸ hlen_out)) _
      _ = q_open := by dsimp [q_open]; ring
  have hopen_ev := (spec_runFin (V := V) k
    (fun t fn => ∀ r ∈ (G.readers (titleEquiv t)).image rd,
      fn r = ((outSlots t).map fun S => (V r).val S.toSet).sum)
    (fun t => (outSlots t).length * ((G.readers (titleEquiv t)).image rd).card)
    (fun t => evalSlotListOnFinset (outSlots t) ((G.readers (titleEquiv t)).image rd))
    (fun t => evalSlotListOnFinset_spec V (outSlots t)
      ((G.readers (titleEquiv t)).image rd))).mono_budget hopen_bud
  refine hopen_ev.bind fun obs hobs => ?_
  set tailVal : Buyer → ℝ := fun i => tailFn (rd i)
  set grants : Title → List CakeSlot := fun l => outSlots (titleEquiv.symm l)
  set openGrantVal : Buyer → Title → ℝ := fun i l => obs (titleEquiv.symm l) (rd i)
  have htailVal_eq : ∀ i : Buyer, tailVal i = (V (rd i)).val tailSlot.toSet := by
    intro i
    have hmem : rd i ∈ allReaders := Finset.mem_image_of_mem rd (Finset.mem_univ i)
    have h1 := htailFn (rd i) hmem
    simpa using h1
  have hopen_eq : ∀ i l, (i, l) ∈ G.edges →
      openGrantVal i l = (V (rd i)).val (slotListSet (grants l)) := by
    intro i l hil
    have hmem : rd i ∈ (G.readers (titleEquiv (titleEquiv.symm l))).image rd := by
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_image_of_mem rd (G.mem_readers.mpr hil)
    have h1 := hobs (titleEquiv.symm l) (rd i) hmem
    rw [val_slotListSet_eq_sum (V (rd i)) (grants l) (hpw_out_each _)]
    exact h1
  have href_grant_val : ∀ l : Title,
      (V (rd i_ref)).val (slotListSet (grants l)) = refFrac l * refBank := by
    intro l
    have h1 := hval_out (titleEquiv.symm l)
    dsimp [quota] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hunion_grants : (⋃ l : Title, slotListSet (grants l)) = slotListSet remPool := by
    rw [← hunion_out]
    ext x; simp only [Set.mem_iUnion, grants]
    exact ⟨fun ⟨l, hx⟩ => ⟨titleEquiv.symm l, hx⟩,
      fun ⟨t, hx⟩ => ⟨titleEquiv t, by simpa using hx⟩⟩
  -- Step 5: Branch on Test 1 (tail), Test 2 (open grant), or Verified!
  split
  case isTrue hFailTail =>
    set i_bad := Classical.choose hFailTail
    have hbad : e < |tailVal i_bad / bankVal i_bad - b| := Classical.choose_spec hFailTail
    have href_share : tailVal i_ref / bankVal i_ref = b := by
      rw [htailVal_eq i_ref, htail_ref]
      exact mul_div_cancel_right₀ b hrefBank_pos.ne'
    refine (RWTree.Spec.pure ?_).mono_budget (Nat.zero_le _)
    refine ⟨List.pairwise_singleton _ _, ?_, fun i => by simp [htailVal_eq i], ?_⟩
    · rw [slotListSet_singleton, ← hunion_rem_tail]; exact Set.subset_union_right
    · rw [href_share]; exact hbad.le
  case isFalse hFailTail =>
    dsimp only
    split
    · next hFailEdge =>
      set il_bad := Classical.choose hFailEdge
      obtain ⟨hil_mem, hil_gt⟩ := Classical.choose_spec hFailEdge
      have hlen_bad : (grants il_bad.2).length ≤ P_len + 1 := by
        have h1 : (grants il_bad.2).length - 1 ≤ ∑ t : Fin k, ((outSlots t).length - 1) :=
          Finset.single_le_sum (f := fun t : Fin k => (outSlots t).length - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (titleEquiv.symm il_bad.2))
        have h2 := h1.trans (hrem_len ▸ hlen_out)
        omega
      have hdisc_bud : (grants il_bad.2).length * allReaders.card ≤ (P_len + 1) * k :=
        Nat.mul_le_mul hlen_bad hallR_card
      refine ((evalSlotListOnFinset_spec V (grants il_bad.2) allReaders).mono_budget hdisc_bud).map
        fun pieceFn hpieceFn => ?_
      have hpiece_eq : ∀ i : Buyer,
          pieceFn (rd i) = (V (rd i)).val (slotListSet (grants il_bad.2)) := by
        intro i
        have h1 := hpieceFn (rd i) (Finset.mem_image_of_mem rd (Finset.mem_univ i))
        rw [val_slotListSet_eq_sum (V (rd i)) _ (hpw_out_each _)]
        exact h1
      have href_share : pieceFn (rd i_ref) / bankVal i_ref = refFrac il_bad.2 := by
        rw [hpiece_eq i_ref, href_grant_val il_bad.2]
        exact mul_div_cancel_right₀ _ hrefBank_pos.ne'
      have hbad_share : pieceFn (rd il_bad.1) = openGrantVal il_bad.1 il_bad.2 := by
        rw [hpiece_eq il_bad.1, hopen_eq il_bad.1 il_bad.2 hil_mem]
      refine ⟨hpw_out_each _, ?_, hpiece_eq, ?_⟩
      · rw [← hunion_rem_tail]
        refine Set.Subset.trans ?_ Set.subset_union_left
        rw [← hunion_grants]
        exact Set.subset_iUnion (fun l => slotListSet (grants l)) il_bad.2
      · change e ≤ |pieceFn (rd il_bad.1) / bankVal il_bad.1 - pieceFn (rd i_ref) / bankVal i_ref|
        rw [href_share, hbad_share]
        exact hil_gt.le
    next hFailEdge =>
    refine (RWTree.Spec.pure ?_).mono_budget (Nat.zero_le _)
    have htail_pass : ∀ i : Buyer, |tailVal i / bankVal i - b| ≤ e := by
      intro i; by_contra hgt; exact hFailTail ⟨i, lt_of_not_ge hgt⟩
    have hedge_pass : ∀ i l, (i, l) ∈ G.edges →
        |openGrantVal i l / bankVal i - refFrac l| ≤ e := by
      intro i l hil; by_contra hgt; exact hFailEdge ⟨(i, l), hil, lt_of_not_ge hgt⟩
    have htail_bounds : ∀ i : Buyer,
        (9 / 10 : ℝ) * b * bankVal i ≤ (V (rd i)).val tailSlot.toSet ∧
        (V (rd i)).val tailSlot.toSet ≤ (11 / 10 : ℝ) * b * bankVal i := by
      intro i
      have hbi_pos : 0 < bankVal i := hbank_pos i
      obtain ⟨hlo, hhi⟩ := abs_le.mp (htail_pass i)
      rw [htailVal_eq i] at hlo hhi
      have h1 : (b - e) * bankVal i ≤ (V (rd i)).val tailSlot.toSet := by
        have := mul_le_mul_of_nonneg_right (by linarith : b - e ≤ (V (rd i)).val tailSlot.toSet / bankVal i) hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have h2 : (V (rd i)).val tailSlot.toSet ≤ (b + e) * bankVal i := by
        have := mul_le_mul_of_nonneg_right (by linarith : (V (rd i)).val tailSlot.toSet / bankVal i ≤ b + e) hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have hlo_coef : (9 / 10 : ℝ) * b ≤ b - e := by linarith [he_le_b10]
      have hhi_coef : b + e ≤ (11 / 10 : ℝ) * b := by linarith [he_le_b10]
      exact ⟨(mul_le_mul_of_nonneg_right hlo_coef hbi_pos.le).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hhi_coef hbi_pos.le)⟩
    refine ⟨fun l => hpw_out_each _, htail_sub_run,
      fun l₁ l₂ hne => hpw_out_cross (titleEquiv.symm.injective.ne hne),
      fun l => hdisj_rem_tail.mono_left
        (by rw [← hunion_grants]; exact Set.subset_iUnion (fun l' => slotListSet (grants l')) l),
      by rw [hunion_grants, hunion_rem_tail],
      htailVal_eq, hopen_eq,
      fun i => lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hb_pos) (hbank_pos i))
        (htail_bounds i).1,
      ?_, ?_⟩
    · -- Open shortfall `≤ τ' * v_i(tail)`!
      intro i l hil
      have hiM : (i, M i) ∈ G.edges := hM i
      have hbi_pos : 0 < bankVal i := hbank_pos i
      have hsupp_il : A i l / bankVal i + refFrac l ≤ A i (M i) / bankVal i + refFrac (M i) := by
        have hs := hp_supp.2 i l hil
        dsimp [refFrac]; linarith
      have herr_l := (abs_le.mp (hedge_pass i l hil)).2
      have herr_M := (abs_le.mp (hedge_pass i (M i) hiM)).1
      rw [hopen_eq i l hil] at herr_l
      rw [hopen_eq i (M i) hiM] at herr_M
      have hdiv_le :
          ((A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i))))) / bankVal i ≤ 2 * e := by
        have hrew : ((A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i))))) / bankVal i =
            (A i l / bankVal i + (V (rd i)).val (slotListSet (grants l)) / bankVal i) -
            (A i (M i) / bankVal i + (V (rd i)).val (slotListSet (grants (M i))) / bankVal i) := by
          field_simp [hbi_pos.ne']
        rw [hrew]; linarith
      have hmul_le :
          (A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) ≤ 2 * e * bankVal i := by
        have := mul_le_mul_of_nonneg_right hdiv_le hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have htail_lo := (htail_bounds i).1
      have hcoef : 2 * e ≤ τ' * ((9 / 10 : ℝ) * b) := by
        have hτb_pos : 0 < τ' * b := mul_pos hτ'_pos hb_pos
        linarith [he_le_τb10]
      calc (A i l + (V (rd i)).val (slotListSet (grants l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i))))
          ≤ 2 * e * bankVal i := hmul_le
        _ ≤ (τ' * ((9 / 10 : ℝ) * b)) * bankVal i :=
            mul_le_mul_of_nonneg_right hcoef hbi_pos.le
        _ = τ' * ((9 / 10 : ℝ) * b * bankVal i) := by ring
        _ ≤ τ' * (V (rd i)).val tailSlot.toSet :=
            mul_le_mul_of_nonneg_left htail_lo hτ'_pos.le
    · -- Designated rival trails `M i` by `> 30 * v_i(tail)`!
      intro i l hil_des
      have hil : (i, l) ∈ G.edges := hdesig_sub hil_des
      have hiM : (i, M i) ∈ G.edges := hM i
      have hbi_pos : 0 < bankVal i := hbank_pos i
      have hslack : h ≤ (A i (M i) / bankVal i + refFrac (M i)) - (A i l / bankVal i + refFrac l) := by
        have hs := hdesig_slack i l hil_des
        unfold BipOpenGraph.supportSlack at hs
        dsimp [refFrac]; linarith
      have herr_l := (abs_le.mp (hedge_pass i l hil)).2
      have herr_M := (abs_le.mp (hedge_pass i (M i) hiM)).1
      rw [hopen_eq i l hil] at herr_l
      rw [hopen_eq i (M i) hiM] at herr_M
      have hdiv_ge :
          h - 2 * e ≤
            ((A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (grants l)))) / bankVal i := by
        have hrew : ((A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
            (A i l + (V (rd i)).val (slotListSet (grants l)))) / bankVal i =
            (A i (M i) / bankVal i + (V (rd i)).val (slotListSet (grants (M i))) / bankVal i) -
            (A i l / bankVal i + (V (rd i)).val (slotListSet (grants l)) / bankVal i) := by
          field_simp [hbi_pos.ne']
        rw [hrew]; linarith
      have hmul_ge :
          (h - 2 * e) * bankVal i ≤
            (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (grants l))) := by
        have := mul_le_mul_of_nonneg_right hdiv_ge hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have htail_hi := (htail_bounds i).2
      have hcoef : (33 : ℝ) * b < h - 2 * e := by
        linarith [hb_le_h40, he_le_b10, hb_pos]
      calc 30 * (V (rd i)).val tailSlot.toSet
          ≤ 30 * ((11 / 10 : ℝ) * b * bankVal i) :=
            mul_le_mul_of_nonneg_left htail_hi (by norm_num)
        _ = (33 : ℝ) * b * bankVal i := by ring
        _ < (h - 2 * e) * bankVal i :=
            mul_lt_mul_of_pos_right hcoef hbi_pos
        _ ≤ (A i (M i) + (V (rd i)).val (slotListSet (grants (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (grants l))) := hmul_ge

/-! ### 9A.5: Single-Slot Discrepancy Narrowing, Slot Coalescing, `ValuedSlot`, and Memoized Stock/Shell Specs -/

/-- Narrow a discrepant `List CakeSlot` `piece` between readers `r₁, r₂ : Fin n` (with bank values
`B₁, B₂`) to a **single `CakeSlot`** maximizing `|v₂(S) / B₂ - v₁(S) / B₁|` in `2 * piece.length`
queries, preventing `3 ^ piece.length` blowup in `buildIndicatorUnspent`. -/
noncomputable def bestDiscrepantSlot {n : ℕ} (r₁ r₂ : Fin n) (B₁ B₂ : ℝ) :
    List CakeSlot → RWTree n (CakeSlot × ℝ × ℝ)
  | [] => .pure (⟨0, 0, le_rfl, le_rfl, zero_le_one⟩, 0, 0)
  | [S] =>
      RWTree.eval r₁ S.leftEnd S.rightEnd fun v₁ =>
        RWTree.eval r₂ S.leftEnd S.rightEnd fun v₂ =>
          .pure (S, v₁, v₂)
  | S :: S' :: rest =>
      RWTree.eval r₁ S.leftEnd S.rightEnd fun v₁ =>
        RWTree.eval r₂ S.leftEnd S.rightEnd fun v₂ =>
          (bestDiscrepantSlot r₁ r₂ B₁ B₂ (S' :: rest)).map fun best =>
            if |best.2.2 / B₂ - best.2.1 / B₁| ≤ |v₂ / B₂ - v₁ / B₁| then
              (S, v₁, v₂)
            else
              best

lemma bestDiscrepantSlot_spec {n : ℕ} (V : Fin n → CakeValuation)
    (r₁ r₂ : Fin n) (B₁ B₂ : ℝ) :
    ∀ (piece : List CakeSlot) (_hne : piece ≠ []),
      RWTree.Spec V
        (fun res =>
          res.1 ∈ piece ∧
          res.2.1 = (V r₁).val res.1.toSet ∧
          res.2.2 = (V r₂).val res.1.toSet ∧
          |(piece.map fun S => (V r₂).val S.toSet).sum / B₂ -
            (piece.map fun S => (V r₁).val S.toSet).sum / B₁| ≤
            (piece.length : ℝ) * |res.2.2 / B₂ - res.2.1 / B₁|)
        (2 * piece.length)
        (bestDiscrepantSlot r₁ r₂ B₁ B₂ piece)
  | [], hne => False.elim (hne rfl)
  | [S], _ => by
      dsimp [bestDiscrepantSlot]
      refine .eval S.hLeft S.hLe S.hRight ?_
      refine .eval S.hLeft S.hLe S.hRight ?_
      refine .pure ⟨List.mem_singleton_self S, ?_, ?_, ?_⟩
      · exact (LastScale.val_Ioc_eq_val_Icc (V r₁) S.hLe).symm
      · exact (LastScale.val_Ioc_eq_val_Icc (V r₂) S.hLe).symm
      · rw [← LastScale.val_Ioc_eq_val_Icc (V r₁) S.hLe,
          ← LastScale.val_Ioc_eq_val_Icc (V r₂) S.hLe]
        simp [CakeSlot.toSet]
  | S :: S' :: rest, _ => by
      dsimp [bestDiscrepantSlot]
      have hbud : 2 * (rest.length + 1) + 1 + 1 = 2 * (rest.length + 2) := by omega
      rw [← hbud]
      refine .eval S.hLeft S.hLe S.hRight ?_
      refine .eval S.hLeft S.hLe S.hRight ?_
      have ih := bestDiscrepantSlot_spec V r₁ r₂ B₁ B₂ (S' :: rest) (List.cons_ne_nil S' rest)
      refine ih.map fun best ⟨hmem, hv1, hv2, hsum_le⟩ => ?_
      have hw1 : (V r₁).val (Set.Icc S.leftEnd S.rightEnd) = (V r₁).val S.toSet :=
        (LastScale.val_Ioc_eq_val_Icc (V r₁) S.hLe).symm
      have hw2 : (V r₂).val (Set.Icc S.leftEnd S.rightEnd) = (V r₂).val S.toSet :=
        (LastScale.val_Ioc_eq_val_Icc (V r₂) S.hLe).symm
      set d_S := (V r₂).val S.toSet / B₂ - (V r₁).val S.toSet / B₁
      set d_best := best.2.2 / B₂ - best.2.1 / B₁
      set D_tl := ((S' :: rest).map fun T => (V r₂).val T.toSet).sum / B₂ -
        ((S' :: rest).map fun T => (V r₁).val T.toSet).sum / B₁
      have htot_eq :
          (((S :: S' :: rest).map fun T => (V r₂).val T.toSet).sum / B₂ -
            ((S :: S' :: rest).map fun T => (V r₁).val T.toSet).sum / B₁) = d_S + D_tl := by
        simp only [List.map_cons, List.sum_cons, d_S, D_tl]
        ring
      have htri : |d_S + D_tl| ≤ |d_S| + ((S' :: rest).length : ℝ) * |d_best| :=
        (abs_add_le d_S D_tl).trans (add_le_add le_rfl hsum_le)
      split_ifs with hcmp
      · rw [hw1, hw2] at hcmp
        refine ⟨List.mem_cons_self, hw1, hw2, ?_⟩
        rw [htot_eq, hw1, hw2]
        have htl_le : ((S' :: rest).length : ℝ) * |d_best| ≤
            ((S' :: rest).length : ℝ) * |d_S| :=
          mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
        have hbound := htri.trans (add_le_add le_rfl htl_le)
        dsimp only [List.length_cons] at hbound ⊢
        push_cast at hbound ⊢
        linarith
      · have hcmp' : |d_S| ≤ |d_best| := by
          rw [hw1, hw2] at hcmp
          exact le_of_not_ge hcmp
        refine ⟨List.mem_cons_of_mem S hmem, hv1, hv2, ?_⟩
        rw [htot_eq]
        have hbound := htri.trans (add_le_add hcmp' le_rfl)
        dsimp only [List.length_cons, d_best] at hbound ⊢
        push_cast at hbound ⊢
        linarith

/-- Corollary of `bestDiscrepantSlot_spec` for pairwise-disjoint `piece : List CakeSlot`:
when `0 < e` and `e ≤ |v₂(slotListSet piece) / B₂ - v₁(slotListSet piece) / B₁|`, `piece` is
automatically nonempty and `bestDiscrepantSlot` finds a single `S ∈ piece` with gap
`≥ e / piece.length` in `2 * piece.length` queries. -/
theorem singleSlotOfDiscrepantPiece_spec {n : ℕ} (V : Fin n → CakeValuation)
    (r₁ r₂ : Fin n) (B₁ B₂ : ℝ) (piece : List CakeSlot)
    (hpw : piece.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    {e : ℝ} (he_pos : 0 < e)
    (hgap : e ≤ |(V r₂).val (slotListSet piece) / B₂ - (V r₁).val (slotListSet piece) / B₁|) :
    RWTree.Spec V
      (fun res =>
        res.1 ∈ piece ∧
        res.1.toSet ⊆ slotListSet piece ∧
        res.2.1 = (V r₁).val res.1.toSet ∧
        res.2.2 = (V r₂).val res.1.toSet ∧
        e / (piece.length : ℝ) ≤ |(V r₂).val res.1.toSet / B₂ - (V r₁).val res.1.toSet / B₁|)
      (2 * piece.length)
      (bestDiscrepantSlot r₁ r₂ B₁ B₂ piece) := by
  have hne : piece ≠ [] := by
    rintro rfl
    simp only [slotListSet, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      CakeValuation.val_empty, zero_div, sub_self, abs_zero] at hgap
    linarith
  have hlen_pos : (0 : ℝ) < (piece.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  refine (bestDiscrepantSlot_spec V r₁ r₂ B₁ B₂ piece hne).mono_post fun res ⟨hmem, hv1, hv2, hsum⟩ => ?_
  rw [← val_slotListSet_eq_sum (V r₁) piece hpw, ← val_slotListSet_eq_sum (V r₂) piece hpw,
    hv1, hv2] at hsum
  refine ⟨hmem, fun _ hx => Set.mem_iUnion₂.mpr ⟨res.1, hmem, hx⟩, hv1, hv2, ?_⟩
  exact (div_le_iff₀' hlen_pos).mpr (hgap.trans hsum)

/-- Structurally recursive accumulator merging adjacent `CakeSlot`s (`cur.rightEnd = S.leftEnd`)
into maximal contiguous `CakeSlot`s with `0` queries and identical point-set union. -/
noncomputable def coalesceAcc : List CakeSlot → CakeSlot → List CakeSlot
  | [], cur => [cur]
  | S :: rest, cur =>
      if hEq : cur.rightEnd = S.leftEnd then
        coalesceAcc rest ⟨cur.leftEnd, S.rightEnd, cur.hLeft, cur.hLe.trans (hEq ▸ S.hLe), S.hRight⟩
      else
        cur :: coalesceAcc rest S

/-- Merge adjacent `CakeSlot`s (`S₁.rightEnd = S₂.leftEnd`) in a sorted list into maximal
contiguous `CakeSlot`s with `0` queries and identical point-set union. -/
noncomputable def coalesceSortedSlots : List CakeSlot → List CakeSlot
  | [] => []
  | S :: rest => coalesceAcc rest S

private lemma coalesceAcc_length_le :
    ∀ (rest : List CakeSlot) (cur : CakeSlot),
      (coalesceAcc rest cur).length ≤ rest.length + 1
  | [], _ => le_rfl
  | S :: rest, cur => by
      dsimp [coalesceAcc]
      split_ifs with hEq
      · exact (coalesceAcc_length_le rest _).trans (Nat.le_succ _)
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (coalesceAcc_length_le rest S)

lemma coalesceSortedSlots_length_le :
    ∀ (L : List CakeSlot), (coalesceSortedSlots L).length ≤ L.length
  | [] => le_rfl
  | S :: rest => coalesceAcc_length_le rest S

private lemma coalesceAcc_spec :
    ∀ (rest : List CakeSlot) (cur : CakeSlot),
      (cur :: rest).Pairwise (fun a b => a.rightEnd ≤ b.leftEnd) →
      (∀ a : ℝ, a ≤ cur.leftEnd → ∀ T ∈ coalesceAcc rest cur, a ≤ T.leftEnd) ∧
      (coalesceAcc rest cur).Pairwise (fun a b => a.rightEnd ≤ b.leftEnd) ∧
      slotListSet (coalesceAcc rest cur) = slotListSet (cur :: rest)
  | [], cur, _ =>
      ⟨fun _ ha T hT => by rcases List.mem_singleton.mp hT with rfl; exact ha,
       List.pairwise_singleton _ _, rfl⟩
  | S :: rest, cur, hpw => by
      obtain ⟨hcur_all, hpw2⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hS_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw2
      dsimp [coalesceAcc]
      split_ifs with hEq
      · set M : CakeSlot :=
          ⟨cur.leftEnd, S.rightEnd, cur.hLeft, cur.hLe.trans (hEq ▸ S.hLe), S.hRight⟩
        have hpw_M : (M :: rest).Pairwise (fun a b => a.rightEnd ≤ b.leftEnd) :=
          List.pairwise_cons.mpr ⟨fun T hT => hS_rest T hT, hpw_rest⟩
        obtain ⟨hL_M, hpw_out, hset_out⟩ := coalesceAcc_spec rest M hpw_M
        refine ⟨fun a ha => hL_M a ha, hpw_out, hset_out.trans ?_⟩
        rw [slotListSet_cons, slotListSet_cons, slotListSet_cons, ← Set.union_assoc]
        congr 1
        dsimp [M, CakeSlot.toSet]
        rw [← hEq]
        exact (Set.Ioc_union_Ioc_eq_Ioc cur.hLe (hEq ▸ S.hLe)).symm
      · obtain ⟨hL_tl, hpw_tl, hset_tl⟩ := coalesceAcc_spec rest S hpw2
        refine ⟨fun a ha T hT => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hT with rfl | hTt
          · exact ha
          · exact hL_tl a (ha.trans (cur.hLe.trans (hcur_all S List.mem_cons_self))) T hTt
        · exact List.pairwise_cons.mpr ⟨hL_tl cur.rightEnd (hcur_all S List.mem_cons_self), hpw_tl⟩
        · rw [slotListSet_cons, slotListSet_cons, hset_tl]

lemma coalesceSortedSlots_spec (L : List CakeSlot)
    (hpw : L.Pairwise (fun a b => a.rightEnd ≤ b.leftEnd)) :
    (coalesceSortedSlots L).Pairwise (fun a b => a.rightEnd ≤ b.leftEnd) ∧
    (coalesceSortedSlots L).Pairwise (fun a b => Disjoint a.toSet b.toSet) ∧
    slotListSet (coalesceSortedSlots L) = slotListSet L := by
  cases L with
  | nil => exact ⟨List.Pairwise.nil, List.Pairwise.nil, rfl⟩
  | cons S rest =>
      obtain ⟨_, hpw_ord, hset⟩ := coalesceAcc_spec rest S hpw
      refine ⟨hpw_ord, hpw_ord.imp fun hle => ?_, hset⟩
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge (hx1.2.trans hle) hx2.1

lemma coalesceSortedSlots_length_eq_of_rightEnd_eq :
    ∀ (rest : List CakeSlot) {M T : CakeSlot},
      M.rightEnd = T.rightEnd →
      (coalesceAcc rest M).length = (coalesceAcc rest T).length
  | [], _, _, _ => rfl
  | U :: rs, M, T, hR => by
      dsimp [coalesceAcc]
      by_cases hTU : T.rightEnd = U.leftEnd
      · have hMU : M.rightEnd = U.leftEnd := hR.trans hTU
        simp only [hMU, hTU, ↓reduceDIte]
        exact coalesceSortedSlots_length_eq_of_rightEnd_eq rs rfl
      · have hMU : M.rightEnd ≠ U.leftEnd := fun h => hTU (hR.symm.trans h)
        simp only [hMU, hTU, ↓reduceDIte, List.length_cons]

lemma coalesceSortedSlots_cons_length_le (S : CakeSlot) :
    ∀ (L : List CakeSlot),
      (coalesceSortedSlots (S :: L)).length ≤ (coalesceSortedSlots L).length + 1
  | [] => le_rfl
  | T :: rest => by
      dsimp [coalesceSortedSlots, coalesceAcc]
      split_ifs with hEq
      · have hEqLen := coalesceSortedSlots_length_eq_of_rightEnd_eq rest
          (M := ⟨S.leftEnd, T.rightEnd, S.hLeft, S.hLe.trans (hEq ▸ T.hLe), T.hRight⟩) (T := T) rfl
        rw [hEqLen]
        exact Nat.le_succ _
      · simp only [List.length_cons]
        exact le_rfl

/-- Adjacent pairs in `chain : List (α × CakeSlot)` meet endpoint-to-endpoint. -/
def IsContiguousTaggedChain {α : Type*} : List (α × CakeSlot) → Prop
  | [] => True
  | [_] => True
  | p₁ :: p₂ :: rest => p₁.2.rightEnd = p₂.2.leftEnd ∧ IsContiguousTaggedChain (p₂ :: rest)

/-- Removing `dropped` slots from any contiguous chain of `CakeSlot`s and coalescing leaves at
most `dropped + 1` contiguous `CakeSlot`s! -/
lemma coalesceFilteredChain_length_le {α : Type*} (keep : α → Bool) :
    ∀ (chain : List (α × CakeSlot)),
      IsContiguousTaggedChain chain →
      (coalesceSortedSlots ((chain.filter fun p => keep p.1).map Prod.snd)).length ≤
        (chain.filter fun p => !keep p.1).length + 1
  | [], _ => Nat.zero_le _
  | [p], _ => by
      cases h : keep p.1 <;> simp [h, coalesceSortedSlots, coalesceAcc]
  | p₁ :: p₂ :: rest, ⟨h12, htl⟩ => by
      cases hk1 : keep p₁.1
      · have ih := coalesceFilteredChain_length_le keep (p₂ :: rest) htl
        have hfltL : (p₁ :: p₂ :: rest).filter (fun p => keep p.1) =
            (p₂ :: rest).filter (fun p => keep p.1) := by
          simp [hk1]
        have hfltR : ((p₁ :: p₂ :: rest).filter (fun p => !keep p.1)).length =
            ((p₂ :: rest).filter (fun p => !keep p.1)).length + 1 := by
          simp [hk1]
        rw [hfltL, hfltR]
        exact ih.trans (Nat.le_succ _)
      · cases hk2 : keep p₂.1
        · have htl_rest : IsContiguousTaggedChain rest := by
            cases rest with
            | nil => trivial
            | cons p₃ rs => exact htl.2
          have hfltL : ((p₁ :: p₂ :: rest).filter (fun p => keep p.1)).map Prod.snd =
              p₁.2 :: ((rest.filter (fun p => keep p.1)).map Prod.snd) := by
            simp [hk1, hk2]
          have hfltR : ((p₁ :: p₂ :: rest).filter (fun p => !keep p.1)).length =
              (rest.filter (fun p => !keep p.1)).length + 1 := by
            simp [hk1, hk2]
          rw [hfltL, hfltR]
          exact (coalesceSortedSlots_cons_length_le p₁.2 _).trans
            (Nat.succ_le_succ (coalesceFilteredChain_length_le keep rest htl_rest))
        · have ih := coalesceFilteredChain_length_le keep (p₂ :: rest) htl
          have hfltL1 : ((p₁ :: p₂ :: rest).filter (fun p => keep p.1)).map Prod.snd =
              p₁.2 :: p₂.2 :: ((rest.filter (fun p => keep p.1)).map Prod.snd) := by
            simp [hk1, hk2]
          have hfltL2 : ((p₂ :: rest).filter (fun p => keep p.1)).map Prod.snd =
              p₂.2 :: ((rest.filter (fun p => keep p.1)).map Prod.snd) := by
            simp [hk2]
          have hfltR : ((p₁ :: p₂ :: rest).filter (fun p => !keep p.1)).length =
              ((p₂ :: rest).filter (fun p => !keep p.1)).length := by
            simp [hk1]
          rw [hfltL1, hfltR]
          rw [hfltL2] at ih
          have heq_len :
              (coalesceSortedSlots
                (p₁.2 :: p₂.2 :: ((rest.filter (fun p => keep p.1)).map Prod.snd))).length =
              (coalesceSortedSlots
                (p₂.2 :: ((rest.filter (fun p => keep p.1)).map Prod.snd))).length := by
            dsimp [coalesceSortedSlots, coalesceAcc]
            simp only [h12, ↓reduceDIte]
            exact coalesceSortedSlots_length_eq_of_rightEnd_eq _
              (M := ⟨p₁.2.leftEnd, p₂.2.rightEnd, p₁.2.hLeft, p₁.2.hLe.trans (h12 ▸ p₂.2.hLe),
                p₂.2.hRight⟩) (T := p₂.2) rfl
          rw [heq_len]
          exact ih

/-- A `CakeSlot` bundled with pre-evaluated readings `vals : Fin n → ℝ`. -/
structure ValuedSlot (n : ℕ) where
  slot : CakeSlot
  vals : Fin n → ℝ

/-- `vs` is certified on `req : Finset (Fin n)` if `vs.vals r = (V r).val vs.slot.toSet` for all
`r ∈ req`. -/
def ValuedSlot.ValidFor {n : ℕ} (V : Fin n → CakeValuation)
    (req : Finset (Fin n)) (vs : ValuedSlot n) : Prop :=
  ∀ r ∈ req, vs.vals r = (V r).val vs.slot.toSet

/-- Evaluate a single `CakeSlot` on `req : Finset (Fin n)` and return a `ValuedSlot` (`req.card` queries). -/
noncomputable def evalSingleValuedSlot {n : ℕ} (S : CakeSlot) (req : Finset (Fin n)) :
    RWTree n (ValuedSlot n) :=
  (evalSlotListOnFinset [S] req).map fun fn => ⟨S, fn⟩

lemma evalSingleValuedSlot_spec {n : ℕ} (V : Fin n → CakeValuation)
    (S : CakeSlot) (req : Finset (Fin n)) :
    RWTree.Spec V
      (fun vs => vs.slot = S ∧ vs.ValidFor V req)
      req.card
      (evalSingleValuedSlot S req) := by
  dsimp [evalSingleValuedSlot]
  have h1 := evalSlotListOnFinset_spec V [S] req
  rw [List.length_singleton, Nat.one_mul] at h1
  refine h1.map fun fn hfn => ⟨rfl, fun r hr => ?_⟩
  simpa using hfn r hr

/-- Evaluate a list of `CakeSlot`s on `req : Finset (Fin n)` into a `List (ValuedSlot n)`
(`slots.length * req.card` queries). -/
noncomputable def evalValuedSlotList {n : ℕ} (req : Finset (Fin n)) :
    List CakeSlot → RWTree n (List (ValuedSlot n))
  | [] => .pure []
  | S :: rest =>
      (evalSingleValuedSlot S req).bind fun vs =>
        (evalValuedSlotList req rest).map fun tl => vs :: tl

lemma evalValuedSlotList_spec {n : ℕ} (V : Fin n → CakeValuation)
    (req : Finset (Fin n)) :
    ∀ (slots : List CakeSlot),
      RWTree.Spec V
        (fun out =>
          out.map ValuedSlot.slot = slots ∧
          ∀ vs ∈ out, vs.ValidFor V req)
        (slots.length * req.card)
        (evalValuedSlotList req slots)
  | [] => .pure ⟨rfl, fun _ h => by nomatch h⟩
  | S :: rest => by
      dsimp [evalValuedSlotList]
      have hbud : req.card + rest.length * req.card = (rest.length + 1) * req.card := by ring
      rw [← hbud]
      refine (evalSingleValuedSlot_spec V S req).bind fun vs ⟨hslot, hval⟩ => ?_
      refine (evalValuedSlotList_spec V req rest).map fun tl ⟨hmap, htl⟩ => ?_
      refine ⟨by simp [hslot, hmap], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hval
      · exact htl x hmem

/-- `SpecWithCache` version of `spec_runFin` for deduplicating repeated queries inside `runFin`. -/
lemma specWithCache_runFin {n : ℕ} {V : Fin n → CakeValuation} {α : Type} :
    ∀ (M : ℕ) (post : Fin M → α → Prop) (q : Fin M → ℕ) (step : Fin M → RWTree n α),
      (∀ (idx : Fin M) (Se Sc : Finset (Fin n × ℝ × ℝ)),
        SpecWithCache V Se Sc (fun a _ _ => post idx a) (q idx) (step idx)) →
      ∀ (S_e S_c : Finset (Fin n × ℝ × ℝ)),
        SpecWithCache V S_e S_c (fun res _ _ => ∀ idx : Fin M, post idx (res idx))
          (∑ idx : Fin M, q idx) (runFin M step)
  | 0, _, _, _, _, _, _ => by
      simp only [runFin, Finset.univ_eq_empty, Finset.sum_empty]
      exact .pure (fun idx => Fin.elim0 idx)
  | M + 1, post, q, step, hstep, S_e, S_c => by
      simp only [runFin, Fin.sum_univ_succ]
      refine (hstep 0 S_e S_c).bind fun v0 Se1 Sc1 hv0 => ?_
      have ih := specWithCache_runFin M (fun j => post j.succ) (fun j => q j.succ)
        (fun j => step j.succ) (fun j Se Sc => hstep j.succ Se Sc) Se1 Sc1
      refine ih.map fun rest _ _ hrest idx => ?_
      rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
      · simpa using hv0
      · simpa using hrest j

/-- Memoized stock preparation subroutine wrapping `prepareStockTree B P` in `memoizeRW [] []`
so buyers sharing the same `B.buyerIdx` are queried at most once per local slot. -/
noncomputable def prepareStockMemo {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (P : StockParams Buyer Title) :
    RWTree n (DiscrepantSlotWitness Buyer ⊕ PreparedStock P) :=
  memoizeRW [] [] (prepareStockTree B P)

/-- Tightened local-audience sum bound when buyers sharing `B.buyerIdx` are deduplicated. -/
lemma sum_locAud_image_card_le {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (P : StockParams Buyer Title) :
    (∑ l : Fin (2 * P.k), ((P.locAud l).image B.buyerIdx).card) ≤
      2 * (∑ j : Title, ((P.G.readers j).image B.buyerIdx).card) +
        2 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card := by
  have hreidx :
      (∑ l : Fin (2 * P.k), ((P.locAud l).image B.buyerIdx).card) =
        ∑ jb : Title × Fin 2,
          (((P.G.readers jb.1 ∪ P.G.readers P.d_dep).image B.buyerIdx).card) :=
    Equiv.sum_comp P.localIdxEquiv
      (fun jb => ((P.G.readers jb.1 ∪ P.G.readers P.d_dep).image B.buyerIdx).card)
  rw [hreidx, Fintype.sum_prod_type]
  have hper_title : ∀ j : Title,
      (∑ _ : Fin 2, ((P.G.readers j ∪ P.G.readers P.d_dep).image B.buyerIdx).card) ≤
        2 * ((P.G.readers j).image B.buyerIdx).card +
          2 * ((P.G.readers P.d_dep).image B.buyerIdx).card := by
    intro j
    have hu : ((P.G.readers j ∪ P.G.readers P.d_dep).image B.buyerIdx).card ≤
        ((P.G.readers j).image B.buyerIdx).card +
          ((P.G.readers P.d_dep).image B.buyerIdx).card := by
      rw [Finset.image_union]
      exact Finset.card_union_le _ _
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    omega
  calc (∑ j : Title, ∑ _ : Fin 2,
          ((P.G.readers j ∪ P.G.readers P.d_dep).image B.buyerIdx).card)
      ≤ ∑ j : Title,
          (2 * ((P.G.readers j).image B.buyerIdx).card +
            2 * ((P.G.readers P.d_dep).image B.buyerIdx).card) :=
        Finset.sum_le_sum fun j _ => hper_title j
    _ = 2 * (∑ j : Title, ((P.G.readers j).image B.buyerIdx).card) +
          2 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          P.hCardTitle, smul_eq_mul]
        ring

/-- **Memoized Stock Preparation `RWTree.Spec`**:
Preserves 100% of `spec_prepareStockTree` (`DiscrepantSlotValid` / `PreparedStockValid`) while
replacing `P.G.numEdges` and `P.G.titleDeg P.d_dep` with their distinct-reader-class counts
`∑ j, ((P.G.readers j).image B.buyerIdx).card` and `((P.G.readers P.d_dep).image B.buyerIdx).card`. -/
theorem prepareStockMemo_spec {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) {V : Fin n → CakeValuation} (hV : B.ValidFor V)
    (P : StockParams Buyer Title) :
    RWTree.Spec V
      (fun out => match out with
        | Sum.inl W => DiscrepantSlotValid B V P W
        | Sum.inr S => PreparedStockValid B V P S)
      (4000 * P.k * P.m +
        6 * (∑ j : Title, ((P.G.readers j).image B.buyerIdx).card) +
        6 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card)
      (prepareStockMemo B P) := by
  refine memoizeRW_tighten_spec (spec_prepareStockTree B hV P) ?_
  unfold prepareStockTree
  suffices hquery :
      SpecWithCache V ∅ ∅ (fun _ _ _ => True)
        (4000 * P.k * P.m +
          6 * (∑ j : Title, ((P.G.readers j).image B.buyerIdx).card) +
          6 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card)
        (queryStockDataTree B P) by
    exact hquery.map fun _ _ _ _ => trivial
  unfold queryStockDataTree
  have hBank1 : (1 : ℝ) = B.normVal V P.r_ref B.bank.toSet := (B.normVal_bank hV P.r_ref).symm
  have hCardUniv : (Finset.univ : Finset Buyer).card = P.k := by
    rw [Finset.card_univ, P.hCardBuyer]
  set sumLoc : ℕ := ∑ l : Fin (2 * P.k), ((P.locAud l).image B.buyerIdx).card
  set qRem1 : ℕ := P.panelSize * P.k + P.k + sumLoc +
    (2 * sumLoc + 200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k)
  have hBudgetTotal :
      P.totalCutCount + qRem1 ≤
        4000 * P.k * P.m +
          6 * (∑ j : Title, ((P.G.readers j).image B.buyerIdx).card) +
          6 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card := by
    have hLoc := sum_locAud_image_card_le B P
    have hm1 := P.hm1
    have hk1 := P.hk1
    have hkm : P.k ≤ P.k * P.m := Nat.le_mul_of_pos_right P.k hm1
    have hmk2 : P.m ≤ P.k * P.m := Nat.le_mul_of_pos_left P.m hk1
    have h1km : 1 ≤ P.k * P.m := Nat.mul_pos hk1 hm1
    dsimp [qRem1, sumLoc] at hLoc ⊢
    rw [P.totalCutCount_eq, P.panelSize_eq]
    have hp1 : (1000 * P.m + 100) * P.k = 1000 * (P.k * P.m) + 100 * P.k := by ring
    have hp2 : 200 * P.m * P.k = 200 * (P.k * P.m) := by ring
    have hp3 : (1000 * P.m + 100 + 200 * P.m) * P.k = 1200 * (P.k * P.m) + 100 * P.k := by ring
    have hp4 : 4000 * P.k * P.m = 4000 * (P.k * P.m) := by ring
    have hp5 : 6 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card =
        3 * (2 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card) := by ring
    rw [hp1, hp2, hp3, hp4, hp5]
    omega
  have hCutC := SpecWithCache.of_spec
    (B.spec_cutConsecutiveSlots V P.r_ref P.hF_pos.le
      P.totalCutCount B.bank 1 hBank1 P.hTotalMass_lt_one.le) ∅ ∅
  refine (hCutC.bind (q₂ := qRem1) fun ⟨allSlots, baseRemainder⟩ Se1 Sc1 _ => ?_).mono_budget
    hBudgetTotal
  let origSlot (p : Fin P.panelSize) : CakeSlot :=
    allSlots ⟨p.val, by unfold StockParams.totalCutCount; omega⟩
  let Wc : CakeSlot :=
    allSlots ⟨P.panelSize, by unfold StockParams.totalCutCount; omega⟩
  let localSlot (l : Fin (2 * P.k)) : CakeSlot :=
    allSlots ⟨P.panelSize + 1 + l.val, by unfold StockParams.totalCutCount; omega⟩
  have hOrigSpec : RWTree.Spec V
      (fun origVal => ∀ (p : Fin P.panelSize) (i : Buyer),
        origVal p i = B.normVal V i (origSlot p).toSet)
      (P.panelSize * P.k)
      (runFin P.panelSize (fun p => B.evalSlotOnFinset (origSlot p) Finset.univ)) := by
    have h1 := spec_runFin (V := V) P.panelSize
      (fun p fn => ∀ j ∈ (Finset.univ : Finset Buyer), fn j = B.normVal V j (origSlot p).toSet)
      (fun _ => (Finset.univ : Finset Buyer).card)
      (fun p => B.evalSlotOnFinset (origSlot p) Finset.univ)
      (fun p => B.spec_evalSlotOnFinset V (origSlot p) Finset.univ)
    simp only [hCardUniv, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
    exact h1.mono_post fun fn hfn p i => hfn p i (Finset.mem_univ i)
  let qAfterOrig : ℕ := P.k + sumLoc +
    (2 * sumLoc + 200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k)
  have hEq1 : P.panelSize * P.k + qAfterOrig = qRem1 := by dsimp [qAfterOrig, qRem1]; omega
  rw [← hEq1]
  refine (SpecWithCache.of_spec hOrigSpec Se1 Sc1).bind fun origVal Se2 Sc2 hOrigVal => ?_
  have hWcSpec : RWTree.Spec V (fun wcVal => ∀ i : Buyer, wcVal i = B.normVal V i Wc.toSet)
      P.k (B.evalSlotOnFinset Wc Finset.univ) := by
    have h1 := B.spec_evalSlotOnFinset V Wc Finset.univ
    rw [hCardUniv] at h1
    exact h1.mono_post fun fn hfn i => hfn i (Finset.mem_univ i)
  let qAfterWc : ℕ := sumLoc +
    (2 * sumLoc + 200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k)
  have hEq2 : P.k + qAfterWc = qAfterOrig := by dsimp [qAfterWc, qAfterOrig]; omega
  rw [← hEq2]
  refine (SpecWithCache.of_spec hWcSpec Se2 Sc2).bind fun wcVal Se3 Sc3 hWcVal => ?_
  have hLocC := specWithCache_runFin (V := V) (2 * P.k)
    (fun l fn => ∀ j ∈ P.locAud l, fn j = B.normVal V j (localSlot l).toSet)
    (fun l => ((P.locAud l).image B.buyerIdx).card)
    (fun l => B.evalSlotOnFinset (localSlot l) (P.locAud l))
    (fun l Se Sc => specWithCache_evalSlotOnFinset B V (localSlot l) (P.locAud l) Se Sc)
    Se3 Sc3
  let qPhase2 : ℕ := 2 * sumLoc + 200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k
  refine hLocC.bind (q₂ := qPhase2) fun locVal Se4 Sc4 hLocVal => ?_
  split_ifs with hFailOrig hFailWc hFailLoc
  · exact (SpecWithCache.pure trivial).mono_budget (Nat.zero_le _)
  · exact (SpecWithCache.pure trivial).mono_budget (Nat.zero_le _)
  · let l := Classical.choose hFailLoc
    have hPub := B.spec_evalSlotOnFinset V (localSlot l) Finset.univ
    rw [hCardUniv] at hPub
    have hk_le : P.k ≤ qPhase2 := by dsimp [qPhase2]; omega
    exact ((SpecWithCache.of_spec hPub Se4 Sc4).map fun _ _ _ _ => trivial).mono_budget hk_le
  · have hOrigPass : ∀ (p : Fin P.panelSize) (i : Buyer), |origVal p i - P.F| ≤ P.δ_raw := by
      intro p i; by_contra h; exact hFailOrig ⟨p, i, not_le.mp h⟩
    have hWcPass : ∀ i : Buyer, |wcVal i - P.F| ≤ P.δ_raw := by
      intro i; by_contra h; exact hFailWc ⟨i, not_le.mp h⟩
    have hLocPass : ∀ (l : Fin (2 * P.k)), ∀ i ∈ P.locAud l, |locVal l i - P.F| ≤ P.δ_raw := by
      intro l i hi; by_contra h; exact hFailLoc ⟨l, i, hi, not_le.mp h⟩
    let wMed (i : Buyer) : ℝ :=
      evenMedian (RawStockTranscript.panelHalf_pos P) (fun p => origVal p i)
    have hwMedPass : ∀ i : Buyer, |wMed i - P.F| ≤ P.δ_raw := fun i =>
      abs_evenMedian_sub_le (RawStockTranscript.panelHalf_pos P) (fun p => origVal p i)
        (fun p => hOrigPass p i)
    have hWcLower : ∀ i : Buyer, P.F - P.δ_raw ≤ wcVal i := by
      intro i; linarith [(abs_le.mp (hWcPass i)).1]
    have hLocDev : ∀ (l : Fin (2 * P.k)), ∀ i ∈ P.locAud l,
        |locVal l i - wMed i| ≤ 2 * P.δ_raw := by
      intro l i hi
      have h1 := abs_le.mp (hLocPass l i hi)
      have h2 := abs_le.mp (hwMedPass i)
      rw [abs_le]; constructor <;> linarith
    -- Raw targets for `marks4q` and `marks4eta` depend only on `B.buyerIdx i`!
    let rawOrig (p : Fin P.panelSize) (r : Fin n) : ℝ :=
      (V r).val (origSlot p).toSet / (V r).val B.bank.toSet
    let rawWMed (r : Fin n) : ℝ :=
      evenMedian (RawStockTranscript.panelHalf_pos P) (fun p => rawOrig p r)
    have hwMed_eq : ∀ i : Buyer, wMed i = rawWMed (B.buyerIdx i) := by
      intro i
      dsimp [wMed, rawWMed, rawOrig]
      congr 1
      funext p
      rw [hOrigVal p i, EntranceBank.normVal, hV i]
    let rawTarget4q (l : Fin (2 * P.k)) (r : Fin n) : ℝ :=
      (|(V r).val (localSlot l).toSet / (V r).val B.bank.toSet - rawWMed r| / (4 * P.q)) *
        (V r).val B.bank.toSet
    let rawTarget4eta (l : Fin (2 * P.k)) (r : Fin n) : ℝ :=
      (|(V r).val (localSlot l).toSet / (V r).val B.bank.toSet - rawWMed r| / (4 * P.η)) *
        (V r).val B.bank.toSet
    have hMark4qC := specWithCache_runFin (V := V) (2 * P.k)
      (fun l fn => ∀ j ∈ P.locAud l,
        B.MarkPost V j Wc (|locVal l j - wMed j| / (4 * P.q)) (fn j))
      (fun l => ((P.locAud l).image B.buyerIdx).card)
      (fun l => B.markSlotOnFinset Wc wcVal
        (fun i => |locVal l i - wMed i| / (4 * P.q)) (P.locAud l))
      (fun l Se Sc => specWithCache_markSlotOnFinset B V Wc wcVal
        (fun i => |locVal l i - wMed i| / (4 * P.q)) (rawTarget4q l) (P.locAud l)
        (fun i hi => by
          refine ⟨hWcVal i, div_nonneg (abs_nonneg _) (by linarith [P.hq_pos]), ?_, ?_⟩
          · have hdiv : |locVal l i - wMed i| / (4 * P.q) ≤ 2 * P.δ_raw / (4 * P.q) :=
              div_le_div_of_nonneg_right (hLocDev l i hi) (by linarith [P.hq_pos])
            exact hdiv.trans (P.hMarkFit_4q.le.trans (hWcLower i))
          · dsimp [rawTarget4q]
            rw [hLocVal l i hi, EntranceBank.normVal, hV i, hwMed_eq i])
        Se Sc)
      Se4 Sc4
    let qAfter4q : ℕ := sumLoc + (200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k)
    have hEq3 : sumLoc + qAfter4q = qPhase2 := by dsimp [qAfter4q, qPhase2]; omega
    rw [← hEq3]
    refine hMark4qC.bind fun marks4q Se5 Sc5 _ => ?_
    have hMark4etaC := specWithCache_runFin (V := V) (2 * P.k)
      (fun l fn => ∀ j ∈ P.locAud l,
        B.MarkPost V j Wc (|locVal l j - wMed j| / (4 * P.η)) (fn j))
      (fun l => ((P.locAud l).image B.buyerIdx).card)
      (fun l => B.markSlotOnFinset Wc wcVal
        (fun i => |locVal l i - wMed i| / (4 * P.η)) (P.locAud l))
      (fun l Se Sc => specWithCache_markSlotOnFinset B V Wc wcVal
        (fun i => |locVal l i - wMed i| / (4 * P.η)) (rawTarget4eta l) (P.locAud l)
        (fun i hi => by
          refine ⟨hWcVal i, div_nonneg (abs_nonneg _) (by linarith [P.hη_pos]), ?_, ?_⟩
          · have hdiv : |locVal l i - wMed i| / (4 * P.η) ≤ 2 * P.δ_raw / (4 * P.η) :=
              div_le_div_of_nonneg_right (hLocDev l i hi) (by linarith [P.hη_pos])
            exact hdiv.trans (P.hMarkFit_4η.le.trans (hWcLower i))
          · dsimp [rawTarget4eta]
            rw [hLocVal l i hi, EntranceBank.normVal, hV i, hwMed_eq i])
        Se Sc)
      Se5 Sc5
    let qAfter4eta : ℕ := 200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k
    refine hMark4etaC.bind (q₂ := qAfter4eta) fun marks4eta Se6 Sc6 _ => ?_
    let max4q (l : Fin (2 * P.k)) : ℝ :=
      if h : (P.locAud l).Nonempty then (P.locAud l).sup' h (marks4q l) else Wc.leftEnd
    let max4eta (l : Fin (2 * P.k)) : ℝ :=
      if h : (P.locAud l).Nonempty then (P.locAud l).sup' h (marks4eta l) else Wc.leftEnd
    let promSet : Finset (Fin (2 * P.k)) :=
      topKLatest (100 * P.m) max4q ∪ topKLatest (100 * P.m) max4eta
    let promCount := promSet.card
    have hPromLe : promCount ≤ 200 * P.m := by
      calc promSet.card
          ≤ (topKLatest (100 * P.m) max4q).card + (topKLatest (100 * P.m) max4eta).card :=
            Finset.card_union_le _ _
        _ ≤ 100 * P.m + 100 * P.m :=
            Nat.add_le_add (card_topKLatest_le _ _) (card_topKLatest_le _ _)
        _ = 200 * P.m := by omega
    let promIso := promSet.orderIsoOfFin rfl
    let promIdx (r : Fin promCount) : Fin (2 * P.k) := (promIso r).1
    have hPromEval : RWTree.Spec V
        (fun promPubVal => ∀ (r : Fin promCount) (i : Buyer),
          promPubVal r i = B.normVal V i (localSlot (promIdx r)).toSet)
        (promCount * P.k)
        (runFin promCount (fun r => B.evalSlotOnFinset (localSlot (promIdx r)) Finset.univ)) := by
      have h1 := spec_runFin (V := V) promCount
        (fun r fn => ∀ j ∈ (Finset.univ : Finset Buyer),
          fn j = B.normVal V j (localSlot (promIdx r)).toSet)
        (fun _ => (Finset.univ : Finset Buyer).card)
        (fun r => B.evalSlotOnFinset (localSlot (promIdx r)) Finset.univ)
        (fun r => B.spec_evalSlotOnFinset V (localSlot (promIdx r)) Finset.univ)
      simp only [hCardUniv, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
      exact h1.mono_post fun fn hfn r i => hfn r i (Finset.mem_univ i)
    let qAfterProm : ℕ := (P.panelSize + promCount) * P.k + P.k
    have hPromBudget : promCount * P.k + qAfterProm ≤ qAfter4eta := by
      dsimp [qAfterProm, qAfter4eta]
      have h1 : promCount * P.k ≤ (200 * P.m) * P.k := Nat.mul_le_mul_right P.k hPromLe
      have h2 : (P.panelSize + promCount) * P.k ≤ (P.panelSize + 200 * P.m) * P.k :=
        Nat.mul_le_mul_right P.k (Nat.add_le_add_left hPromLe P.panelSize)
      omega
    refine ((SpecWithCache.of_spec hPromEval Se6 Sc6).bind (q₂ := qAfterProm)
      fun promPubVal Se7 Sc7 _ => ?_).mono_budget hPromBudget
    split_ifs with hFailProm
    · exact (SpecWithCache.pure trivial).mono_budget (Nat.zero_le _)
    · have hPromPass : ∀ (r : Fin promCount) (i : Buyer),
          |promPubVal r i - P.F| ≤ P.δ_raw := by
        intro r i; by_contra h; exact hFailProm ⟨r, i, not_le.mp h⟩
      let sVal (v : Fin (P.panelSize + promCount)) (i : Buyer) : ℝ :=
        if h : v.val < P.panelSize then
          origVal ⟨v.val, h⟩ i
        else
          promPubVal ⟨v.val - P.panelSize, by omega⟩ i
      have hsValPass : ∀ (v : Fin (P.panelSize + promCount)) (i : Buyer),
          |sVal v i - P.F| ≤ P.δ_raw := by
        intro v i; dsimp [sVal]; split_ifs with hv
        · exact hOrigPass ⟨v.val, hv⟩ i
        · exact hPromPass ⟨v.val - P.panelSize, by omega⟩ i
      have hsValDev : ∀ (v : Fin (P.panelSize + promCount)) (i : Buyer),
          |sVal v i - wMed i| ≤ 2 * P.δ_raw := by
        intro v i
        have h1 := abs_le.mp (hsValPass v i)
        have h2 := abs_le.mp (hwMedPass i)
        rw [abs_le]; constructor <;> linarith
      have hqMarkSpec : RWTree.Spec V
          (fun _ => True)
          ((P.panelSize + promCount) * P.k)
          (runFin (P.panelSize + promCount) (fun v =>
            B.markSlotOnFinset Wc wcVal (fun i => |sVal v i - wMed i| / P.q) Finset.univ)) := by
        have h1 := spec_runFin (V := V) (P.panelSize + promCount)
          (fun v fn => ∀ j ∈ (Finset.univ : Finset Buyer),
            B.MarkPost V j Wc (|sVal v j - wMed j| / P.q) (fn j))
          (fun _ => (Finset.univ : Finset Buyer).card)
          (fun v => B.markSlotOnFinset Wc wcVal (fun i => |sVal v i - wMed i| / P.q) Finset.univ)
          (fun v => B.spec_markSlotOnFinset V Wc wcVal _ Finset.univ fun i _ => by
            refine ⟨hWcVal i, div_nonneg (abs_nonneg _) P.hq_pos.le, ?_⟩
            have hdiv : |sVal v i - wMed i| / P.q ≤ 2 * P.δ_raw / P.q :=
              div_le_div_of_nonneg_right (hsValDev v i) P.hq_pos.le
            exact hdiv.trans (P.hMarkFit_q.le.trans (hWcLower i)))
        simp only [hCardUniv, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
        exact h1.mono_post fun _ _ => trivial
      refine (SpecWithCache.of_spec hqMarkSpec Se7 Sc7).bind (q₂ := P.k) fun qMarks Se8 Sc8 _ => ?_
      let xMark (v : Fin (P.panelSize + promCount)) : ℝ :=
        Finset.univ.sup' ⟨P.r_ref, Finset.mem_univ P.r_ref⟩ (qMarks v)
      have hCut : 20 * P.m + 1 ≤ P.panelSize + promCount := by
        have := P.hm1; have := P.panelSize_eq; omega
      let cutoff := cutoffOrderStat hCut xMark
      let C0 := Wc.prefixAt cutoff
      have hC0Eval := B.spec_evalSlotOnFinset V C0 Finset.univ
      rw [hCardUniv] at hC0Eval
      exact (SpecWithCache.of_spec hC0Eval Se8 Sc8).map fun _ _ _ _ => trivial

/-- Memoized Lemma C.4 anchor withdrawal & shell boundary shift subroutine wrapping
`withdrawAnchorShiftShellTree` in `memoizeRW [] []`. -/
noncomputable def withdrawAnchorMemo {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 1 ≤ k)
    (B : EntranceBank n Buyer)
    (G_ent : BipOpenGraph Buyer Title)
    (titleOrder : Fin k ≃ Title)
    (shell : CakeSlot)
    (G_shell : Fin k → CakeSlot)
    (hPart : IsConsecutiveShellPartition hk shell G_shell)
    (u : Buyer) (valR c0 : Buyer → ℝ) (θ : ℝ) :
    RWTree n (ShellShiftOutcome Buyer k) :=
  memoizeRW [] []
    (withdrawAnchorShiftShellTree hk B G_ent titleOrder shell G_shell hPart u valR c0 θ)

lemma shellShift_image_query_bound {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer)
    (G_ent : BipOpenGraph Buyer Title) (titleOrder : Fin k ≃ Title) :
    (∑ s : Fin (k - 1),
      (2 + ((G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
        G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)).image B.buyerIdx).card)) ≤
      2 * (∑ l : Title, ((G_ent.readers l).image B.buyerIdx).card) + 2 * k := by
  have hsum_deg :
      (∑ t : Fin k, ((G_ent.readers (titleOrder t)).image B.buyerIdx).card) =
        ∑ l : Title, ((G_ent.readers l).image B.buyerIdx).card :=
    Equiv.sum_comp titleOrder (fun l => ((G_ent.readers l).image B.buyerIdx).card)
  let embL : Fin (k - 1) ↪ Fin k :=
    ⟨fun s => ⟨s.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  let embR : Fin (k - 1) ↪ Fin k :=
    ⟨fun s => ⟨s.val + 1, by omega⟩, fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hL :
      (∑ s : Fin (k - 1), ((G_ent.readers (titleOrder (embL s))).image B.buyerIdx).card) ≤
        ∑ l : Title, ((G_ent.readers l).image B.buyerIdx).card := by
    rw [← Finset.sum_map Finset.univ embL
      (fun t => ((G_ent.readers (titleOrder t)).image B.buyerIdx).card), ← hsum_deg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hR :
      (∑ s : Fin (k - 1), ((G_ent.readers (titleOrder (embR s))).image B.buyerIdx).card) ≤
        ∑ l : Title, ((G_ent.readers l).image B.buyerIdx).card := by
    rw [← Finset.sum_map Finset.univ embR
      (fun t => ((G_ent.readers (titleOrder t)).image B.buyerIdx).card), ← hsum_deg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  calc (∑ s : Fin (k - 1),
        (2 + ((G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
          G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)).image B.buyerIdx).card))
      ≤ ∑ s : Fin (k - 1),
          (2 + (((G_ent.readers (titleOrder (embL s))).image B.buyerIdx).card +
            ((G_ent.readers (titleOrder (embR s))).image B.buyerIdx).card)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hu : ((G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
            G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)).image B.buyerIdx).card ≤
            ((G_ent.readers (titleOrder (embL s))).image B.buyerIdx).card +
              ((G_ent.readers (titleOrder (embR s))).image B.buyerIdx).card := by
          rw [Finset.image_union]
          exact Finset.card_union_le _ _
        exact Nat.add_le_add_left hu 2
    _ = 2 * (k - 1) +
        (∑ s : Fin (k - 1), ((G_ent.readers (titleOrder (embL s))).image B.buyerIdx).card) +
        (∑ s : Fin (k - 1), ((G_ent.readers (titleOrder (embR s))).image B.buyerIdx).card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        omega
    _ ≤ 2 * (∑ l : Title, ((G_ent.readers l).image B.buyerIdx).card) + 2 * k := by omega

/-- **Memoized Lemma C.4 `RWTree.Spec`**:
Preserves 100% of `lemma_C4_withdraw_anchor_shift_shell` while tightening the query count from
`2 * G_ent.numEdges + 2 * k` to `2 * (∑ l, ((G_ent.readers l).image B.buyerIdx).card) + 2 * k`. -/
theorem withdrawAnchorMemo_spec {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 1 ≤ k)
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (G_ent : BipOpenGraph Buyer Title)
    (titleOrder : Fin k ≃ Title)
    (shell : CakeSlot)
    (G_shell : Fin k → CakeSlot)
    (hPart : IsConsecutiveShellPartition hk shell G_shell)
    {R : Set ℝ} (hDisjRShell : Disjoint R shell.toSet)
    {u : Buyer} {F θ : ℝ} {valR c0 : Buyer → ℝ}
    (hF_pos : 0 < F)
    (hvalR : ∀ i : Buyer, valR i = B.normVal V i R)
    (hRu_pos : 0 < B.normVal V u R)
    (hRu_le : B.normVal V u R ≤ F / (100 * (k : ℝ)))
    (hShell_ge : ∀ t : Fin k, 0 < t.val → F / (4 * (k : ℝ)) ≤ B.normVal V u (G_shell t).toSet)
    (hc0_nn : ∀ i : Buyer, 0 ≤ c0 i)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 3) :
    RWTree.Spec V
      (fun out => match out with
        | .passed G'_shell =>
            IsConsecutiveShellPartition hk shell G'_shell ∧
            (∀ (i : Buyer) (l : Title), (i, l) ∈ G_ent.edges →
              |anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i l -
                (1 / (k : ℝ)) * B.normVal V i R| ≤
                6 * θ * (c0 i + B.normVal V i R)) ∧
            (∀ (A : Buyer → Title → ℝ) (i : Buyer) (l₁ l₂ : Title),
              (i, l₁) ∈ G_ent.edges → (i, l₂) ∈ G_ent.edges →
              let A' := fun i' l' =>
                A i' l' - anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i' l'
              |(A' i l₁ - A' i l₂) - (A i l₁ - A i l₂)| ≤
                12 * θ * (c0 i + B.normVal V i R))
        | .failed t Q w i =>
            ∃ hpos : 1 ≤ t.val,
              Q.toSet ⊆ (G_shell t).toSet ∧
              Disjoint R Q.toSet ∧
              w = shellShiftWeight k t.val ∧
              0 < w ∧ w ≤ 1 ∧
              i ∈ G_ent.readers (titleOrder ⟨t.val - 1, by omega⟩) ∪
                G_ent.readers (titleOrder t) ∧
              B.normVal V u Q.toSet = w * B.normVal V u R ∧
              0 < B.normVal V u Q.toSet ∧
              θ * (c0 i + B.normVal V i R + B.normVal V i Q.toSet) <
                |B.normVal V i Q.toSet - w * B.normVal V i R| ∧
              (∀ C_actual : Set ℝ, B.normVal V i C_actual ≤ c0 i →
                0 < θ ∧ θ ≤ 1 ∧ 0 < w ∧ w ≤ 1 ∧ Disjoint R Q.toSet ∧
                B.normVal V u Q.toSet = w * B.normVal V u R ∧
                0 < B.normVal V u Q.toSet ∧
                θ * (B.normVal V i C_actual + B.normVal V i R + B.normVal V i Q.toSet) <
                  |B.normVal V i Q.toSet - w * B.normVal V i R|))
      (2 * (∑ l : Title, ((G_ent.readers l).image B.buyerIdx).card) + 2 * k)
      (withdrawAnchorMemo hk B G_ent titleOrder shell G_shell hPart u valR c0 θ) := by
  refine memoizeRW_tighten_spec
    (lemma_C4_withdraw_anchor_shift_shell hk B V G_ent titleOrder shell G_shell hPart
      hDisjRShell hF_pos hvalR hRu_pos hRu_le hShell_ge hc0_nn hθ_pos hθ_le) ?_
  unfold withdrawAnchorShiftShellTree
  let aud (s : Fin (k - 1)) : Finset Buyer :=
    G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
    G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)
  have hStepC : ∀ (s : Fin (k - 1)) (Se Sc : Finset (Fin n × ℝ × ℝ)),
      SpecWithCache V Se Sc (fun _ _ _ => True)
        (2 + ((aud s).image B.buyerIdx).card)
        (let t : Fin k := ⟨s.val + 1, by omega⟩
         let w_s : ℝ := shellShiftWeight k (s.val + 1)
         (B.evalNormSlot u (G_shell t)).bind fun valGt =>
           (B.markNormTarget u (G_shell t) valGt (w_s * valR u)).bind fun x_s =>
             (B.evalSlotOnFinset ((G_shell t).prefixAt x_s) (aud s)).map fun qVals =>
               (x_s, qVals)) := by
    intro s Se Sc
    let t : Fin k := ⟨s.val + 1, by omega⟩
    let w_s : ℝ := shellShiftWeight k (s.val + 1)
    obtain ⟨hw_pos, hw_lt1⟩ := shellShiftWeight_bounds (Nat.le_add_left 1 s.val) t.isLt
    have hTarget_nn : 0 ≤ w_s * valR u := by
      rw [hvalR u]; exact mul_nonneg hw_pos.le hRu_pos.le
    have hTarget_fit : w_s * valR u ≤ B.normVal V u (G_shell t).toSet := by
      rw [hvalR u]
      have h1 : w_s * B.normVal V u R < 1 * (F / (100 * (k : ℝ))) := by
        calc w_s * B.normVal V u R < 1 * B.normVal V u R :=
              mul_lt_mul_of_pos_right hw_lt1 hRu_pos
          _ ≤ 1 * (F / (100 * (k : ℝ))) := by linarith
      have h2 : F / (100 * (k : ℝ)) < F / (4 * (k : ℝ)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        exact div_lt_div_of_pos_left hF_pos (by positivity) (by linarith)
      have h3 := hShell_ge t (Nat.succ_pos s.val)
      linarith
    have hEqQ : 1 + (1 + ((aud s).image B.buyerIdx).card) =
        2 + ((aud s).image B.buyerIdx).card := by omega
    rw [← hEqQ]
    refine (SpecWithCache.of_spec (B.spec_evalNormSlot V u (G_shell t)) Se Sc).bind
      fun valGt Se1 Sc1 hvalGt => ?_
    refine (SpecWithCache.of_spec (B.spec_markNormTarget V u (G_shell t) hvalGt hTarget_nn
      (hTarget_fit.trans_eq hvalGt.symm)) Se1 Sc1).bind fun x_s Se2 Sc2 _ => ?_
    exact (specWithCache_evalSlotOnFinset B V ((G_shell t).prefixAt x_s) (aud s) Se2 Sc2).map
      fun _ _ _ _ => trivial
  have hRunC := specWithCache_runFin (V := V) (k - 1) (fun _ _ => True)
    (fun s => 2 + ((aud s).image B.buyerIdx).card) _ hStepC ∅ ∅
  exact (hRunC.map fun _ _ _ _ => trivial).mono_budget
    (shellShift_image_query_bound B G_ent titleOrder)




end TK

end LeanCubic.UpperBound.TrialToolkit
