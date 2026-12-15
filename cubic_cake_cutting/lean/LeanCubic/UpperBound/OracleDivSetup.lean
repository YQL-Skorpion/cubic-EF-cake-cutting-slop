import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.DivisionToolkit

/-!
# Section B.4 setup for the physical division oracle (File 2 of 3)

This module prepares the inputs of the Appendix B physical division compiler on an atom-coalesced
bank `E` with at most `(1000 (k + 2))^10` segments.

1. **Parameter lemmas for a basis of dimension `d₀ ≤ 6`** (`d₀' ≤ 7` once an option statistic is
   adjoined): `sigma_and_Bmax_bounds7`, `eF_bounds_div7`, `width_bound_div7`,
   `small_pop_cost_bound7`, together with `excCard_le_rpow` (the `2H + 4` exceptional refund
   titles fit under `200 ⌈k^{1/20}⌉`) and `lam30_le_beta` (`β ≥ (1000k)^{-b₀}` with `b₀ ≤ 21000`
   gives `β ≥ Λ^{30}`).
2. **The `V`-free setup of Section B.4** (`buildDivSetup`): the normalized plan
   (`PhysicalDivision.FracDivPlan`) read from the recorded segment values, the within-part
   rematching with its supporting subsidies and positive-title bonuses, banks at rate `γ₀` for the
   positive parts, the equal balancing share, the colors and their processing order (exceptional
   titles first), the basis of the sequential tests, and the initial recorded chart. Every runtime
   value is computed from `bvals`, `plan`, `preScores` and `G_div`, never from `V`.
3. **The bounded-population division** (`runSmallPopDivision`, `runSmallPopDivision_spec`): for
   `2 ≤ k < 16`, one Section B.1 attempt with every positive buyer designated, followed by the
   conversion of the rounded pieces into title grants, one child per positive part, and the proof
   of all clauses of `PhysicalDivisionResult.Valid`, with the total output segment count bounded.
-/

namespace LeanCubic.UpperBound.OracleDivSetup

open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: Parameter lemmas for a basis of dimension `d₀ ≤ 6` -/

section Parameters

open DivisionToolkit

/-- The exceptional refund titles of a quantitative plan, at most `2 H + 4`, fit under the bound
`200 ⌈k^{1/20}⌉` used for the exceptional colors of Section B.1. -/
lemma excCard_le_rpow {k C_ref : ℕ} (hk : 1 ≤ k) (hC : C_ref ≤ 4) :
    2 * H_levels k + C_ref ≤ 200 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  set x := (k : ℝ) ^ ((1 : ℝ) / 20) with hx
  have hx1 : 1 ≤ x := by
    rw [hx]
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hlogk : Real.log (k : ℝ) = 20 * Real.log x := by
    rw [hx, Real.log_rpow hkpos]; ring
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ 20 * x := by
    rw [Real.log_mul (by norm_num) hkpos.ne', hlogk]
    linarith
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) :=
    Real.log_pos (by linarith)
  have hloglog : Real.log (Real.log (2 * (k : ℝ))) ≤ 20 * x := by
    have := Real.log_le_sub_one_of_pos hlog2k_pos
    linarith
  have hlog128 : 4 ≤ Real.log 128 := by
    have h : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    rw [h]; linarith
  have hratio : Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 ≤ 5 * x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hceil : (⌈Real.log (Real.log (2 * (k : ℝ))) / Real.log 128⌉₊ : ℝ) ≤ 5 * x + 1 := by
    rcases le_or_gt (Real.log (Real.log (2 * (k : ℝ))) / Real.log 128) 0 with h0 | h0
    · rw [Nat.ceil_eq_zero.mpr h0]; push_cast; linarith
    · have := (Nat.ceil_lt_add_one h0.le).le
      linarith
  have hH : (H_levels k : ℝ) ≤ 5 * x + 1 := by
    unfold H_levels
    rcases le_total 1 ⌈Real.log (Real.log (2 * (k : ℝ))) / Real.log 128⌉₊ with h | h
    · rw [max_eq_right h]; exact hceil
    · rw [max_eq_left h]; push_cast; linarith
  have hcx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hreal : ((2 * H_levels k + C_ref : ℕ) : ℝ) ≤ ((200 * ⌈x⌉₊ : ℕ) : ℝ) := by
    have hCR : (C_ref : ℝ) ≤ 4 := by exact_mod_cast hC
    push_cast
    nlinarith
  exact_mod_cast hreal

/-- **Basis size and total basis size for `d₀' ≤ 7`** (Section B.1 with the option statistic
adjoined): the analogue of `DivisionToolkit.sigma_and_Bmax_bounds`. -/
lemma sigma_and_Bmax_bounds7 {k d₀' h_exc : ℕ}
    (hk2 : 2 ≤ k) (hd₀' : d₀' ≤ 7)
    (h_exc_le : h_exc ≤ 200 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊) :
    let Bmax := d₀' + h_exc + 4
    let thr := ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊
    h_exc * Bmax + 4 * k * (d₀' + 4) ≤ divSigma0 * k ∧
    Bmax * (thr + 1) ≤ divSigma0 * k ∧
    ((2 * Bmax * k : ℕ) : ℝ) ≤ (k : ℝ) ^ divBDeg ∧
    (Bmax : ℝ) ≤ PhysicalDivision.P0 divL0 k := by
  intro Bmax thr
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_le : (d₀' : ℝ) ≤ 7 := by exact_mod_cast hd₀'
  have hrpow05_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := by
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hceil05 : (⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20))).le
    linarith
  have hrpow95_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (0.95 : ℝ) := by
    calc (1 : ℝ) = (k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (k : ℝ) ^ (0.95 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
  have hceil95 : ((thr + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ (0.95 : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (0.95 : ℝ))).le
    dsimp only [thr]
    push_cast
    linarith
  have hhR : (h_exc : ℝ) ≤ 400 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 : (h_exc : ℝ) ≤ 200 * (⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ : ℝ) := by exact_mod_cast h_exc_le
    linarith
  have hBmaxR : (Bmax : ℝ) ≤ 411 * (k : ℝ) ^ ((1 : ℝ) / 20) := by
    have hB : (Bmax : ℝ) = (d₀' : ℝ) + (h_exc : ℝ) + 4 := by dsimp [Bmax]; push_cast; ring
    rw [hB]
    linarith
  have hrpow_le_k : (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) := by
    calc (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  have hrpow10_le_k : (k : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) := by
    calc (k : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1R (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hreal : ((h_exc * Bmax + 4 * k * (d₀' + 4) : ℕ) : ℝ) ≤ ((divSigma0 * k : ℕ) : ℝ) := by
      have hprod : (h_exc : ℝ) * (Bmax : ℝ) ≤ 164400 * (k : ℝ) := by
        calc (h_exc : ℝ) * (Bmax : ℝ)
            ≤ (400 * (k : ℝ) ^ ((1 : ℝ) / 20)) * (411 * (k : ℝ) ^ ((1 : ℝ) / 20)) :=
              mul_le_mul hhR hBmaxR (by positivity) (by positivity)
          _ = 164400 * ((k : ℝ) ^ ((1 : ℝ) / 20) * (k : ℝ) ^ ((1 : ℝ) / 20)) := by ring
          _ = 164400 * (k : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_add hkpos]; norm_num
          _ ≤ 164400 * (k : ℝ) := mul_le_mul_of_nonneg_left hrpow10_le_k (by norm_num)
      have htail : 4 * (k : ℝ) * ((d₀' : ℝ) + 4) ≤ 44 * (k : ℝ) := by nlinarith
      unfold divSigma0
      push_cast at hprod ⊢
      linarith
    exact_mod_cast hreal
  · have hreal : ((Bmax * (thr + 1) : ℕ) : ℝ) ≤ ((divSigma0 * k : ℕ) : ℝ) := by
      have hprod : (Bmax : ℝ) * ((thr + 1 : ℕ) : ℝ) ≤ 1233 * (k : ℝ) := by
        calc (Bmax : ℝ) * ((thr + 1 : ℕ) : ℝ)
            ≤ (411 * (k : ℝ) ^ ((1 : ℝ) / 20)) * (3 * (k : ℝ) ^ (0.95 : ℝ)) :=
              mul_le_mul hBmaxR hceil95 (by positivity) (by positivity)
          _ = 1233 * ((k : ℝ) ^ ((1 : ℝ) / 20) * (k : ℝ) ^ (0.95 : ℝ)) := by ring
          _ = 1233 * (k : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hkpos]; norm_num
          _ = 1233 * (k : ℝ) := by rw [Real.rpow_one]
      unfold divSigma0
      push_cast at hprod ⊢
      linarith
    exact_mod_cast hreal
  · have hBk : (Bmax : ℝ) ≤ 411 * (k : ℝ) :=
      hBmaxR.trans (mul_le_mul_of_nonneg_left hrpow_le_k (by norm_num))
    have h822 : (822 : ℝ) ≤ (k : ℝ) ^ 10 := by
      calc (822 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hk2R 10
    unfold divBDeg
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    calc 2 * (Bmax : ℝ) * (k : ℝ)
        ≤ 2 * (411 * (k : ℝ)) * (k : ℝ) := by nlinarith
      _ = 822 * (k : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 10 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h822 (by positivity)
      _ = (k : ℝ) ^ 12 := by ring
  · have hBk : (Bmax : ℝ) ≤ 411 * (k : ℝ) :=
      hBmaxR.trans (mul_le_mul_of_nonneg_left hrpow_le_k (by norm_num))
    unfold PhysicalDivision.P0 divL0
    push_cast
    linarith

lemma divD0_eq : divD0 = 700 := by unfold divD0; rfl

lemma P0_ge (k : ℕ) : 1000 * ((k : ℝ) + 2) ≤ PhysicalDivision.P0 divL0 k := by
  unfold PhysicalDivision.P0 divL0; push_cast; linarith

lemma P0_pos (k : ℕ) : 0 < PhysicalDivision.P0 divL0 k := by
  have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

lemma P0_ge_one (k : ℕ) : 1 ≤ PhysicalDivision.P0 divL0 k := by
  have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

lemma lam_pos (k : ℕ) : 0 < PhysicalDivision.Lam divL0 divD0 k := by
  unfold PhysicalDivision.Lam; exact pow_pos (inv_pos.mpr (P0_pos k)) divD0

lemma lam_le_one (k : ℕ) : PhysicalDivision.Lam divL0 divD0 k ≤ 1 := by
  unfold PhysicalDivision.Lam
  exact pow_le_one₀ (inv_nonneg.mpr (P0_pos k).le) (inv_le_one_of_one_le₀ (P0_ge_one k))

private lemma inv_pow_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (N : ℕ) :
    (y ^ N)⁻¹ ≤ (x ^ N)⁻¹ :=
  inv_anti₀ (pow_pos hx N) (pow_le_pow_left₀ hx.le hxy N)

private lemma inv_pow_anti_exp {x : ℝ} (hx : 1 ≤ x) {m N : ℕ} (hmN : m ≤ N) :
    (x ^ N)⁻¹ ≤ (x ^ m)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) m) (pow_le_pow_right₀ hx hmN)

/-- An ordinary plan with `β ≥ (1000 k)^{-b₀}` and `b₀ ≤ 21000` satisfies `β ≥ Λ^{30}`
(Section B.4, line 1705, with `D₀ = 700`). -/
lemma lam30_le_beta {k b_0 : ℕ} (hk : 1 ≤ k) (hb0 : b_0 ≤ 21000) {β : ℝ}
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ β) :
    (PhysicalDivision.Lam divL0 divD0 k) ^ 30 ≤ β := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith
  have hNP : 1000 * (k : ℝ) ≤ PhysicalDivision.P0 divL0 k := by
    have := P0_ge k; linarith
  have hNpos : (0 : ℝ) < 1000 * (k : ℝ) := by linarith
  have h1 : (PhysicalDivision.Lam divL0 divD0 k) ^ 30 =
      ((PhysicalDivision.P0 divL0 k) ^ 21000)⁻¹ := by
    have h30 : divD0 * 30 = 21000 := by rw [divD0_eq]
    unfold PhysicalDivision.Lam
    rw [← pow_mul, inv_pow, h30]
  have h2 : ((PhysicalDivision.P0 divL0 k) ^ 21000)⁻¹ ≤ ((1000 * (k : ℝ)) ^ 21000)⁻¹ :=
    inv_pow_anti hNpos hNP 21000
  have h3 : ((1000 * (k : ℝ)) ^ 21000)⁻¹ ≤ (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact inv_pow_anti_exp hN1 hb0
  rw [h1]; exact h2.trans (h3.trans hβ)

/-- **Test thresholds for `d₀' ≤ 7`**: the analogue of `DivisionToolkit.eF_bounds_div` with the
total basis size `σ` bounded by `sigma_and_Bmax_bounds7`. -/
lemma eF_bounds_div7 {k b_0 σ : ℕ} {β : ℝ}
    (hk2 : 2 ≤ k) (hb0 : b_0 ≤ 21000)
    (hβ_ge : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ β) (hβ_le : β ≤ 1)
    (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ divSigma0 * k) :
    let eO := PhysicalDivision.etaTol divL0 divD0 k β / (σ : ℝ)
    let eF := PhysicalDivision.deltaTol divL0 divD0 k β / (σ : ℝ)
    0 < eF ∧ eF ≤ eO ∧ 0 < eO ∧ eF < 8 ∧ 8 / eF ≤ (k : ℝ) ^ divBErr :=
  eF_bounds_div hk2 (lam30_le_beta (by omega) hb0 hβ_ge) hβ_le hσ1 hσ_le

/-- **Separating-gap width for `d₀' ≤ 7`**: the analogue of `DivisionToolkit.width_bound_div`
with `B_max = d₀' + h + 4` and an input chart of at most `(1000 (k + 2))^{10}` segments. -/
lemma width_bound_div7 {k σ d₀' h_exc ordB_len p : ℕ} {β : ℝ}
    (hk2 : 2 ≤ k) (hβ_pos : 0 < β)
    (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ divSigma0 * k) (hd₀' : d₀' ≤ 7)
    (h_exc_le : h_exc ≤ 200 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊)
    (hord_le : ordB_len ≤ 2 * k) (hp_le : p ≤ k) :
    let thr : ℕ := ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊
    let W : ℕ := (ordB_len + 2 * p + thr + 1) *
      concreteStepRoundEnds divBDeg divBErr (d₀' + h_exc + 4) (thr + k)
    let Nglob : ℕ := (divL0 * (k + 2)) ^ 10 + (k + 2) * W
    let η : ℝ := PhysicalDivision.etaTol divL0 divD0 k β
    let eO : ℝ := η / (σ : ℝ)
    η / PhysicalDivision.P0 divL0 k ^ divA0 ≤ 3 * eO / (8 * (k : ℝ) * (Nglob : ℝ)) :=
  width_bound_div hk2 hβ_pos hσ1 hσ_le (sigma_and_Bmax_bounds7 hk2 hd₀' h_exc_le).2.2.2
    hord_le hp_le

/-- **Bounded-population query budget for `d₀' ≤ 7`**: the analogue of
`DivisionToolkit.small_pop_cost_bound_16` with `B_max = d₀' + h + 4`, `h ≤ k`. -/
lemma small_pop_cost_bound7 {k b_0 σ d₀' h_exc ordB_len : ℕ} {β : ℝ}
    (hk2 : 2 ≤ k) (hk_lt : k < divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ_ge : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ β)
    (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ divSigma0 * k) (hd₀' : d₀' ≤ 7) (hh : h_exc ≤ k)
    (hord : ordB_len ≤ 2 * k) :
    let eF := PhysicalDivision.deltaTol divL0 divD0 k β / (σ : ℝ)
    (ordB_len + divCutoffK0 + 1) *
      (concreteGeneralRoundCost eF k (d₀' + h_exc + 4) (2 * divCutoffK0) +
        divCutoffK0 * concreteGeneralRoundEnds eF k (d₀' + h_exc + 4) (2 * divCutoffK0)) ≤
      divSmallPopBudget :=
  small_pop_cost_bound_16 hk2 hk_lt (lam30_le_beta (by omega) hb0 hβ_ge) hσ1 hσ_le
    (by unfold divCutoffK0 at hk_lt; omega) hord

end Parameters


/-! ## Section 2: The `V`-free setup of Section B.4 -/

section Setup

/-- The runtime inputs of a division: the bank `E`, the recorded segment values, the open graph,
the fixed scores, the unspent account and the raw plan. -/
structure DivIn (k : ℕ) where
  E : Chart
  bvals : Fin k → List ℝ
  G : BipOpenGraph (Fin k) (Fin k)
  preScores : Fin k → Fin k → ℝ
  acct : UnspentAccount k E
  plan : RawDivisionPlan k E

/-- The step integral `∫_E g dv_a`, read from the recorded segment values `bvals a`. -/
noncomputable def recStepInt {k : ℕ} (E : Chart) (bvals : Fin k → List ℝ) (g : StepFn E)
    (a : Fin k) : ℝ :=
  ∑ r : Fin E.segs.length, g r * listAtZero (bvals a) r.1

lemma recStepInt_eq {k : ℕ} {E : Chart} (hE : E.Valid) {bvals : Fin k → List ℝ}
    {v : Fin k → CakeValuation}
    (hbvals : ∀ a, bvals a = E.segs.map (fun s => (v a).val (Set.Icc s.a s.b)))
    (g : StepFn E) (a : Fin k) :
    recStepInt E bvals g a = stepIntegral E g (v a) := by
  have hm := matchesRecorded_of_bankVals hE hbvals
  unfold recStepInt stepIntegral
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hm a r]

lemma tauK_eq_tauParam (k : ℕ) : PhysicalDivision.tauK k = tauParam k := by
  unfold PhysicalDivision.tauK tauParam PhysicalDivision.bigN
  push_cast
  rw [inv_pow]

lemma tauParam_anti {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) : tauParam k ≤ tauParam m := by
  unfold tauParam
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 12)

lemma tauParam_le_one (k : ℕ) (hk : 1 ≤ k) : tauParam k ≤ 1 := by
  unfold tauParam
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

/-- The colors of a bounded-population division: `inl l` is title `l`, and `inr a` is the bank of
the positive part led by buyer `a`. -/
abbrev SColor (k : ℕ) := Fin k ⊕ Fin k

namespace DivIn

variable {k : ℕ} (I : DivIn k)

/-- Recorded bank value `v_a(E)`. -/
noncomputable def tot (a : Fin k) : ℝ := (I.bvals a).sum

/-- The plan in bank units: `(A_{a l} + ∫_E f_l dv_a) / v_a(E)`, read from the records. -/
noncomputable def table (a l : Fin k) : ℝ :=
  (I.preScores a l + recStepInt I.E I.bvals (I.plan.f l) a) / I.tot a

/-- The normalized fractional division plan of Section B.4 (in bank units). -/
noncomputable def frac : PhysicalDivision.FracDivPlan (Fin k) (Fin k) (Option ℕ) where
  A := I.table
  G := I.G
  M₀ := I.plan.M
  pos := fun a => (I.plan.part a).isSome
  part := I.plan.part
  β := I.plan.beta
  S := I.plan.spare

/-- The positive buyers, those of a positive part. -/
noncomputable def posSet : Finset (Fin k) := Finset.univ.filter fun a => (I.plan.part a).isSome = true

/-- The within-part rematching of Section B.4 (null buyers frozen). -/
noncomputable def M' : Fin k ≃ Fin k := I.frac.rematch

/-- The supporting subsidy of title `l` (Section A.1). -/
noncomputable def subsidy (l : Fin k) : ℝ := I.frac.rematchSubsidy l

/-- The positive-title bonus `β / (8k)`. -/
noncomputable def bonus (l : Fin k) : ℝ := I.frac.titleBonus l

/-- Buyer `a` leads its part: it is positive and the smallest buyer of its part. -/
def IsLeader (a : Fin k) : Prop :=
  (I.plan.part a).isSome = true ∧ ∀ a' : Fin k, I.plan.part a' = I.plan.part a → a ≤ a'

/-- The leaders of the positive parts, one per part, in increasing order. -/
noncomputable def leaders : List (Fin k) :=
  (List.finRange k).filter fun a => decide (I.IsLeader a)

/-- The number of positive parts. -/
noncomputable def nparts : ℕ := I.leaders.length

/-- The bank rate `γ₀ = β / P₀³` of every positive part. -/
noncomputable def γ₀ : ℝ := PhysicalDivision.gamma0 DivisionToolkit.divL0 k I.plan.beta

/-- The balancing share of every title on a first attempt: the spare left after the subsidies,
the bonuses and the banks, divided equally among the titles. -/
noncomputable def eqShare : ℝ :=
  (I.plan.spare - ∑ l, I.subsidy l - ∑ l, I.bonus l - I.nparts * I.γ₀) / k

/-- The constant rate added to title `l`. -/
noncomputable def titleConst (l : Fin k) : ℝ := I.subsidy l + I.bonus l + I.eqShare

/-- The step rate of title `l` on `E`. -/
noncomputable def titleRate (l : Fin k) : StepFn I.E := fun r => I.plan.f l r + I.titleConst l

/-- The rates of the colors as functions on the line (zero off the segments of `E`). -/
noncomputable def rate : SColor k → ℝ → ℝ
  | .inl l => DivisionToolkit.liftStepFn I.E (I.titleRate l) 0
  | .inr _ => DivisionToolkit.liftStepFn I.E (fun _ => I.γ₀) 0

/-- A set of exceptional titles in the sense of `HasQuantBounds`: at most `h_max` titles carrying
all refunds, outside of which the plan's rates lie in the span of six step functions containing
the constant `1`. -/
def ExcOK (h_max : ℕ) (exc : Finset (Fin k)) : Prop :=
  exc.card ≤ h_max ∧ (∀ b : Fin k, b ∉ exc → ∀ r : Fin I.E.segs.length, I.acct.refund b r = 0) ∧
    ∃ basis : Fin 6 → StepFn I.E,
      (1 : StepFn I.E) ∈ Submodule.span ℝ (Set.range basis) ∧
      ∀ b : Fin k, b ∉ exc → I.plan.f b ∈ Submodule.span ℝ (Set.range basis)

/-- The chosen exceptional titles (all titles if there is no valid choice). -/
noncomputable def exc (h_max : ℕ) : Finset (Fin k) :=
  if h : ∃ exc, I.ExcOK h_max exc then Classical.choose h else Finset.univ

lemma exc_spec {h_max : ℕ} (h : ∃ exc, I.ExcOK h_max exc) : I.ExcOK h_max (I.exc h_max) := by
  unfold exc; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- The exceptional titles first, then the other titles. -/
noncomputable def titleOrder (exc : Finset (Fin k)) : List (Fin k) :=
  (List.finRange k).filter (fun l => decide (l ∈ exc)) ++
    (List.finRange k).filter (fun l => !decide (l ∈ exc))

/-- The processing order of the colors: exceptional titles, other titles, then the banks of the
positive parts. -/
noncomputable def order (exc : Finset (Fin k)) : List (SColor k) :=
  (titleOrder exc).map Sum.inl ++ I.leaders.map Sum.inr

/-- The exceptional colors. -/
def excColors (exc : Finset (Fin k)) : Finset (SColor k) := exc.map Function.Embedding.inl

/-- Basis sizes of the sequential tests (Section B.1 with `d₀ = 6`). -/
noncomputable def Bc (exc : Finset (Fin k)) (c : SColor k) : ℕ :=
  if c ∈ excColors exc then 6 + (excColors exc).card + 2 else 6 + 2

/-- The largest basis size. -/
def Bmax (exc : Finset (Fin k)) : ℕ := 8 + exc.card

/-- The total basis size `σ = ∑_c B_c`. -/
noncomputable def σ (exc : Finset (Fin k)) : ℕ := ((I.order exc).map (Bc exc)).sum

end DivIn

end Setup

/-! ## Section 3: Semantic facts about the setup -/

section SetupFacts

variable {k : ℕ}

namespace DivIn

variable (I : DivIn k) (v : Fin k → CakeValuation)

/-- The records of the bank are correct for the profile `v`. -/
structure Recorded : Prop where
  E_valid : I.E.Valid
  bvals : ∀ a, I.bvals a = I.E.segs.map (fun s => (v a).val (Set.Icc s.a s.b))

/-- The facts about a proper fractional division plan that Section B.4 uses, stated for the raw
plan. -/
structure PlanFacts : Prop where
  f_nonneg : ∀ l r, 0 ≤ I.plan.f l r
  const_spare : ∀ r, 1 - ∑ l, I.plan.f l r = I.plan.spare
  beta_pos : 0 < I.plan.beta
  beta_le : I.plan.beta ≤ I.plan.spare
  matching : I.G.IsPerfectMatching I.plan.M
  part_none : ∀ a, I.plan.part a = none ↔ (v a).val I.E.toSet = 0
  within : ∀ a l, 0 < (v a).val I.E.toSet → (a, l) ∈ I.G.edges →
    I.plan.part (I.plan.M.symm l) = I.plan.part a →
    (I.preScores a l + stepIntegral I.E (I.plan.f l) (v a)) -
      (I.preScores a (I.plan.M a) + stepIntegral I.E (I.plan.f (I.plan.M a)) (v a)) ≤
      tauParam k * I.plan.beta * (v a).val I.E.toSet
  lead : ∀ a l, 0 < (v a).val I.E.toSet → (a, l) ∈ I.G.edges →
    I.plan.part (I.plan.M.symm l) ≠ I.plan.part a →
    4 * I.plan.beta * (v a).val I.E.toSet ≤
      (I.preScores a (I.plan.M a) + stepIntegral I.E (I.plan.f (I.plan.M a)) (v a)) -
        (I.preScores a l + stepIntegral I.E (I.plan.f l) (v a))
  null : ∀ a l, (v a).val I.E.toSet = 0 → (a, l) ∈ I.G.edges →
    I.preScores a l ≤ I.preScores a (I.plan.M a)
  proper : 2 ≤ (Finset.univ.image I.plan.part).card

variable {I v}

lemma planFacts (hR : I.Recorded v) (hplan : I.plan.IsProperPlan I.G I.preScores v) :
    I.PlanFacts v := by
  obtain ⟨E, bvals, G, preScores, acct, plan⟩ := I
  change plan.IsProperPlan G preScores v at hplan
  obtain ⟨P, hP, hprop⟩ := hplan
  subst hP
  have hE : E.Valid := hR.E_valid
  have h1 : ∀ a, stepIntegral E 1 (v a) = (v a).val E.toSet := fun a => stepIntegral_one hE (v a)
  refine ⟨P.f_nonneg, P.const_spare, P.beta_pos, P.beta_le_spare, P.is_matching,
    fun a => by rw [← h1 a]; exact P.part_none_iff a, ?_, ?_, ?_, hprop⟩
  · intro a l hpos hedge hpart
    have h := P.within_shortfall a l (by rw [h1 a]; exact hpos) hedge hpart
    simp only [Pi.one_apply, one_mul, Fintype.card_fin] at h
    rw [h1 a] at h
    exact h
  · intro a l hpos hedge hpart
    have h := P.outside_lead a l (by rw [h1 a]; exact hpos) hedge hpart
    simp only [Pi.one_apply, one_mul] at h
    rw [h1 a] at h
    exact h
  · intro a l hzero hedge
    exact (P.null_favorite a l (by rw [h1 a]; exact hzero) hedge).1

variable (hR : I.Recorded v)
include hR

lemma tot_eq (a : Fin k) : I.tot a = (v a).val I.E.toSet :=
  sum_bankVals_eq_val hR.E_valid hR.bvals a

lemma table_eq (a l : Fin k) :
    I.table a l = (I.preScores a l + stepIntegral I.E (I.plan.f l) (v a)) /
      (v a).val I.E.toSet := by
  unfold table
  rw [recStepInt_eq hR.E_valid hR.bvals, tot_eq hR]

omit hR in
lemma pos_iff (hF : I.PlanFacts v) (a : Fin k) :
    (I.plan.part a).isSome = true ↔ 0 < (v a).val I.E.toSet := by
  rw [Option.isSome_iff_ne_none, Ne, hF.part_none a]
  have := (v a).val_nonneg I.E.toSet
  constructor
  · intro h; exact lt_of_le_of_ne this (Ne.symm h)
  · intro h; exact h.ne'

/-- The normalized plan is a valid `FracDivPlan` (Section B.4, line 1689). -/
lemma frac_valid (hF : I.PlanFacts v) : I.frac.Valid := by
  refine ⟨hF.beta_pos, hF.beta_le, hF.matching, ?_, ?_⟩
  · intro a ha l hl hpart
    have hu : 0 < (v a).val I.E.toSet := (pos_iff hF a).mp ha
    have h := hF.within a l hu hl hpart
    show I.table a l - I.table a (I.plan.M a) ≤ PhysicalDivision.tauK (Fintype.card (Fin k)) *
      I.plan.beta
    rw [table_eq hR, table_eq hR, Fintype.card_fin, tauK_eq_tauParam, ← sub_div,
      div_le_iff₀ hu]
    exact h
  · intro a ha l hl hpart
    have hu : 0 < (v a).val I.E.toSet := (pos_iff hF a).mp ha
    have h := hF.lead a l hu hl hpart
    show I.table a l + 4 * I.plan.beta ≤ I.table a (I.plan.M a)
    rw [table_eq hR, table_eq hR]
    rw [← sub_nonneg] at h ⊢
    have : (I.preScores a (I.plan.M a) + stepIntegral I.E (I.plan.f (I.plan.M a)) (v a)) /
        (v a).val I.E.toSet - ((I.preScores a l + stepIntegral I.E (I.plan.f l) (v a)) /
        (v a).val I.E.toSet + 4 * I.plan.beta) =
        ((I.preScores a (I.plan.M a) + stepIntegral I.E (I.plan.f (I.plan.M a)) (v a)) -
          (I.preScores a l + stepIntegral I.E (I.plan.f l) (v a)) -
          4 * I.plan.beta * (v a).val I.E.toSet) / (v a).val I.E.toSet := by
      field_simp
      ring
    rw [this]
    exact div_nonneg h hu.le

end DivIn

end SetupFacts

/-! ## Section 4: Leaders, rates and the tests of Section B.1 -/

section Rates

variable {k : ℕ}

/-- With default `0`, a lifted step function is a sum of indicators. -/
lemma liftStepFn_zero (E : Chart) (g : StepFn E) (y : ℝ) :
    DivisionToolkit.liftStepFn E g 0 y =
      ∑ r : Fin E.segs.length, (DivisionToolkit.segIcoSet E r).indicator (fun _ => g r) y := by
  unfold DivisionToolkit.liftStepFn
  simp

lemma liftStepFn_nonneg (E : Chart) {g : StepFn E} (hg : ∀ r, 0 ≤ g r) (y : ℝ) :
    0 ≤ DivisionToolkit.liftStepFn E g 0 y := by
  rw [liftStepFn_zero]
  exact Finset.sum_nonneg fun r _ => Set.indicator_nonneg (fun _ _ => hg r) y

/-- Lifting with default `0` is linear. -/
lemma liftStepFn_lin (E : Chart) {m : ℕ} (c : Fin m → ℝ) (g : Fin m → StepFn E) (y : ℝ) :
    DivisionToolkit.liftStepFn E (fun r => ∑ t, c t * g t r) 0 y =
      ∑ t, c t * DivisionToolkit.liftStepFn E (g t) 0 y := by
  simp only [liftStepFn_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hy : y ∈ DivisionToolkit.segIcoSet E r
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- A step function in the span of a family is a combination of it, pointwise. -/
lemma exists_coeffs_of_mem_span {E : Chart} {basis : Fin 6 → StepFn E} {g : StepFn E}
    (h : g ∈ Submodule.span ℝ (Set.range basis)) :
    ∃ c : Fin 6 → ℝ, ∀ r, g r = ∑ t, c t * basis t r := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  refine ⟨c, fun r => ?_⟩
  rw [← hc, Finset.sum_apply]
  simp [smul_eq_mul]

namespace DivIn

variable (I : DivIn k)

lemma mem_leaders {a : Fin k} : a ∈ I.leaders ↔ I.IsLeader a := by
  simp [leaders]

lemma leaders_nodup : I.leaders.Nodup := (List.nodup_finRange k).filter _

lemma nparts_le : I.nparts ≤ k := by
  unfold nparts leaders
  calc _ ≤ (List.finRange k).length := List.length_filter_le _ _
    _ = k := List.length_finRange

/-- Every positive part has a leader. -/
lemma exists_leader {a : Fin k} (ha : (I.plan.part a).isSome = true) :
    ∃ a₀ ∈ I.leaders, I.plan.part a₀ = I.plan.part a := by
  let S := Finset.univ.filter fun a' : Fin k => I.plan.part a' = I.plan.part a
  have hS : S.Nonempty := ⟨a, by simp [S]⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · have hmem := S.min'_mem hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [mem_leaders]
    refine ⟨by rw [hmem]; exact ha, fun a' ha' => ?_⟩
    exact S.min'_le a' (by simp [S, ha', hmem])
  · have hmem := S.min'_mem hS
    simpa [S] using hmem

/-- A part has at most one leader. -/
lemma leader_unique {a₁ a₂ : Fin k} (h₁ : a₁ ∈ I.leaders) (h₂ : a₂ ∈ I.leaders)
    (h : I.plan.part a₁ = I.plan.part a₂) : a₁ = a₂ := by
  rw [mem_leaders] at h₁ h₂
  exact le_antisymm (h₁.2 a₂ h.symm) (h₂.2 a₁ h)

lemma subsidy_nonneg (l : Fin k) : 0 ≤ I.subsidy l := I.frac.rematchSubsidy_nonneg l

variable {I} {v : Fin k → CakeValuation}

lemma bonus_nonneg (hF : I.PlanFacts v) (l : Fin k) : 0 ≤ I.bonus l := by
  unfold bonus PhysicalDivision.FracDivPlan.titleBonus
  have := hF.beta_pos
  split_ifs
  · show 0 ≤ I.plan.beta / (8 * (Fintype.card (Fin k) : ℝ)); positivity
  · exact le_rfl

lemma γ₀_pos (hF : I.PlanFacts v) : 0 < I.γ₀ := by
  unfold γ₀ PhysicalDivision.gamma0
  exact div_pos hF.beta_pos (pow_pos (P0_pos k) 3)

/-- The spare left for the balancing share exceeds `3S/8` (Section B.4, lines 1700–1714). -/
lemma spare_left_gt (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) :
    3 * I.plan.spare / 8 <
      I.plan.spare - ∑ l, I.subsidy l - ∑ l, I.bonus l - I.nparts * I.γ₀ := by
  have hV := frac_valid hR hF
  have h := I.frac.plan_spare_after_banks_gt hV (by rw [Fintype.card_fin]; exact hk)
    (L₀ := DivisionToolkit.divL0) (nparts := I.nparts) (by unfold DivisionToolkit.divL0; norm_num)
    (by rw [Fintype.card_fin]; exact I.nparts_le) (opt := 0)
    (by have := hF.beta_pos; have := hF.beta_le; show (0 : ℝ) < I.plan.spare / 4; linarith)
  rw [Fintype.card_fin, sub_zero] at h
  exact h

lemma eqShare_pos (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) : 0 < I.eqShare := by
  have h := spare_left_gt hR hF hk
  have hS : 0 < I.plan.spare := lt_of_lt_of_le hF.beta_pos hF.beta_le
  unfold eqShare
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (by linarith) hkR

lemma titleConst_nonneg (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (l : Fin k) :
    0 ≤ I.titleConst l := by
  unfold titleConst
  have := I.subsidy_nonneg l; have := bonus_nonneg hF l; have := eqShare_pos hR hF hk
  linarith

lemma titleRate_nonneg (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (l : Fin k)
    (r : Fin I.E.segs.length) : 0 ≤ I.titleRate l r := by
  unfold titleRate
  have := hF.f_nonneg l r; have := titleConst_nonneg hR hF hk l
  linarith

/-- On every segment the title rates and the banks add up to one (Section B.4, lines
1700–1714, `rates_sum_to_one`). -/
lemma titleRate_sum (hF : I.PlanFacts v) (hk : 1 ≤ k) (r : Fin I.E.segs.length) :
    ∑ l, I.titleRate l r + I.nparts * I.γ₀ = 1 := by
  have hkR : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  have hsp := hF.const_spare r
  unfold titleRate titleConst eqShare
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  linarith

lemma rate_nonneg (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (c : SColor k)
    (y : ℝ) : 0 ≤ I.rate c y := by
  cases c with
  | inl l => exact liftStepFn_nonneg I.E (titleRate_nonneg hR hF hk l) y
  | inr _ => exact liftStepFn_nonneg I.E (fun _ => (γ₀_pos hF).le) y

lemma rate_on_seg (hR : I.Recorded v) {r : Fin I.E.segs.length} {y : ℝ}
    (hy : y ∈ DivisionToolkit.segIcoSet I.E r) (c : SColor k) :
    I.rate c y = match c with
      | .inl l => I.titleRate l r
      | .inr _ => I.γ₀ := by
  cases c with
  | inl l => exact DivisionToolkit.liftStepFn_on_seg hR.E_valid _ _ r hy
  | inr _ => exact DivisionToolkit.liftStepFn_on_seg hR.E_valid _ _ r hy

variable (I)

lemma titleOrder_perm (exc : Finset (Fin k)) : (titleOrder exc).Perm (List.finRange k) :=
  List.filter_append_perm _ _

lemma sum_titleOrder {M : Type*} [AddCommMonoid M] (exc : Finset (Fin k)) (g : Fin k → M) :
    ((titleOrder exc).map g).sum = ∑ l, g l := by
  rw [((titleOrder_perm exc).map g).sum_eq, Fin.sum_univ_def]

lemma order_nodup (exc : Finset (Fin k)) : (I.order exc).Nodup := by
  unfold order
  rw [List.nodup_append]
  refine ⟨((titleOrder_perm exc).nodup_iff.mpr (List.nodup_finRange k)).map Sum.inl_injective,
    I.leaders_nodup.map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr hxy

lemma length_order (exc : Finset (Fin k)) : (I.order exc).length = k + I.nparts := by
  unfold order nparts
  rw [List.length_append, List.length_map, List.length_map, (titleOrder_perm exc).length_eq,
    List.length_finRange]

lemma order_ne_nil (hk : 1 ≤ k) (exc : Finset (Fin k)) : I.order exc ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_order] at this
  simp at this; omega

lemma mem_order_inl (exc : Finset (Fin k)) (l : Fin k) : Sum.inl l ∈ I.order exc := by
  unfold order
  refine List.mem_append_left _ (List.mem_map.mpr ⟨l, ?_, rfl⟩)
  exact (titleOrder_perm exc).mem_iff.mpr (List.mem_finRange l)

lemma mem_order_inr (exc : Finset (Fin k)) {a : Fin k} :
    Sum.inr a ∈ I.order exc ↔ a ∈ I.leaders := by
  unfold order
  simp

lemma excFirst (exc : Finset (Fin k)) : PhysicalDivision.ExcFirst (excColors exc) (I.order exc) := by
  refine ⟨((List.finRange k).filter (fun l => decide (l ∈ exc))).map Sum.inl,
    ((List.finRange k).filter (fun l => !decide (l ∈ exc))).map Sum.inl ++ I.leaders.map Sum.inr,
    by simp [order, titleOrder], ?_, ?_⟩
  · intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_filter, decide_eq_true_eq] at hl
    simp [excColors, hl.2]
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        at hl
      simp [excColors, hl.2]
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
      simp [excColors]

lemma Bc_le (exc : Finset (Fin k)) (c : SColor k) : Bc exc c ≤ Bmax exc := by
  unfold Bc Bmax excColors
  rw [Finset.card_map]
  split_ifs <;> omega

lemma Bc_ge (exc : Finset (Fin k)) (c : SColor k) : 8 ≤ Bc exc c := by
  unfold Bc; split_ifs <;> omega

lemma σ_le (exc : Finset (Fin k)) : σ I exc ≤ (k + I.nparts) * Bmax exc := by
  unfold σ
  rw [← I.length_order exc]
  have := List.sum_le_length_nsmul ((I.order exc).map (Bc exc)) (Bmax exc)
    (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact Bc_le exc c)
  simpa using this

lemma σ_ge (hk : 1 ≤ k) (exc : Finset (Fin k)) : 8 ≤ σ I exc := by
  unfold σ
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (I.order_ne_nil hk exc)
  have h1 : Bc exc c ≤ ((I.order exc).map (Bc exc)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  have := Bc_ge exc c
  omega

variable {I}

/-- On every segment the rates of all colors in the processing order add up to one. -/
lemma order_sum_on_seg (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k)
    (exc : Finset (Fin k)) {r : Fin I.E.segs.length} {y : ℝ}
    (hy : y ∈ DivisionToolkit.segIcoSet I.E r) :
    ((I.order exc).map fun c => I.rate c y).sum = 1 := by
  unfold order
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((titleOrder exc).map (fun l => I.rate (Sum.inl l) y)).sum = ∑ l, I.titleRate l r := by
    rw [sum_titleOrder]
    exact Finset.sum_congr rfl fun l _ => rate_on_seg hR hy (Sum.inl l)
  have h2 : (I.leaders.map (fun a => I.rate (Sum.inr a) y)).sum = I.nparts * I.γ₀ := by
    have : I.leaders.map (fun a => I.rate (Sum.inr a) y) = I.leaders.map (fun _ => I.γ₀) :=
      List.map_congr_left fun a _ => rate_on_seg hR hy (Sum.inr a)
    rw [this, List.map_const', List.sum_replicate, nsmul_eq_mul]
    rfl
  simp only [Function.comp_def]
  rw [h1, h2]
  exact titleRate_sum hF hk r

/-- The rates of the non-exceptional colors lie in the span of six lifted step functions
(Section B.1 with `d₀ = 6`). -/
lemma rate_span {h_max : ℕ} {exc : Finset (Fin k)} (hexc : I.ExcOK h_max exc) :
    ∃ w : Fin 6 → ℝ → ℝ, ∀ c, c ∉ excColors exc →
      ∃ a : Fin 6 → ℝ, ∀ y, I.rate c y = ∑ t, a t * w t y := by
  obtain ⟨-, -, basis, hone, hspan⟩ := hexc
  obtain ⟨β1, hβ1⟩ := exists_coeffs_of_mem_span hone
  refine ⟨fun t => DivisionToolkit.liftStepFn I.E (basis t) 0, fun c hc => ?_⟩
  cases c with
  | inl l =>
      have hl : l ∉ exc := by intro h; exact hc (by simp [excColors, h])
      obtain ⟨α, hα⟩ := exists_coeffs_of_mem_span (hspan l hl)
      refine ⟨fun t => α t + I.titleConst l * β1 t, fun y => ?_⟩
      have heq : I.titleRate l = fun r => ∑ t, (α t + I.titleConst l * β1 t) * basis t r := by
        funext r
        have h1 := hβ1 r
        simp only [Pi.one_apply] at h1
        simp only [titleRate, hα r, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
          ← h1, mul_one]
      show DivisionToolkit.liftStepFn I.E (I.titleRate l) 0 y = _
      rw [heq, liftStepFn_lin]
  | inr a =>
      refine ⟨fun t => I.γ₀ * β1 t, fun y => ?_⟩
      have heq : (fun _ : Fin I.E.segs.length => I.γ₀) =
          fun r => ∑ t, (I.γ₀ * β1 t) * basis t r := by
        funext r
        have h1 := hβ1 r
        simp only [Pi.one_apply] at h1
        simp only [mul_assoc, ← Finset.mul_sum, ← h1, mul_one]
      show DivisionToolkit.liftStepFn I.E (fun _ => I.γ₀) 0 y = _
      rw [heq, liftStepFn_lin]

end DivIn

end Rates

/-! ## Section 5: The bounded-population attempt of Section B.1 -/

section SmallAttempt

variable {k : ℕ}

namespace DivIn

variable (I : DivIn k)

/-- Ordinary test threshold `e_o = η / σ`. -/
noncomputable def eO (exc : Finset (Fin k)) : ℝ :=
  PhysicalDivision.etaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta /
    (σ I exc : ℝ)

/-- Designated test threshold `e_f = δ / σ`. -/
noncomputable def eF (exc : Finset (Fin k)) : ℝ :=
  PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta /
    (σ I exc : ℝ)

/-- Parameters of the bounded-population attempt: every positive buyer is designated, the class
budget is `k` and the rank threshold `2k + 2` is never reached (Section B.4, lines 1832–1834). -/
noncomputable def spP (exc : Finset (Fin k)) : PhysicalDivision.B1Params k (SColor k) :=
  ⟨I.posSet, I.posSet, I.rate, I.tot, I.eO exc, I.eF exc, k, 2 * k + 2⟩

/-- The initial recorded chart: one piece per positive-width segment of `E`, read from `bvals`
without queries. -/
noncomputable def initChart : List (PhysicalDivision.RPiece k (SColor k)) :=
  DivisionToolkit.stepModeInitChart k (SColor k) I.E I.bvals

/-- One representative class: every buyer is represented by a fixed positive buyer. -/
noncomputable def rep0 (a : Fin k) : Fin k :=
  if h : ∃ a', (I.plan.part a').isSome = true then Classical.choose h else a

/-- The initial state of the attempt. -/
noncomputable def spSt0 (exc : Finset (Fin k)) : PhysicalDivision.B1State k (SColor k) :=
  ⟨I.initChart, I.order exc, I.rep0, []⟩

/-- Query cost of one rounding call (Lemma A.5, general form). -/
noncomputable def spCost (exc : Finset (Fin k)) : ℕ → ℕ → ℕ :=
  DivisionToolkit.concreteGeneralRoundCost (I.eF exc) k

/-- New public ends of one rounding call. -/
noncomputable def spEnds (exc : Finset (Fin k)) : ℕ → ℕ → ℕ :=
  DivisionToolkit.concreteGeneralRoundEnds (I.eF exc) k

/-- Bound on the length of the recorded chart during the attempt. -/
noncomputable def spNmax (exc : Finset (Fin k)) : ℕ :=
  (PhysicalDivision.geo I.initChart).length +
    ((I.order exc).length + ((I.spP exc).cap + 1 -
      PhysicalDivision.numClasses I.posSet I.rep0)) *
      I.spEnds exc (Bmax exc) (I.spP exc).Rmax

/-- The fixed data of the attempt (the intended totals `O` are the only `V`-dependent field and
are used only in proofs). -/
noncomputable def spX (v : Fin k → CakeValuation) (exc : Finset (Fin k)) :
    PhysicalDivision.B1Ctx k (SColor k) :=
  ⟨DivisionToolkit.unionSegIco I.E, I.order exc,
    fun j c => ∫ x in DivisionToolkit.unionSegIco I.E, I.rate c x ∂(v j).measure,
    Bc exc, Bmax exc, I.spCost exc, I.spEnds exc, I.spNmax exc, I.rep0⟩

/-- **The bounded-population attempt** as a query tree over the `k` buyers. -/
noncomputable def spTree (exc : Finset (Fin k)) :
    RWTree k (PhysicalDivision.B1Result k (SColor k)) :=
  PhysicalDivision.b1Loop (I.spP exc)
    (DivisionToolkit.concreteGeneralRoundOracle (I.eF exc))
    (PhysicalDivision.cramerSel I.rate)
    (PhysicalDivision.pot (I.spP exc) (I.spSt0 exc) + 1) (I.spSt0 exc)

variable {I} {v : Fin k → CakeValuation}

lemma exists_pos (hF : I.PlanFacts v) : ∃ a, (I.plan.part a).isSome = true := by
  by_contra h
  push Not at h
  have hsub : Finset.univ.image I.plan.part ⊆ {none} := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    have := h a
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    simp [this]
  have := Finset.card_le_card hsub
  have := hF.proper
  simp at *
  omega

lemma mem_posSet {a : Fin k} : a ∈ I.posSet ↔ (I.plan.part a).isSome = true := by
  simp [posSet]

lemma rep0_eq (hF : I.PlanFacts v) (a : Fin k) :
    I.rep0 a = Classical.choose (exists_pos hF) := by
  unfold rep0; rw [dite_eq_left (exists_pos hF)]

lemma rep0_mem (hF : I.PlanFacts v) (a : Fin k) : I.rep0 a ∈ I.posSet := by
  rw [rep0_eq hF, mem_posSet]; exact Classical.choose_spec (exists_pos hF)

lemma numClasses_rep0 (hF : I.PlanFacts v) : PhysicalDivision.numClasses I.posSet I.rep0 = 1 := by
  unfold PhysicalDivision.numClasses
  have hne : I.posSet.Nonempty := ⟨_, rep0_mem hF ⟨0, by
    obtain ⟨a, -⟩ := exists_pos hF; exact lt_of_le_of_lt (Nat.zero_le _) a.2⟩⟩
  have : I.posSet.image I.rep0 = {Classical.choose (exists_pos hF)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨a, -, rfl⟩; exact rep0_eq hF a
    · rintro rfl
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, rep0_eq hF a⟩
  rw [this, Finset.card_singleton]

lemma beta_le_one (hF : I.PlanFacts v) : I.plan.beta ≤ 1 := by
  obtain ⟨a, ha⟩ := exists_pos hF
  have hu := (pos_iff hF a).mp ha
  have hne : I.E.segs ≠ [] := by
    intro h
    have : I.E.toSet = ∅ := by simp [Chart.toSet, h]
    rw [this, (v a).val_empty] at hu
    exact lt_irrefl _ hu
  have hlen : 0 < I.E.segs.length := List.length_pos_of_ne_nil hne
  have h1 := hF.const_spare ⟨0, hlen⟩
  have h2 : 0 ≤ ∑ l, I.plan.f l ⟨0, hlen⟩ := Finset.sum_nonneg fun l _ => hF.f_nonneg l _
  linarith [hF.beta_le]

/-- The total basis size of the bounded-population branch fits the general bound
`σ ≤ σ₀ k`. -/
lemma σ_small (hk2 : 2 ≤ k) (hk16 : k < DivisionToolkit.divCutoffK0) (exc : Finset (Fin k)) :
    1 ≤ σ I exc ∧ σ I exc ≤ DivisionToolkit.divSigma0 * k := by
  refine ⟨le_trans (by norm_num) (I.σ_ge (by omega) exc), ?_⟩
  have h1 := I.σ_le exc
  have h2 := I.nparts_le
  have h3 : exc.card ≤ k := by simpa using Finset.card_le_univ exc
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have h4 : (k + I.nparts) * Bmax exc ≤ (k + k) * (8 + k) :=
    Nat.mul_le_mul (by omega) (by unfold Bmax; omega)
  have h5 : (k + k) * (8 + k) ≤ 23 * (k + k) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  unfold DivisionToolkit.divSigma0
  omega

/-- Threshold facts for the bounded-population branch. -/
lemma eF_facts {b_0 : ℕ} (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) (exc : Finset (Fin k)) :
    0 < I.eF exc ∧ I.eF exc ≤ I.eO exc ∧ 0 < I.eO exc ∧ I.eF exc < 8 := by
  obtain ⟨hσ1, hσle⟩ := σ_small (I := I) hk2 hk16 exc
  obtain ⟨h1, h2, h3, h4, -⟩ := eF_bounds_div7 hk2 hb0 hβ (beta_le_one hF) hσ1 hσle
  exact ⟨h1, h2, h3, h4⟩

/-- **The hypotheses of Section B.1** hold for the bounded-population attempt. -/
lemma spHyp {b_0 h_max : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) {exc : Finset (Fin k)}
    (hexc : I.ExcOK h_max exc) :
    DivisionToolkit.StepB1Hyp v (I.spP exc) (I.spX v exc)
      (DivisionToolkit.concreteGeneralRoundOracle (I.eF exc))
      (PhysicalDivision.cramerSel I.rate) (fun _ => True) := by
  obtain ⟨heF, heFO, heO, heF8⟩ := eF_facts hF hk2 hk16 hb0 hβ exc
  obtain ⟨w, hw⟩ := rate_span hexc
  obtain ⟨-, -, -, -, hval, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  refine
    { nodup := I.order_nodup exc
      f_nonneg := rate_nonneg hR hF (by omega)
      tot_eq := fun j => ?_
      tot_pos := fun j hj => ?_
      des_sub := subset_refl _
      eF_nonneg := heF.le
      eF_le := heFO
      eO_pos := heO
      Bc_le := Bc_le exc
      cost_mono := DivisionToolkit.concreteGeneralRoundCost_mono heF k
      ends_mono := DivisionToolkit.concreteGeneralRoundEnds_mono heF k
      adm := fun _ _ => trivial
      oracle := DivisionToolkit.concreteGeneralRoundOracle_spec v (Bmax exc) heF heF8
      sel := DivisionToolkit.stepSelOKOn_cramerSel_of_dim (rate_nonneg hR hF (by omega))
        (excColors exc) w hw (I.excFirst exc) }
  · show I.tot j = (v j).val (DivisionToolkit.unionSegIco I.E)
    rw [tot_eq hR, hval j]
  · show 0 < I.tot j
    rw [tot_eq hR]
    exact (pos_iff hF j).mp (mem_posSet.mp hj)

/-- **The initial invariant of the attempt.** -/
lemma spInv0 (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (exc : Finset (Fin k)) :
    PhysicalDivision.B1Inv v (I.spP exc) (I.spX v exc) (I.spSt0 exc) := by
  obtain ⟨hOK, hnone, hU, -, -, hstep, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  have hcls := numClasses_rep0 hF
  refine PhysicalDivision.b1Inv_init (P := I.spP exc) (X := I.spX v exc) hOK hnone hU
    (fun c => ?_) (fun s hs => ?_) (fun _ _ => rfl) ⟨fun j _ => rep0_mem hF j, fun j _ => ?_⟩
    ?_ (show 0 + 1 ≤ PhysicalDivision.numClasses I.posSet I.rep0 by rw [hcls]) (by simp) (fun j _ j' _ h => absurd (by rw [rep0_eq hF, rep0_eq hF]) h)
    (fun _ _ _ _ h => h) le_rfl (I.order_ne_nil hk exc)
  · cases c with
    | inl l => exact hstep (I.titleRate l) 0
    | inr _ => exact hstep (fun _ => I.γ₀) 0
  · have hsv := hOK.1.1 s hs
    have hlo : s.lo ∈ PhysicalDivision.chartSet
        (PhysicalDivision.geo (DivisionToolkit.stepModeInitChart k (SColor k) I.E I.bvals)) := by
      simp only [PhysicalDivision.chartSet, Set.mem_iUnion]
      exact ⟨s, hs, PhysicalDivision.Piece.lo_mem hsv⟩
    rw [hU] at hlo
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hlo
    exact order_sum_on_seg hR hF hk exc hr
  · rw [rep0_eq hF, rep0_eq hF]
  · show PhysicalDivision.numClasses I.posSet I.rep0 ≤ k
    rw [hcls]; exact hk

/-- **The attempt completes** with all colors granted, within `b1Cost` queries. -/
lemma spTree_spec {b_0 h_max : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) {exc : Finset (Fin k)}
    (hexc : I.ExcOK h_max exc) :
    RWTree.Spec v
      (fun res => ∃ st', res = .done st' ∧ PhysicalDivision.B1Inv v (I.spP exc) (I.spX v exc) st' ∧
        st'.waiting = [])
      (PhysicalDivision.b1Cost (I.spP exc) (I.spX v exc) (I.spSt0 exc)) (I.spTree exc) :=
  DivisionToolkit.small_population_rounding_step (spHyp hR hF hk2 hk16 hb0 hβ hexc) rfl rfl rfl
    (spInv0 hR hF (by omega) exc)

/-- The query bound of the bounded-population attempt is an absolute constant. -/
lemma spCost_le {b_0 : ℕ} (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) (exc : Finset (Fin k)) :
    PhysicalDivision.b1Cost (I.spP exc) (I.spX v exc) (I.spSt0 exc) ≤
      DivisionToolkit.divSmallPopBudget := by
  obtain ⟨heF, -, -, -⟩ := eF_facts hF hk2 hk16 hb0 hβ exc
  obtain ⟨hσ1, hσle⟩ := σ_small (I := I) hk2 hk16 exc
  have h1 := PhysicalDivision.b1Cost_le_of_small (P := I.spP exc) (X := I.spX v exc) hk16 rfl rfl
    (DivisionToolkit.concreteGeneralRoundCost_mono heF k)
    (DivisionToolkit.concreteGeneralRoundEnds_mono heF k) (Bc_le exc) (I.spSt0 exc)
  have hexc : exc.card ≤ k := by simpa using Finset.card_le_univ exc
  have hord : (I.order exc).length ≤ 2 * k := by rw [length_order]; have := I.nparts_le; omega
  have h2 := DivisionToolkit.small_pop_cost_bound_16 (σ := σ I exc) (β := I.plan.beta)
    (Bmax := Bmax exc) hk2 hk16 (lam30_le_beta (by omega) hb0 hβ) hσ1 hσle
    (by unfold Bmax; unfold DivisionToolkit.divCutoffK0 at hk16; omega) hord
  exact h1.trans h2

end DivIn

end SmallAttempt

/-! ## Section 6: From rounded pieces to title grants and child banks -/

section Charts

variable {k : ℕ} {Color : Type} [DecidableEq Color]

/-- The chart segment `[lo, hi)` of a piece. -/
def pieceSeg (p : PhysicalDivision.Piece Color) : ChartSeg := ⟨p.lo, p.hi, false⟩

omit [DecidableEq Color] in
lemma pieceSeg_toSet (p : PhysicalDivision.Piece Color) : (pieceSeg p).toSet = p.set := by
  simp [pieceSeg, ChartSeg.toSet, PhysicalDivision.Piece.set]

/-- The recorded pieces of color `c`, sorted from left to right. -/
noncomputable def ownedSorted (L : List (PhysicalDivision.RPiece k Color)) (c : Color) :
    List (PhysicalDivision.RPiece k Color) :=
  (L.filter (fun s => decide (s.1.own = some c))).insertionSort (fun s t => s.1.lo ≤ t.1.lo)

/-- The chart of the pieces of color `c`. -/
noncomputable def colorChart (L : List (PhysicalDivision.RPiece k Color)) (c : Color) : Chart :=
  ⟨(ownedSorted L c).map (fun s => pieceSeg s.1)⟩

/-- The recorded values of the segments of `colorChart L c` in measure `i`, read without
queries. -/
noncomputable def colorVals (L : List (PhysicalDivision.RPiece k Color)) (c : Color) (i : Fin k) :
    List ℝ :=
  (ownedSorted L c).map (fun s => s.2 i)

lemma ownedSorted_perm (L : List (PhysicalDivision.RPiece k Color)) (c : Color) :
    (ownedSorted L c).Perm (L.filter (fun s => decide (s.1.own = some c))) :=
  List.perm_insertionSort _ _

lemma mem_ownedSorted {L : List (PhysicalDivision.RPiece k Color)} {c : Color}
    {s : PhysicalDivision.RPiece k Color} :
    s ∈ ownedSorted L c ↔ s ∈ L ∧ s.1.own = some c := by
  rw [(ownedSorted_perm L c).mem_iff]
  simp

lemma colorChart_length (L : List (PhysicalDivision.RPiece k Color)) (c : Color) :
    (colorChart L c).segs.length = (L.filter (fun s => decide (s.1.own = some c))).length := by
  simp [colorChart, ownedSorted, List.length_insertionSort]

lemma colorChart_valid {L : List (PhysicalDivision.RPiece k Color)}
    (hL : PhysicalDivision.GeoOK (PhysicalDivision.geo L)) (c : Color) :
    (colorChart L c).Valid := by
  set S := ownedSorted L c
  have hmem : ∀ s ∈ S, s ∈ L := fun s hs => (mem_ownedSorted.mp hs).1
  have hvalid : ∀ s ∈ S, s.1.Valid := fun s hs =>
    hL.1 s.1 (List.mem_map_of_mem (hmem s hs))
  have hdisjL : L.Pairwise (fun s t => Disjoint s.1.set t.1.set) := by
    have := hL.2
    unfold PhysicalDivision.geo at this
    exact List.pairwise_map.mp this |>.imp id
  have hdisjS : S.Pairwise (fun s t => Disjoint s.1.set t.1.set) :=
    (hdisjL.filter _).perm (ownedSorted_perm L c).symm (fun {_ _} h => h.symm)
  have hordS : S.Pairwise (fun s t => s.1.lo ≤ t.1.lo) :=
    List.pairwise_insertionSort (r := fun s t : PhysicalDivision.RPiece k Color => s.1.lo ≤ t.1.lo) _
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have := hvalid s hs
    exact ⟨this.1, this.2.1.le, this.2.2⟩
  · unfold colorChart
    rw [List.pairwise_map]
    have hcomb : ∀ M : List (PhysicalDivision.RPiece k Color), (∀ s ∈ M, s.1.Valid) →
        M.Pairwise (fun s t => Disjoint s.1.set t.1.set) →
        M.Pairwise (fun s t => s.1.lo ≤ t.1.lo) →
        M.Pairwise (fun s t => ChartSeg.Precedes (pieceSeg s.1) (pieceSeg t.1)) := by
      intro M
      induction M with
      | nil => intros; exact List.Pairwise.nil
      | cons s ms ih =>
          intro hv hd ho
          rcases List.pairwise_cons.mp hd with ⟨hd1, hd2⟩
          rcases List.pairwise_cons.mp ho with ⟨ho1, ho2⟩
          refine List.pairwise_cons.mpr ⟨fun t ht => ?_,
            ih (fun t ht => hv t (List.mem_cons_of_mem _ ht)) hd2 ho2⟩
          have hsv := hv s List.mem_cons_self
          have htv := hv t (List.mem_cons_of_mem _ ht)
          refine DivisionToolkit.precedes_of_le_a_disjoint
            ⟨hsv.1, hsv.2.1.le, hsv.2.2⟩ ⟨htv.1, htv.2.1.le, htv.2.2⟩ ?_ ?_ (ho1 t ht) ?_
          · simp [DivisionToolkit.segNonempty, pieceSeg, hsv.2.1]
          · simp [DivisionToolkit.segNonempty, pieceSeg, htv.2.1]
          · rw [pieceSeg_toSet, pieceSeg_toSet]; exact hd1 t ht
    exact hcomb S hvalid hdisjS hordS

lemma colorChart_toSet (L : List (PhysicalDivision.RPiece k Color)) (c : Color) :
    (colorChart L c).toSet = PhysicalDivision.ownSet (some c) (PhysicalDivision.geo L) := by
  ext x
  simp only [Chart.toSet, colorChart, List.mem_map, Set.mem_iUnion, PhysicalDivision.ownSet,
    PhysicalDivision.geo, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    obtain ⟨hsL, hsc⟩ := mem_ownedSorted.mp hs
    rw [pieceSeg_toSet] at hx
    exact ⟨s.1, ⟨s, hsL, rfl⟩, hsc, hx⟩
  · rintro ⟨_, ⟨s, hsL, rfl⟩, hsc, hx⟩
    exact ⟨pieceSeg s.1, ⟨s, mem_ownedSorted.mpr ⟨hsL, hsc⟩, rfl⟩, by rw [pieceSeg_toSet]; exact hx⟩

lemma colorVals_eq {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) (c : Color) (i : Fin k) :
    colorVals L c i = (colorChart L c).segs.map (fun s => (V i).val (Set.Icc s.a s.b)) := by
  unfold colorVals colorChart
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have hsL := (mem_ownedSorted.mp hs).1
  have hsv := hOK.1.1 s.1 (List.mem_map_of_mem hsL)
  simp only [Function.comp_apply]
  rw [hOK.2 s hsL i, ← pieceSeg_toSet]
  exact ChartSeg.val_toSet (V i) (s := pieceSeg s.1) hsv.2.1.le

end Charts

section Children

variable {k : ℕ}

namespace DivIn

variable (I : DivIn k)

/-- The title grant chart: the pieces granted to title `b`, plus, for title `0`, the right-closed
endpoints of `E` (a null set in every measure). -/
noncomputable def grantChart (L : List (PhysicalDivision.RPiece k (SColor k))) (b : Fin k) :
    Chart :=
  DivisionToolkit.canonicalizeChart
    ((colorChart L (Sum.inl b)).segs ++
      (if b.1 = 0 then DivisionToolkit.remPtsList I.E else []))

/-- The buyers of the part led by `a₀`. -/
noncomputable def members (a₀ : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun a => I.plan.part a = I.plan.part a₀

/-- The buyers of a child, in increasing order. -/
noncomputable def childBuyers (a₀ : Fin k) : Fin (I.members a₀).card ↪ Fin k :=
  ((I.members a₀).orderEmbOfFin rfl).toEmbedding

/-- The titles of a child: the rematched titles of its buyers. -/
noncomputable def childTitles (a₀ : Fin k) : Fin (I.members a₀).card ↪ Fin k :=
  (I.childBuyers a₀).trans I.M'.toEmbedding

/-- The open graph of a child: every open comparison of `G` inside the part. -/
noncomputable def childGraph (a₀ : Fin k) :
    BipOpenGraph (Fin (I.members a₀).card) (Fin (I.members a₀).card) :=
  ⟨Finset.univ.filter fun e => (I.childBuyers a₀ e.1, I.childTitles a₀ e.2) ∈ I.G.edges⟩

/-- The scores of a child, `A_{a l} + v_a(grant l)`, read from the records. -/
noncomputable def childScores (L : List (PhysicalDivision.RPiece k (SColor k))) (a₀ : Fin k)
    (a' b' : Fin (I.members a₀).card) : ℝ :=
  I.preScores (I.childBuyers a₀ a') (I.childTitles a₀ b') +
    DivisionToolkit.recGrantVal L (Sum.inl (I.childTitles a₀ b')) (I.childBuyers a₀ a')

/-- The child of the part led by `a₀`: its buyers and rematched titles, the within-part open
comparisons, its bank (the pieces of color `inr a₀`) with recorded values, and its scores
`A_{a l} + v_a(grant l)` read from the records. -/
noncomputable def mkChild (L : List (PhysicalDivision.RPiece k (SColor k))) (a₀ : Fin k) :
    DivisionChild k where
  k_sub := (I.members a₀).card
  buyers := I.childBuyers a₀
  titles := I.childTitles a₀
  G := I.childGraph a₀
  bank := colorChart L (Sum.inr a₀)
  bankVals := fun a' => colorVals L (Sum.inr a₀) (I.childBuyers a₀ a')
  scores := I.childScores L a₀
  M₀ := Equiv.refl _

/-- **The bounded-population division** read off a final recorded chart: title grants, one child
per positive part, and the rematched matching. -/
noncomputable def resultOf (L : List (PhysicalDivision.RPiece k (SColor k))) :
    PhysicalDivisionResult k where
  divGrants := I.grantChart L
  numChildren := I.leaders.length
  child := fun c => I.mkChild L (I.leaders.get c)
  M_div := I.M'

end DivIn

/-- The final recorded chart of a completed attempt. -/
def finalChart {Color : Type} : PhysicalDivision.B1Result k Color →
    List (PhysicalDivision.RPiece k Color)
  | .done st => st.chart
  | _ => []

end Children

/-! ## Section 7: The bounded-population division is valid -/

section SmallValid

variable {k : ℕ}

namespace DivIn

variable (I : DivIn k) (v : Fin k → CakeValuation)

/-- The designated accuracy `δ = Λ^5 η` of Section B.4. -/
noncomputable def δ : ℝ :=
  PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta

/-- What the rest of the construction uses about the final recorded chart `L` of a completed
attempt. -/
structure Final (exc : Finset (Fin k)) (L : List (PhysicalDivision.RPiece k (SColor k))) :
    Prop where
  ok : PhysicalDivision.ChartOK v L
  cover : PhysicalDivision.chartSet (PhysicalDivision.geo L) = DivisionToolkit.unionSegIco I.E
  owned : ∀ s ∈ PhysicalDivision.geo L, ∃ c ∈ I.order exc, s.own = some c
  acc : ∀ j ∈ I.posSet, ∀ c ∈ I.order exc,
    |(v j).val (PhysicalDivision.ownSet (some c) (PhysicalDivision.geo L)) -
        ∫ x in DivisionToolkit.unionSegIco I.E, I.rate c x ∂(v j).measure| ≤
      I.δ * (v j).val (DivisionToolkit.unionSegIco I.E)
  len : L.length ≤ I.spNmax exc

variable {I v}

/-- A completed attempt yields the final-chart facts, with accuracy `δ` for every positive buyer
(all of them are designated). -/
lemma final_of_inv {b_0 h_max : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) {exc : Finset (Fin k)}
    (hexc : I.ExcOK h_max exc) {st : PhysicalDivision.B1State k (SColor k)}
    (hI : PhysicalDivision.B1Inv v (I.spP exc) (I.spX v exc) st) (hw : st.waiting = []) :
    I.Final v exc st.chart := by
  have H := spHyp hR hF hk2 hk16 hb0 hβ hexc
  have hσpos : (0 : ℝ) < (σ I exc : ℝ) := by
    have := (σ_small (I := I) hk2 hk16 exc).1; exact_mod_cast this
  have hacc := (DivisionToolkit.b1_done_accuracy_step H hI hw
    (η := PhysicalDivision.etaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta)
    (δ := I.δ) (by
      show ((((I.order exc).map (Bc exc)).sum : ℕ) : ℝ) * I.eO exc ≤ _
      unfold eO; rw [← σ, mul_div_cancel₀ _ hσpos.ne'])
    (by
      show ((((I.order exc).map (Bc exc)).sum : ℕ) : ℝ) * I.eF exc ≤ _
      unfold eF δ; rw [← σ, mul_div_cancel₀ _ hσpos.ne'])).2
  have hlen := hI.len
  refine ⟨hI.chartOK, hI.cover, fun s hs => ?_, hacc, ?_⟩
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hI.doneOwned hw s hs)
    exact ⟨c, (hI.own s hs c hc).1, hc⟩
  · have : (PhysicalDivision.geo st.chart).length = st.chart.length := List.length_map _
    show st.chart.length ≤ (I.spX v exc).Nmax
    omega

/-! ### Values of grants and banks -/

lemma stepIntegral_add_const {E : Chart} (hE : E.Valid) (g : StepFn E) (c : ℝ)
    (w : CakeValuation) :
    stepIntegral E (fun r => g r + c) w = stepIntegral E g w + c * w.val E.toSet := by
  rw [← stepIntegral_const hE c w]
  unfold stepIntegral
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma val_union_eq (hR : I.Recorded v) (j : Fin k) :
    (v j).val (DivisionToolkit.unionSegIco I.E) = (v j).val I.E.toSet := by
  obtain ⟨-, -, -, -, hval, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  exact hval j

lemma O_inl (hR : I.Recorded v) (j l : Fin k) :
    ∫ x in DivisionToolkit.unionSegIco I.E, I.rate (Sum.inl l) x ∂(v j).measure =
      stepIntegral I.E (I.plan.f l) (v j) + I.titleConst l * (v j).val I.E.toSet := by
  obtain ⟨-, -, -, -, -, -, hint, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  rw [show I.rate (Sum.inl l) = DivisionToolkit.liftStepFn I.E (I.titleRate l) 0 from rfl, hint]
  exact stepIntegral_add_const hR.E_valid (I.plan.f l) (I.titleConst l) (v j)

lemma O_inr (hR : I.Recorded v) (j a : Fin k) :
    ∫ x in DivisionToolkit.unionSegIco I.E, I.rate (Sum.inr a) x ∂(v j).measure =
      I.γ₀ * (v j).val I.E.toSet := by
  obtain ⟨-, -, -, -, -, -, hint, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  rw [show I.rate (Sum.inr a) = DivisionToolkit.liftStepFn I.E (fun _ => I.γ₀) 0 from rfl, hint,
    stepIntegral_const hR.E_valid]

/-- In bank units the supported table plus the balancing share is the intended value of a title. -/
lemma supported_mul (hR : I.Recorded v) (hF : I.PlanFacts v) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) (l : Fin k) :
    (v a).val I.E.toSet * (I.frac.supportedTable a l + I.eqShare) =
      I.preScores a l + ∫ x in DivisionToolkit.unionSegIco I.E, I.rate (Sum.inl l) x ∂(v a).measure := by
  have hu : 0 < (v a).val I.E.toSet := (pos_iff hF a).mp ha
  rw [O_inl hR]
  have hpos : I.frac.pos a = true := ha
  simp only [PhysicalDivision.FracDivPlan.supportedTable, hpos, ↓reduceIte]
  show (v a).val I.E.toSet * (I.table a l + (I.subsidy l + I.bonus l) + I.eqShare) = _
  rw [table_eq hR]
  unfold titleConst
  field_simp
  ring

lemma delta_nonneg (hF : I.PlanFacts v) : 0 ≤ I.δ := by
  unfold δ PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
  have := hF.beta_pos; have := lam_pos k; have := P0_pos k
  positivity

/-- `δ = Λ^{15} γ₀ ≤ τ_k γ₀ / 4`. -/
lemma delta_le (hF : I.PlanFacts v) (hk : 1 ≤ k) : I.δ ≤ tauParam k * I.γ₀ / 4 := by
  have hΛ0 := lam_pos k
  have hΛ1 := lam_le_one k
  have hγ := γ₀_pos hF
  have hsh := DivisionToolkit.shortfall_le_tauK_div hk
  rw [tauK_eq_tauParam] at hsh
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Λ := PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 k
  have hΛ5 : Λ ^ 5 ≤ 1 := pow_le_one₀ hΛ0.le hΛ1
  have hΛ10 : 0 ≤ Λ ^ 10 := pow_nonneg hΛ0.le 10
  have h4 : 4 * Λ ^ 10 ≤ tauParam k := by nlinarith
  have heq : I.δ = Λ ^ 5 * Λ ^ 10 * I.γ₀ := by
    unfold δ PhysicalDivision.deltaTol PhysicalDivision.etaTol γ₀; ring
  rw [heq]
  have : Λ ^ 5 * Λ ^ 10 ≤ Λ ^ 10 := by nlinarith
  have h5 : Λ ^ 5 * Λ ^ 10 * I.γ₀ ≤ Λ ^ 10 * I.γ₀ := mul_le_mul_of_nonneg_right this hγ.le
  nlinarith

end DivIn

end SmallValid

/-! ### Grant charts, approximate scores, the rematched matching and the children -/

section SmallValidAux

variable {k : ℕ}

namespace DivIn

variable {I : DivIn k} {v : Fin k → CakeValuation}

lemma remPts_facts (hR : I.Recorded v) :
    (∀ s ∈ DivisionToolkit.remPtsList I.E, s.Valid) ∧
    (DivisionToolkit.remPtsList I.E).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) ∧
    Disjoint (DivisionToolkit.unionSegIco I.E)
      (DivisionToolkit.segListSet (DivisionToolkit.remPtsList I.E)) ∧
    DivisionToolkit.unionSegIco I.E ∪
      DivisionToolkit.segListSet (DivisionToolkit.remPtsList I.E) = I.E.toSet ∧
    (∀ j, (v j).val (DivisionToolkit.segListSet (DivisionToolkit.remPtsList I.E)) = 0) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, h11, h12⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  exact ⟨h8, h9, h10, h11, h12⟩

/-- The extra endpoints of title `0`. -/
noncomputable def extraSet (I : DivIn k) (b : Fin k) : Set ℝ :=
  if b.1 = 0 then DivisionToolkit.segListSet (DivisionToolkit.remPtsList I.E) else ∅

lemma ownSet_sub_U {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : I.Final v exc L) (o : Option (SColor k)) :
    PhysicalDivision.ownSet o (PhysicalDivision.geo L) ⊆ DivisionToolkit.unionSegIco I.E := by
  rw [← hL.cover]; exact PhysicalDivision.ownSet_subset_chartSet o _

lemma extra_disj (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L)
    (o : Option (SColor k)) (b : Fin k) :
    Disjoint (PhysicalDivision.ownSet o (PhysicalDivision.geo L)) (I.extraSet b) := by
  unfold extraSet
  split_ifs
  · exact (remPts_facts hR).2.2.1.mono_left (ownSet_sub_U hL o)
  · exact disjoint_empty _

lemma grantList_valid (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) (b : Fin k) :
    ∀ s ∈ (colorChart L (Sum.inl b)).segs ++
      (if b.1 = 0 then DivisionToolkit.remPtsList I.E else []), s.Valid := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact (colorChart_valid hL.ok.1 _).1 s hs
  · split_ifs at hs
    · exact (remPts_facts hR).1 s hs
    · simp at hs

lemma grantChart_valid (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) (b : Fin k) :
    (I.grantChart L b).Valid := by
  refine DivisionToolkit.canonicalizeChart_valid (grantList_valid hR hL b) ?_
  rw [List.pairwise_append]
  refine ⟨(colorChart_valid hL.ok.1 _).2.imp fun h => h.disjoint, ?_, fun s hs t ht => ?_⟩
  · split_ifs
    · exact (remPts_facts hR).2.1
    · exact List.Pairwise.nil
  · split_ifs at ht with h0
    · have hs' : s.toSet ⊆ PhysicalDivision.ownSet (some (Sum.inl b)) (PhysicalDivision.geo L) := by
        rw [← colorChart_toSet]
        exact fun x hx => Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩
      have ht' : t.toSet ⊆ I.extraSet b := by
        unfold extraSet; rw [ite_eq_left h0]
        exact fun x hx => Set.mem_iUnion₂.mpr ⟨t, ht, hx⟩
      exact (extra_disj hR hL _ b).mono hs' ht'
    · simp at ht

lemma grantChart_toSet (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) (b : Fin k) :
    (I.grantChart L b).toSet =
      PhysicalDivision.ownSet (some (Sum.inl b)) (PhysicalDivision.geo L) ∪ I.extraSet b := by
  unfold grantChart
  rw [DivisionToolkit.canonicalizeChart_toSet (grantList_valid hR hL b),
    DivisionToolkit.segListSet_append, ← DivisionToolkit.chart_toSet_eq_segListSet,
    colorChart_toSet]
  unfold extraSet
  split_ifs <;> simp

lemma extra_sub (hR : I.Recorded v) (b : Fin k) : I.extraSet b ⊆ I.E.toSet := by
  unfold extraSet
  split_ifs
  · rw [← (remPts_facts hR).2.2.2.1]; exact Set.subset_union_right
  · exact Set.empty_subset _

lemma ownSet_sub_E (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L)
    (o : Option (SColor k)) :
    PhysicalDivision.ownSet o (PhysicalDivision.geo L) ⊆ I.E.toSet := by
  rw [← (remPts_facts hR).2.2.2.1]
  exact (ownSet_sub_U hL o).trans Set.subset_union_left

lemma grant_sub (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) (b : Fin k) :
    (I.grantChart L b).toSet ⊆ I.E.toSet := by
  rw [grantChart_toSet hR hL]
  exact Set.union_subset (ownSet_sub_E hR hL _) (extra_sub hR b)

/-- The extra endpoints are a null set: a grant is worth what its pieces are worth. -/
lemma grant_val (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) (j b : Fin k) :
    (v j).val (I.grantChart L b).toSet =
      (v j).val (PhysicalDivision.ownSet (some (Sum.inl b)) (PhysicalDivision.geo L)) := by
  rw [grantChart_toSet hR hL, (v j).val_union_disjoint (extra_disj hR hL _ b)
    (by unfold extraSet; split_ifs
        · exact Chart.measurableSet_toSet ⟨DivisionToolkit.remPtsList I.E⟩
        · exact MeasurableSet.empty)]
  unfold extraSet
  split_ifs
  · rw [(remPts_facts hR).2.2.2.2 j, add_zero]
  · rw [(v j).val_empty, add_zero]

/-- **Scores after rounding** (Section B.4): a positive buyer values title `l`, together with its
fixed score, within `δ v_a(E)` of `v_a(E) (supported table + balancing share)`. -/
lemma score_approx (hR : I.Recorded v) (hF : I.PlanFacts v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) (l : Fin k) :
    |(I.preScores a l + (v a).val (I.grantChart L l).toSet) -
        (v a).val I.E.toSet * (I.frac.supportedTable a l + I.eqShare)| ≤
      I.δ * (v a).val I.E.toSet := by
  have h := hL.acc a (mem_posSet.mpr ha) (Sum.inl l) (I.mem_order_inl exc l)
  rw [val_union_eq hR] at h
  rw [supported_mul hR hF ha, grant_val hR hL]
  rw [show I.preScores a l + (v a).val (PhysicalDivision.ownSet (some (Sum.inl l))
      (PhysicalDivision.geo L)) - (I.preScores a l + ∫ x in DivisionToolkit.unionSegIco I.E,
        I.rate (Sum.inl l) x ∂(v a).measure) =
      (v a).val (PhysicalDivision.ownSet (some (Sum.inl l)) (PhysicalDivision.geo L)) -
        ∫ x in DivisionToolkit.unionSegIco I.E, I.rate (Sum.inl l) x ∂(v a).measure by ring]
  exact h

/-- **Banks after rounding**: a positive buyer values the bank of every positive part within
`δ v_a(E)` of `γ₀ v_a(E)`. -/
lemma bank_approx (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) {a₀ : Fin k} (ha₀ : a₀ ∈ I.leaders) :
    |(v a).val (colorChart L (Sum.inr a₀)).toSet - I.γ₀ * (v a).val I.E.toSet| ≤
      I.δ * (v a).val I.E.toSet := by
  have h := hL.acc a (mem_posSet.mpr ha) (Sum.inr a₀) ((I.mem_order_inr exc).mpr ha₀)
  rw [val_union_eq hR, O_inr hR] at h
  rw [colorChart_toSet]
  exact h

/-! ### The rematched matching -/

lemma M'_facts (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) :
    I.G.IsPerfectMatching I.M' ∧
    (∀ i, I.plan.part (I.plan.M.symm (I.M' i)) = I.plan.part i) ∧
    (∀ i, (I.plan.part i).isSome = false → I.M' i = I.plan.M i) := by
  have hV := frac_valid hR hF
  obtain ⟨⟨hmem, hpart, -, hnull⟩, -⟩ :=
    I.frac.rematch_spec hV (by rw [Fintype.card_fin]; exact hk)
  refine ⟨fun i => ?_, hpart, hnull⟩
  have h := (BipOpenGraph.mem_perfectMatchings.mp hmem) i
  rcases PhysicalDivision.FracDivPlan.mem_frozenPartGraph_edges.mp h with h | ⟨_, h⟩
  · exact h.1
  · show (i, I.M' i) ∈ I.G.edges
    rw [show I.M' i = I.plan.M i from h]
    exact hF.matching i

lemma part_M'_symm (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (l : Fin k) :
    I.plan.part (I.M'.symm l) = I.plan.part (I.plan.M.symm l) := by
  have := (M'_facts hR hF hk).2.1 (I.M'.symm l)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-! ### The children -/

lemma mem_range_childBuyers {a₀ a : Fin k} :
    a ∈ Set.range (I.childBuyers a₀) ↔ I.plan.part a = I.plan.part a₀ := by
  show a ∈ Set.range ((I.members a₀).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  simp [members]

lemma childTitles_apply (a₀ : Fin k) (x : Fin (I.members a₀).card) :
    I.childTitles a₀ x = I.M' (I.childBuyers a₀ x) := rfl

lemma mem_range_childTitles {a₀ b : Fin k} :
    b ∈ Set.range (I.childTitles a₀) ↔ I.plan.part (I.M'.symm b) = I.plan.part a₀ := by
  rw [← mem_range_childBuyers]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [childTitles_apply, Equiv.symm_apply_apply]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [childTitles_apply, hx, Equiv.apply_symm_apply]⟩

lemma one_le_members (a₀ : Fin k) : 1 ≤ (I.members a₀).card :=
  Finset.card_pos.mpr ⟨a₀, by simp [members]⟩

lemma members_lt (hF : I.PlanFacts v) (a₀ : Fin k) : (I.members a₀).card < k := by
  by_contra h
  push Not at h
  have hall : I.members a₀ = Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ (I.members a₀)
    simp only [Fintype.card_fin] at this ⊢
    omega
  have hsub : Finset.univ.image I.plan.part ⊆ {I.plan.part a₀} := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    have : a ∈ I.members a₀ := by rw [hall]; exact Finset.mem_univ a
    simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp [this]
  have := Finset.card_le_card hsub
  have := hF.proper
  simp at *
  omega

lemma rowShortfall_le_of {m : ℕ} {G : BipOpenGraph (Fin m) (Fin m)} (A : Fin m → Fin m → ℝ)
    (M : Fin m ≃ Fin m) (i : Fin m) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l, (i, l) ∈ G.edges → A i l - A i (M i) ≤ t) :
    G.rowShortfall A M i ≤ t := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun l hl => h l (BipOpenGraph.mem_neighbors.mp hl)
  · exact ht

end DivIn

end SmallValidAux

/-! ### The main validity theorem -/

section SmallValidMain

variable {k : ℕ}

namespace DivIn

variable {I : DivIn k} {v : Fin k → CakeValuation}

/-- **Within-part comparisons after rounding**: a positive buyer loses at most `2δ v_a(E)` against
any open title of her own part. -/
lemma within_le (hR : I.Recorded v) (hF : I.PlanFacts v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) {l : Fin k} (hl : (a, l) ∈ I.G.edges)
    (hlpos : (I.plan.part (I.plan.M.symm l)).isSome = true)
    (hpart : I.plan.part (I.plan.M.symm l) = I.plan.part a) :
    (I.preScores a l + (v a).val (I.grantChart L l).toSet) -
      (I.preScores a (I.M' a) + (v a).val (I.grantChart L (I.M' a)).toSet) ≤
      2 * I.δ * (v a).val I.E.toSet := by
  have h1 := score_approx hR hF hL ha l
  have h2 := score_approx hR hF hL ha (I.M' a)
  have hst : I.frac.supportedTable a l ≤ I.frac.supportedTable a (I.frac.rematch a) :=
    I.frac.supportedTable_within_le (frac_valid hR hF) ha hl hlpos hpart
  have hu := (v a).val_nonneg I.E.toSet
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right hst I.eqShare) hu
  rw [abs_le] at h1 h2
  have : I.M' a = I.frac.rematch a := rfl
  rw [this] at h2 ⊢
  linarith [h1.2, h2.1]

/-- **Outside comparisons after rounding**: every open title outside her own part trails a
positive buyer's title by more than `20 γ₀ v_a(E) - 2 δ v_a(E)`. -/
lemma outside_le (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) {l : Fin k} (hl : (a, l) ∈ I.G.edges)
    (hout : I.plan.part (I.plan.M.symm l) ≠ I.plan.part a) :
    (I.preScores a l + (v a).val (I.grantChart L l).toSet) +
        20 * I.γ₀ * (v a).val I.E.toSet - 2 * I.δ * (v a).val I.E.toSet ≤
      I.preScores a (I.M' a) + (v a).val (I.grantChart L (I.M' a)).toSet := by
  have h1 := score_approx hR hF hL ha l
  have h2 := score_approx hR hF hL ha (I.M' a)
  have hst := I.frac.outside_margin_gt_twenty_gamma0 (frac_valid hR hF)
    (by rw [Fintype.card_fin]; exact hk) (L₀ := DivisionToolkit.divL0)
    (by unfold DivisionToolkit.divL0; norm_num) ha hl (fun h => hout h.2)
  rw [Fintype.card_fin] at hst
  have hst' : I.frac.supportedTable a l + 20 * I.γ₀ ≤ I.frac.supportedTable a (I.frac.rematch a) :=
    hst.le
  have hu := (v a).val_nonneg I.E.toSet
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right hst' I.eqShare) hu
  rw [abs_le] at h1 h2
  have : I.M' a = I.frac.rematch a := rfl
  rw [this] at h2 ⊢
  nlinarith [h1.2, h2.1]

lemma mem_childGraph {a₀ : Fin k} {e : Fin (I.members a₀).card × Fin (I.members a₀).card} :
    e ∈ (I.childGraph a₀).edges ↔ (I.childBuyers a₀ e.1, I.childTitles a₀ e.2) ∈ I.G.edges := by
  simp [childGraph]

/-- The children's open graphs are disjoint parts of `G`. -/
lemma sum_child_edges_le :
    ∑ c : Fin I.leaders.length, (I.childGraph (I.leaders.get c)).edges.card ≤
      I.G.edges.card := by
  let T : Fin I.leaders.length → Finset (Fin k × Fin k) := fun c =>
    (I.childGraph (I.leaders.get c)).edges.image
      (fun e => (I.childBuyers (I.leaders.get c) e.1, I.childTitles (I.leaders.get c) e.2))
  have hcard : ∀ c, (I.childGraph (I.leaders.get c)).edges.card = (T c).card := fun c =>
    (Finset.card_image_of_injective _ (fun e₁ e₂ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((I.childBuyers _).injective h.1) ((I.childTitles _).injective h.2))).symm
  have hdisj : (↑(Finset.univ : Finset (Fin I.leaders.length)) :
      Set (Fin I.leaders.length)).PairwiseDisjoint T := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp he₂
    have h1 : I.childBuyers (I.leaders.get c₂) y.1 = I.childBuyers (I.leaders.get c₁) x.1 :=
      congrArg Prod.fst hy
    have p1 : I.plan.part (I.childBuyers (I.leaders.get c₁) x.1) =
        I.plan.part (I.leaders.get c₁) := mem_range_childBuyers.mp ⟨x.1, rfl⟩
    have p2 : I.plan.part (I.childBuyers (I.leaders.get c₂) y.1) =
        I.plan.part (I.leaders.get c₂) := mem_range_childBuyers.mp ⟨y.1, rfl⟩
    rw [h1] at p2
    exact hne ((I.leaders_nodup.get_inj_iff).mp
      (I.leader_unique (List.get_mem _ _) (List.get_mem _ _) (p1.symm.trans p2)))
  have hsub : Finset.univ.biUnion T ⊆ I.G.edges := by
    intro e he
    obtain ⟨c, -, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact mem_childGraph.mp hx
  calc ∑ c, (I.childGraph (I.leaders.get c)).edges.card = ∑ c, (T c).card :=
        Finset.sum_congr rfl fun c _ => hcard c
    _ = (Finset.univ.biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ I.G.edges.card := Finset.card_le_card hsub

/-- The clauses of one child of the bounded-population division. -/
lemma child_ok {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk2 : 2 ≤ k) {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : I.Final (fun a => V (buyers a)) exc L) {a₀ : Fin k} (ha₀ : a₀ ∈ I.leaders) :
    (∀ e ∈ (I.childGraph a₀).edges, (I.childBuyers a₀ e.1, I.childTitles a₀ e.2) ∈ I.G.edges) ∧
    (I.childGraph a₀).IsPerfectMatching (Equiv.refl _) ∧
    (∀ a', colorVals L (Sum.inr a₀) (I.childBuyers a₀ a') =
      (colorChart L (Sum.inr a₀)).segs.map
        (fun s => (V (buyers (I.childBuyers a₀ a'))).val (Set.Icc s.a s.b))) ∧
    (∀ a' b', I.childScores L a₀ a' b' =
      I.preScores (I.childBuyers a₀ a') (I.childTitles a₀ b') +
        (V (buyers (I.childBuyers a₀ a'))).val (I.grantChart L (I.childTitles a₀ b')).toSet) ∧
    (∀ a', (I.childGraph a₀).rowShortfall (I.childScores L a₀) (Equiv.refl _) a' ≤
      tauParam (I.members a₀).card *
        (V (buyers (I.childBuyers a₀ a'))).val (colorChart L (Sum.inr a₀)).toSet) ∧
    (∀ a' b', (I.childBuyers a₀ a', I.childTitles a₀ b') ∈ I.G.edges →
      (a', b') ∈ (I.childGraph a₀).edges) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hMpm, -, -⟩ := M'_facts hR hF hk1
  have hδ0 := delta_nonneg hF
  have hδle := delta_le hF hk1
  have hγ := γ₀_pos hF
  have hτ0 := tauParam_nonneg k
  have ha₀pos : (I.plan.part a₀).isSome = true := ((I.mem_leaders).mp ha₀).1
  have hscore : ∀ a' b', I.childScores L a₀ a' b' =
      I.preScores (I.childBuyers a₀ a') (I.childTitles a₀ b') +
        (V (buyers (I.childBuyers a₀ a'))).val (I.grantChart L (I.childTitles a₀ b')).toSet := by
    intro a' b'
    unfold childScores
    rw [DivisionToolkit.recGrantVal_eq hL.ok, grant_val hR hL]
  refine ⟨fun e he => mem_childGraph.mp he, fun a' => mem_childGraph.mpr (hMpm _),
    fun a' => colorVals_eq hL.ok _ _, hscore, fun a' => ?_, fun a' b' h => mem_childGraph.mpr h⟩
  set a := I.childBuyers a₀ a'
  have hpa : I.plan.part a = I.plan.part a₀ := mem_range_childBuyers.mp ⟨a', rfl⟩
  have ha : (I.plan.part a).isSome = true := by rw [hpa]; exact ha₀pos
  have hu0 : 0 ≤ (V (buyers a)).val I.E.toSet := (V (buyers a)).val_nonneg _
  have hB := abs_le.mp (bank_approx hR hL ha ha₀)
  have hB0 := (V (buyers a)).val_nonneg (colorChart L (Sum.inr a₀)).toSet
  have hτm : tauParam k ≤ tauParam (I.members a₀).card :=
    tauParam_anti (one_le_members a₀) (members_lt hF a₀).le
  refine rowShortfall_le_of _ _ a' (mul_nonneg (tauParam_nonneg _) hB0) fun b' hb' => ?_
  have hedge : (a, I.childTitles a₀ b') ∈ I.G.edges := mem_childGraph.mp hb'
  have hpb : I.plan.part (I.childBuyers a₀ b') = I.plan.part a₀ :=
    mem_range_childBuyers.mp ⟨b', rfl⟩
  have hl_part : I.plan.part (I.plan.M.symm (I.childTitles a₀ b')) = I.plan.part a := by
    rw [← part_M'_symm hR hF hk1, childTitles_apply, Equiv.symm_apply_apply, hpb, hpa]
  have hl_pos : (I.plan.part (I.plan.M.symm (I.childTitles a₀ b'))).isSome = true := by
    rw [hl_part]; exact ha
  have hw := within_le hR hF hL ha hedge hl_pos hl_part
  rw [hscore, hscore, Equiv.refl_apply, childTitles_apply a₀ a']
  have h1 : 2 * I.δ * (V (buyers a)).val I.E.toSet ≤
      tauParam k * I.γ₀ / 2 * (V (buyers a)).val I.E.toSet := by nlinarith
  have h2 : tauParam k * (V (buyers a)).val (colorChart L (Sum.inr a₀)).toSet ≤
      tauParam (I.members a₀).card * (V (buyers a)).val (colorChart L (Sum.inr a₀)).toSet :=
    mul_le_mul_of_nonneg_right hτm hB0
  have h3 : tauParam k * ((I.γ₀ - I.δ) * (V (buyers a)).val I.E.toSet) ≤
      tauParam k * (V (buyers a)).val (colorChart L (Sum.inr a₀)).toSet :=
    mul_le_mul_of_nonneg_left (by linarith [hB.1]) hτ0
  have h4 : tauParam k * I.γ₀ / 2 * (V (buyers a)).val I.E.toSet ≤
      tauParam k * ((I.γ₀ - I.δ) * (V (buyers a)).val I.E.toSet) := by
    have hτ1 := tauParam_le_one k hk1
    have hδγ : I.δ ≤ I.γ₀ / 4 := by nlinarith
    have : 0 ≤ tauParam k * (I.γ₀ / 2 - I.δ) * (V (buyers a)).val I.E.toSet :=
      mul_nonneg (mul_nonneg hτ0 (by linarith)) hu0
    nlinarith
  have hM : I.M' (I.childBuyers a₀ a') = I.M' a := rfl
  rw [hM]
  linarith

/-- The cross-part guards of the bounded-population division: an open title outside a child's
part trails the child buyer's title by more than any one bank. -/
lemma cross_ok {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk2 : 2 ≤ k) {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : I.Final (fun a => V (buyers a)) exc L) {a₀ : Fin k} (ha₀ : a₀ ∈ I.leaders)
    (x : Fin (I.members a₀).card) {b : Fin k} (hb : b ∉ Set.range (I.childTitles a₀))
    (hedge : (I.childBuyers a₀ x, b) ∈ I.G.edges) :
    (∀ a₁ ∈ I.leaders,
      I.preScores (I.childBuyers a₀ x) b +
          (V (buyers (I.childBuyers a₀ x))).val (I.grantChart L b).toSet +
        (V (buyers (I.childBuyers a₀ x))).val (colorChart L (Sum.inr a₁)).toSet ≤
      I.preScores (I.childBuyers a₀ x) (I.M' (I.childBuyers a₀ x)) +
        (V (buyers (I.childBuyers a₀ x))).val
          (I.grantChart L (I.M' (I.childBuyers a₀ x))).toSet) ∧
    I.preScores (I.childBuyers a₀ x) b +
        (V (buyers (I.childBuyers a₀ x))).val (I.grantChart L b).toSet ≤
      I.preScores (I.childBuyers a₀ x) (I.M' (I.childBuyers a₀ x)) +
        (V (buyers (I.childBuyers a₀ x))).val
          (I.grantChart L (I.M' (I.childBuyers a₀ x))).toSet := by
  have hk1 : 1 ≤ k := by omega
  have hδ0 := delta_nonneg hF
  have hδle := delta_le hF hk1
  have hγ := γ₀_pos hF
  have hτ1 := tauParam_le_one k hk1
  have hτ0 := tauParam_nonneg k
  have hδγ : I.δ ≤ I.γ₀ / 4 := by nlinarith
  set a := I.childBuyers a₀ x
  have ha₀pos : (I.plan.part a₀).isSome = true := ((I.mem_leaders).mp ha₀).1
  have hpa : I.plan.part a = I.plan.part a₀ := mem_range_childBuyers.mp ⟨x, rfl⟩
  have ha : (I.plan.part a).isSome = true := by rw [hpa]; exact ha₀pos
  have hout : I.plan.part (I.plan.M.symm b) ≠ I.plan.part a := by
    intro h
    apply hb
    rw [mem_range_childTitles, part_M'_symm hR hF hk1, h, hpa]
  have hO := outside_le hR hF hk1 hL ha hedge hout
  have hu0 : 0 ≤ (V (buyers a)).val I.E.toSet := (V (buyers a)).val_nonneg _
  have hmarg : 0 ≤ (19 * I.γ₀ - 3 * I.δ) * (V (buyers a)).val I.E.toSet :=
    mul_nonneg (by linarith) hu0
  have hmarg' : 0 ≤ (20 * I.γ₀ - 2 * I.δ) * (V (buyers a)).val I.E.toSet :=
    mul_nonneg (by linarith) hu0
  refine ⟨fun a₁ ha₁ => ?_, by nlinarith⟩
  have hB := abs_le.mp (bank_approx hR hL ha ha₁)
  nlinarith [hB.2]

/-- **The bounded-population division is a valid physical division** (all clauses of
`PhysicalDivisionResult.Valid`), for any query count `m ≤ C`. -/
theorem resultOf_valid {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk2 : 2 ≤ k) {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : I.Final (fun a => V (buyers a)) exc L) {C m : ℕ} (hm : m ≤ C) :
    PhysicalDivisionResult.Valid C V buyers I.E I.G I.preScores (I.resultOf L) m := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hMpm, -, hMnull⟩ := M'_facts hR hF hk1
  have hlead : ∀ c : Fin I.leaders.length, I.leaders.get c ∈ I.leaders := fun c => List.get_mem _ _
  unfold PhysicalDivisionResult.Valid
  intro divScores
  have hD : ∀ a b, divScores a b = I.preScores a b +
      (V (buyers a)).val (I.grantChart L b).toSet := fun _ _ => rfl
  refine ⟨?_, fun b => grantChart_valid hR hL b, fun c => colorChart_valid hL.ok.1 _, ?_, ?_, ?_,
    ?_, fun c => ⟨one_le_members _, members_lt hF _⟩, ?_, ?_, hMpm, ?_, fun _ _ => rfl, ?_, ?_,
    ?_, ?_⟩
  -- at least one child
  · show 1 ≤ I.leaders.length
    obtain ⟨a, ha⟩ := exists_pos hF
    obtain ⟨a₀, h₀, -⟩ := I.exists_leader ha
    exact List.length_pos_of_mem h₀
  -- disjoint grants
  · intro b₁ b₂ hne
    show Disjoint (I.grantChart L b₁).toSet (I.grantChart L b₂).toSet
    rw [grantChart_toSet hR hL, grantChart_toSet hR hL]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact PhysicalDivision.disjoint_ownSet hL.ok.1 (fun h => hne (Sum.inl_injective h))
    · exact extra_disj hR hL _ b₂
    · exact (extra_disj hR hL _ b₁).symm
    · unfold extraSet
      by_cases h1 : b₁.1 = 0
      · have h2 : ¬ b₂.1 = 0 := fun h2 => hne (Fin.ext (h1.trans h2.symm))
        simp [h2]
      · simp [h1]
  -- disjoint banks
  · intro c₁ c₂ hne
    show Disjoint (colorChart L (Sum.inr (I.leaders.get c₁))).toSet
      (colorChart L (Sum.inr (I.leaders.get c₂))).toSet
    rw [colorChart_toSet, colorChart_toSet]
    refine PhysicalDivision.disjoint_ownSet hL.ok.1 fun h => hne ?_
    exact (I.leaders_nodup.get_inj_iff).mp (Sum.inr_injective h)
  -- grants and banks
  · intro b c
    show Disjoint (I.grantChart L b).toSet (colorChart L (Sum.inr (I.leaders.get c))).toSet
    rw [grantChart_toSet hR hL, colorChart_toSet]
    exact Disjoint.union_left (PhysicalDivision.disjoint_ownSet hL.ok.1 Sum.inl_ne_inr)
      (extra_disj hR hL _ b).symm
  -- the pieces partition the bank
  · show (⋃ b, (I.grantChart L b).toSet) ∪
      (⋃ c : Fin I.leaders.length, (colorChart L (Sum.inr (I.leaders.get c))).toSet) = I.E.toSet
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.iUnion_subset fun b => grant_sub hR hL b)
        (Set.iUnion_subset fun c => ?_)
      rw [colorChart_toSet]; exact ownSet_sub_E hR hL _
    · intro x hx
      rw [← (remPts_facts hR).2.2.2.1] at hx
      rcases hx with hx | hx
      · rw [← hL.cover] at hx
        simp only [PhysicalDivision.chartSet, Set.mem_iUnion] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        obtain ⟨c, hc, hsc⟩ := hL.owned s hs
        have hxo : x ∈ PhysicalDivision.ownSet (some c) (PhysicalDivision.geo L) := by
          simp only [PhysicalDivision.ownSet, Set.mem_iUnion]; exact ⟨s, hs, hsc, hxs⟩
        cases c with
        | inl l =>
            left
            refine Set.mem_iUnion.mpr ⟨l, ?_⟩
            rw [grantChart_toSet hR hL]; exact Or.inl hxo
        | inr a₀ =>
            right
            have ha₀ : a₀ ∈ I.leaders := (I.mem_order_inr exc).mp hc
            obtain ⟨c, hc'⟩ := List.mem_iff_get.mp ha₀
            refine Set.mem_iUnion.mpr ⟨c, ?_⟩
            rw [colorChart_toSet, hc']; exact hxo
      · left
        refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
        rw [grantChart_toSet hR hL]
        right
        simp [extraSet, hx]
  -- buyers of distinct children are disjoint
  · intro c₁ c₂ hne
    show Disjoint (Set.range (I.childBuyers (I.leaders.get c₁)))
      (Set.range (I.childBuyers (I.leaders.get c₂)))
    rw [Set.disjoint_left]
    intro a h₁ h₂
    rw [mem_range_childBuyers] at h₁ h₂
    exact hne ((I.leaders_nodup.get_inj_iff).mp
      (I.leader_unique (hlead c₁) (hlead c₂) (h₁.symm.trans h₂)))
  -- titles of distinct children are disjoint
  · intro c₁ c₂ hne
    show Disjoint (Set.range (I.childTitles (I.leaders.get c₁)))
      (Set.range (I.childTitles (I.leaders.get c₂)))
    rw [Set.disjoint_left]
    intro b h₁ h₂
    rw [mem_range_childTitles] at h₁ h₂
    exact hne ((I.leaders_nodup.get_inj_iff).mp
      (I.leader_unique (hlead c₁) (hlead c₂) (h₁.symm.trans h₂)))
  -- the matching respects the children
  · intro c a
    show a ∈ Set.range (I.childBuyers _) ↔ I.M' a ∈ Set.range (I.childTitles _)
    rw [mem_range_childBuyers, mem_range_childTitles, Equiv.symm_apply_apply]
  -- each child
  · intro c
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := child_ok hR hF hk2 hL (hlead c)
    exact ⟨h1, h2, h3, fun a' b' _ => h4 a' b', h5,
      fun a' b' h h' => absurd (h6 a' b' h) h'⟩
  -- cross-part guards
  · intro c a' b a hb hedge
    obtain ⟨h1, h2⟩ := cross_ok hR hF hk2 hL (hlead c) a' hb hedge
    exact ⟨fun c' _ => h1 _ (hlead c'), fun _ => h2⟩
  -- frozen buyers
  · intro a hnot
    have hnull : (I.plan.part a).isSome = false := by
      by_contra h
      have h' : (I.plan.part a).isSome = true := by
        cases hb : (I.plan.part a).isSome
        · exact absurd hb h
        · rfl
      obtain ⟨a₀, ha₀, hpa⟩ := I.exists_leader h'
      obtain ⟨c, hc⟩ := List.mem_iff_get.mp ha₀
      exact hnot c (by
        show a ∈ Set.range (I.childBuyers (I.leaders.get c))
        rw [mem_range_childBuyers, hc, hpa])
    have hu : (V (buyers a)).val I.E.toSet = 0 :=
      (hF.part_none a).mp (by simpa using hnull)
    have hg0 : ∀ b, (V (buyers a)).val (I.grantChart L b).toSet = 0 := fun b =>
      le_antisymm (hu ▸ (V (buyers a)).val_mono (grant_sub hR hL b)) ((V (buyers a)).val_nonneg _)
    refine ⟨hu, fun b hb => ?_⟩
    show divScores a b ≤ divScores a (I.M' a)
    rw [hD, hD, hg0, hg0, hMnull a hnull]
    linarith [hF.null a b hu hb]
  -- closed edges and the query bound
  · refine ⟨0, ?_, ?_⟩
    · rw [zero_add]
      exact sum_child_edges_le
    · refine hm.trans (Nat.le_mul_of_pos_right C ?_)
      have : 0 < k ^ 2 := by positivity
      positivity

end DivIn

end SmallValidMain

/-! ## Section 8: The bounded-population physical division subroutine -/

section SmallRunner

/-- Total number of segments in the title grants and the child banks of a division. -/
def segCount {k : ℕ} (res : PhysicalDivisionResult k) : ℕ :=
  ∑ b, (res.divGrants b).segs.length + ∑ c, (res.child c).bank.segs.length

/-- The query constant of the bounded-population branch. -/
noncomputable def smallPopCDiv : ℕ := DivisionToolkit.divSmallPopBudget

/-- An absolute bound on the new public ends of one rounding call in the bounded-population
branch. -/
noncomputable def smallPopEndsBound : ℕ :=
  DivisionToolkit.concreteGeneralRoundEnds DivisionToolkit.divSmallEFFloor 15 500
    (2 * DivisionToolkit.divCutoffK0)

/-- An absolute bound on the total output segment count of the bounded-population branch on a
bank of at most `(1000 (k + 2))^{10}` segments. -/
noncomputable def smallPopSegBound : ℕ := 2 * 17000 ^ 10 + 46 * smallPopEndsBound

variable {k : ℕ}

lemma sum_filter_length_le {Color : Type} [DecidableEq Color] :
    ∀ (cs : List Color), cs.Nodup → ∀ (L : List (PhysicalDivision.RPiece k Color)),
      (cs.map fun c => (L.filter fun s => decide (s.1.own = some c)).length).sum ≤ L.length := by
  intro cs hcs L
  induction L with
  | nil => simp
  | cons s L ih =>
      have h1 : ∀ c, ((s :: L).filter fun t => decide (t.1.own = some c)).length =
          (L.filter fun t => decide (t.1.own = some c)).length +
            (if s.1.own = some c then 1 else 0) := by
        intro c; by_cases h : s.1.own = some c <;> simp [h]
      simp only [h1]
      rw [List.sum_map_add]
      have h2 : ∀ (cs : List Color), cs.Nodup →
          (cs.map fun c => if s.1.own = some c then 1 else 0).sum ≤ 1 := by
        intro cs hcs
        induction cs with
        | nil => simp
        | cons c cs ihc =>
            rw [List.nodup_cons] at hcs
            rw [List.map_cons, List.sum_cons]
            by_cases hc : s.1.own = some c
            · have h0 : (cs.map fun c => if s.1.own = some c then 1 else 0).sum = 0 := by
                refine List.sum_eq_zero fun x hx => ?_
                obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
                have : c' ≠ c := fun h => hcs.1 (h ▸ hc')
                simp only [hc, Option.some.injEq]
                rw [ite_eq_right_iff]
                intro h; exact absurd h.symm this
              rw [h0, ite_eq_left hc]
            · rw [ite_eq_right hc, zero_add]; exact ihc hcs.2
      have := h2 cs hcs
      simp only [List.length_cons]
      omega

namespace DivIn

variable {I : DivIn k} {v : Fin k → CakeValuation}

lemma eF_ge_floor {b_0 : ℕ} (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) (exc : Finset (Fin k)) :
    DivisionToolkit.divSmallEFFloor ≤ I.eF exc := by
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have hP_mono : PhysicalDivision.P0 DivisionToolkit.divL0 k ≤
      PhysicalDivision.P0 DivisionToolkit.divL0 15 := by
    unfold PhysicalDivision.P0 DivisionToolkit.divL0
    have : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    push_cast
    linarith
  have hP_pos := P0_pos k
  have hP15_pos := P0_pos 15
  have hLam_ge : PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 15 ≤
      PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 k := by
    unfold PhysicalDivision.Lam
    exact pow_le_pow_left₀ (inv_nonneg.mpr hP15_pos.le) (inv_anti₀ hP_pos hP_mono) _
  have hLam_pos15 := lam_pos 15
  have hβ_ge15 : (PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 15) ^ 30 ≤
      I.plan.beta :=
    (pow_le_pow_left₀ hLam_pos15.le hLam_ge 30).trans (lam30_le_beta (by omega) hb0 hβ)
  have hδ_ge15 : PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 15
      ((PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 15) ^ 30) ≤
      PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta := by
    unfold PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul (pow_le_pow_left₀ hLam_pos15.le hLam_ge 5)
      (mul_le_mul (pow_le_pow_left₀ hLam_pos15.le hLam_ge 10)
        (mul_le_mul hβ_ge15
          (inv_anti₀ (pow_pos hP_pos 3) (pow_le_pow_left₀ hP_pos.le hP_mono 3))
          (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3))
          (lt_of_lt_of_le (pow_pos hLam_pos15 30) hβ_ge15).le)
        (mul_nonneg (pow_nonneg hLam_pos15.le 30) (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3)))
        (pow_nonneg (hLam_pos15.le.trans hLam_ge) 10))
      (mul_nonneg (pow_nonneg hLam_pos15.le 10)
        (mul_nonneg (pow_nonneg hLam_pos15.le 30) (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3))))
      (pow_nonneg (hLam_pos15.le.trans hLam_ge) 5)
  obtain ⟨hσ1, hσle⟩ := σ_small (I := I) hk2 hk16 exc
  have hσ_le15 : (σ I exc : ℝ) ≤ ((DivisionToolkit.divSigma0 * 15 : ℕ) : ℝ) := by
    have : σ I exc ≤ DivisionToolkit.divSigma0 * 15 :=
      hσle.trans (Nat.mul_le_mul_left _ hk15)
    exact_mod_cast this
  have hσ_pos : (0 : ℝ) < (σ I exc : ℝ) := by exact_mod_cast hσ1
  have hδ_k_pos : 0 < PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k
      I.plan.beta := by
    unfold PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
    have := hF.beta_pos; have := lam_pos k
    positivity
  unfold DivisionToolkit.divSmallEFFloor eF
  exact div_le_div₀ hδ_k_pos.le hδ_ge15 hσ_pos hσ_le15

lemma spEnds_le {b_0 : ℕ} (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) (exc : Finset (Fin k)) {B R : ℕ}
    (hB : B ≤ 500) (hR : R ≤ 2 * DivisionToolkit.divCutoffK0) :
    I.spEnds exc B R ≤ smallPopEndsBound := by
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have heF_ge := eF_ge_floor hF hk2 hk16 hb0 hβ exc
  have hfloor_pos : 0 < DivisionToolkit.divSmallEFFloor := by
    unfold DivisionToolkit.divSmallEFFloor PhysicalDivision.deltaTol PhysicalDivision.etaTol
      PhysicalDivision.gamma0 DivisionToolkit.divSigma0
    have := lam_pos 15; have := P0_pos 15
    positivity
  have hD_le : B * R * 2 ≤ 500 * (2 * DivisionToolkit.divCutoffK0) * 2 :=
    Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB hR)
  have harg_le :
      2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (I.eF exc / 8) ≤
        2 * (15 : ℝ) * ((500 * (2 * DivisionToolkit.divCutoffK0) * 2 : ℕ) : ℝ) /
          (DivisionToolkit.divSmallEFFloor / 8) := by
    have hkR : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    have hDR : ((B * R * 2 : ℕ) : ℝ) ≤ ((500 * (2 * DivisionToolkit.divCutoffK0) * 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hD_le
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    exact mul_le_mul (by linarith) hDR (by positivity) (by positivity)
  have hlog_le :
      Real.log (max 1 (2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (I.eF exc / 8))) ≤
        Real.log (max 1 (2 * (15 : ℝ) * ((500 * (2 * DivisionToolkit.divCutoffK0) * 2 : ℕ) : ℝ) /
          (DivisionToolkit.divSmallEFFloor / 8))) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le_max le_rfl harg_le)
  unfold spEnds smallPopEndsBound DivisionToolkit.concreteGeneralRoundEnds
  dsimp only
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hD_le)
    (Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1)

lemma canonicalize_length_le (l : List ChartSeg) :
    (DivisionToolkit.canonicalizeChart l).segs.length ≤ l.length := by
  unfold DivisionToolkit.canonicalizeChart
  rw [List.length_insertionSort]
  exact List.length_filter_le _ _

/-- **Output segments of the bounded-population division**: at most the final chart length plus
the number of segments of `E`. -/
lemma segCount_resultOf_le {exc : Finset (Fin k)} (hk : 1 ≤ k)
    (L : List (PhysicalDivision.RPiece k (SColor k))) :
    segCount (I.resultOf L) ≤ L.length + I.E.segs.length := by
  have hrem : (DivisionToolkit.remPtsList I.E).length ≤ I.E.segs.length := by
    unfold DivisionToolkit.remPtsList
    rw [List.length_map]; exact List.length_filter_le _ _
  let g : SColor k → ℕ := fun c => (L.filter fun s => decide (s.1.own = some c)).length
  have hg : ((I.order exc).map g).sum ≤ L.length :=
    sum_filter_length_le _ (I.order_nodup exc) L
  have hsplit : ((I.order exc).map g).sum =
      ∑ b, g (Sum.inl b) + ∑ c : Fin I.leaders.length, g (Sum.inr (I.leaders.get c)) := by
    unfold order
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, sum_titleOrder]
    congr 1
    rw [← Fin.sum_univ_fun_getElem I.leaders (g ∘ Sum.inr)]
    rfl
  have hgrant : ∀ b : Fin k, (I.grantChart L b).segs.length ≤
      g (Sum.inl b) + (if b.1 = 0 then (DivisionToolkit.remPtsList I.E).length else 0) := by
    intro b
    refine (canonicalize_length_le _).trans ?_
    rw [List.length_append, colorChart_length]
    split_ifs <;> simp [g]
  have hextra : ∑ b : Fin k, (if b.1 = 0 then (DivisionToolkit.remPtsList I.E).length else 0) ≤
      (DivisionToolkit.remPtsList I.E).length := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have : (Finset.univ.filter fun b : Fin k => b.1 = 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (ha.trans hb.symm)
    nlinarith
  have hbank : ∀ c : Fin I.leaders.length,
      (colorChart L (Sum.inr (I.leaders.get c))).segs.length = g (Sum.inr (I.leaders.get c)) :=
    fun c => colorChart_length L _
  unfold segCount
  have h1 : ∑ b, ((I.resultOf L).divGrants b).segs.length ≤
      ∑ b : Fin k, g (Sum.inl b) + (DivisionToolkit.remPtsList I.E).length := by
    calc ∑ b, ((I.resultOf L).divGrants b).segs.length
        ≤ ∑ b : Fin k, (g (Sum.inl b) +
            (if b.1 = 0 then (DivisionToolkit.remPtsList I.E).length else 0)) :=
          Finset.sum_le_sum fun b _ => hgrant b
      _ ≤ _ := by rw [Finset.sum_add_distrib]; omega
  have h2 : ∑ c, ((I.resultOf L).child c).bank.segs.length =
      ∑ c : Fin I.leaders.length, g (Sum.inr (I.leaders.get c)) :=
    Finset.sum_congr rfl fun c _ => hbank c
  have hk' := hk
  omega

/-- The final chart is short: at most the segments of `E` plus the new public ends of all
rounding calls. -/
lemma final_length_le {b_0 : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) (hb0 : b_0 ≤ 21000)
    (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) :
    L.length ≤ I.E.segs.length + 46 * smallPopEndsBound := by
  obtain ⟨-, -, -, hlen0, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have hexc : exc.card ≤ k := by simpa using Finset.card_le_univ exc
  have hRmax : (I.spP exc).Rmax ≤ 2 * DivisionToolkit.divCutoffK0 := by
    unfold PhysicalDivision.B1Params.Rmax PhysicalDivision.B1Params.cap
    show min k (min I.posSet.card (2 * k + 2)) + I.posSet.card ≤ _
    have : I.posSet.card ≤ k := by simpa using Finset.card_le_univ I.posSet
    unfold DivisionToolkit.divCutoffK0
    omega
  have hends := spEnds_le hF hk2 hk16 hb0 hβ exc (B := Bmax exc) (by unfold Bmax; omega) hRmax
  have hcap : (I.spP exc).cap ≤ k := by
    unfold PhysicalDivision.B1Params.cap; exact min_le_left _ _
  have hord : (I.order exc).length ≤ 2 * k := by
    rw [length_order]; have := I.nparts_le; omega
  have hlen := hL.len
  unfold spNmax at hlen
  have hfac : (I.order exc).length + ((I.spP exc).cap + 1 -
      PhysicalDivision.numClasses I.posSet I.rep0) ≤ 46 := by omega
  have hmul := Nat.mul_le_mul hfac hends
  have hinit : (PhysicalDivision.geo I.initChart).length ≤ I.E.segs.length := hlen0
  omega

end DivIn

/-- **The bounded-population physical division** (`2 ≤ k < 16`, Section B.4, lines 1832–1834):
one Section B.1 attempt on the recorded bank with every positive buyer designated, followed by
the conversion of the rounded pieces into title grants and one child per positive part. All
runtime values are read from `bvals`, the plan, `preScores` and `G_div`. -/
noncomputable def runSmallPopDivision {n k : ℕ} (C_ref : ℕ) (buyers : Fin k ↪ Fin n)
    (B : Chart) (bvals : Fin k → List ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (acct : UnspentAccount k B) (plan : RawDivisionPlan k B) :
    RWTree n (PhysicalDivisionResult k) :=
  let I : DivIn k := ⟨B, bvals, G_div, preScores, acct, plan⟩
  (MeasuredGap.relabelTree buyers (I.spTree (I.exc (2 * H_levels k + C_ref)))).map
    fun res => I.resultOf (finalChart res)

/-- **Specification of the bounded-population physical division**: for `2 ≤ k < 16`, on a valid
recorded bank with a quantitative proper plan, every run issues only valid queries, uses at most
`smallPopCDiv` of them, and returns a valid physical division (all clauses of
`PhysicalDivisionResult.Valid`) whose grants and child banks have at most
`2 |E| + 46 smallPopEndsBound` segments in total. -/
theorem runSmallPopDivision_spec {b_0 C_ref C_atom : ℕ} (hb0 : b_0 ≤ 21000)
    {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (B : Chart)
    (bvals : Fin k → List ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (acct : UnspentAccount k B) (plan : RawDivisionPlan k B)
    (hk2 : 2 ≤ k) (hk16 : k < DivisionToolkit.divCutoffK0) (hB : B.Valid)
    (hbvals : ∀ a : Fin k, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hplan : plan.IsQuantProperPlan b_0 C_ref C_atom acct.refund G_div preScores
      (fun a => V (buyers a))) :
    SpecDep V
      (fun res m => PhysicalDivisionResult.Valid smallPopCDiv V buyers B G_div preScores res m ∧
        segCount res ≤ 2 * B.segs.length + 46 * smallPopEndsBound)
      (runSmallPopDivision C_ref buyers B bvals G_div preScores acct plan) := by
  let I : DivIn k := ⟨B, bvals, G_div, preScores, acct, plan⟩
  have hR : I.Recorded (fun a => V (buyers a)) := ⟨hB, hbvals⟩
  have hF : I.PlanFacts (fun a => V (buyers a)) := DivIn.planFacts hR hplan.1
  have hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ I.plan.beta := hplan.2.1
  have hexc : I.ExcOK (2 * H_levels k + C_ref) (I.exc (2 * H_levels k + C_ref)) :=
    I.exc_spec hplan.2.2.1
  have hspec := DivIn.spTree_spec hR hF hk2 hk16 hb0 hβ hexc
  have hrel := MeasuredGap.spec_relabel buyers (V := V) hspec
  refine (SpecDep.of_spec hrel).map fun res m ⟨⟨st, hres, hI, hw⟩, hm⟩ => ?_
  subst hres
  have hL := DivIn.final_of_inv hR hF hk2 hk16 hb0 hβ hexc hI hw
  have hcost := DivIn.spCost_le hF hk2 hk16 hb0 hβ (I.exc (2 * H_levels k + C_ref))
  refine ⟨DivIn.resultOf_valid hR hF hk2 hL (hm.trans hcost), ?_⟩
  have h1 := DivIn.segCount_resultOf_le (I := I) (exc := I.exc (2 * H_levels k + C_ref))
    (by omega) st.chart
  have hE : I.E.segs.length = B.segs.length := rfl
  have h2 := DivIn.final_length_le hR hF hk2 hk16 hb0 hβ hL
  show segCount (I.resultOf st.chart) ≤ _
  omega

/-- The total output segment count of the bounded-population division is an absolute constant on
an atom-coalesced bank. -/
lemma smallPop_segCount_le {k : ℕ} (hk16 : k < DivisionToolkit.divCutoffK0) {B : Chart}
    (hlen : B.segs.length ≤ (1000 * (k + 2)) ^ 10) {res : PhysicalDivisionResult k}
    (h : segCount res ≤ 2 * B.segs.length + 46 * smallPopEndsBound) :
    segCount res ≤ smallPopSegBound := by
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have : (1000 * (k + 2)) ^ 10 ≤ 17000 ^ 10 := Nat.pow_le_pow_left (by omega) 10
  unfold smallPopSegBound
  omega

end SmallRunner

/-! ## Section 9: The packaged setup `buildDivSetup` -/

section Packaged

/-- **The `V`-free setup of Section B.4** for an input `(E, bvals, G_div, preScores, acct, plan)`:
the bundled input together with the chosen exceptional titles. Every derived runtime value
(normalized plan `frac`, rematched matching `M'`, subsidies, bonuses, part leaders, bank rate `γ₀`,
balancing share, color rates `rate`, processing order `order`, basis sizes `Bc`, the initial chart
`initChart` and the bounded-population tree `spTree`) is a field function of this pair. -/
noncomputable def buildDivSetup {k : ℕ} (C_ref : ℕ) (E : Chart) (bvals : Fin k → List ℝ)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E) : DivIn k × Finset (Fin k) :=
  let I : DivIn k := ⟨E, bvals, G_div, preScores, acct, plan⟩
  (I, I.exc (2 * H_levels k + C_ref))

/-- **The semantic facts of the setup**: the records are correct, the plan facts hold, the
normalized plan is valid, the exceptional titles are at most `2H + C_ref ≤ 200 ⌈k^{1/20}⌉` and
the other rates lie in the span of six lifted step functions, the rematched matching is a perfect
matching of `G_div` keeping parts and freezing null buyers, the bank rate and the balancing share
are positive, all rates are nonnegative and add up to one on every segment, the processing order is
duplicate-free with the exceptional titles first, the initial chart is a correct recorded chart of
`unionSegIco E`, and `Λ^{30} ≤ β ≤ 1`. -/
theorem buildDivSetup_spec {b_0 C_ref C_atom : ℕ} (hb0 : b_0 ≤ 21000) (hCref : C_ref ≤ 4)
    {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (bvals : Fin k → List ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk2 : 2 ≤ k) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hplan : plan.IsQuantProperPlan b_0 C_ref C_atom acct.refund G_div preScores
      (fun a => V (buyers a))) :
    let I := (buildDivSetup C_ref E bvals G_div preScores acct plan).1
    let exc := (buildDivSetup C_ref E bvals G_div preScores acct plan).2
    let v : Fin k → CakeValuation := fun a => V (buyers a)
    I.Recorded v ∧ I.PlanFacts v ∧ I.frac.Valid ∧
    I.ExcOK (2 * H_levels k + C_ref) exc ∧
    exc.card ≤ 200 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ ∧
    (∃ w : Fin 6 → ℝ → ℝ, ∀ c, c ∉ DivIn.excColors exc →
      ∃ a : Fin 6 → ℝ, ∀ y, I.rate c y = ∑ t, a t * w t y) ∧
    (I.G.IsPerfectMatching I.M' ∧
      (∀ i, I.plan.part (I.plan.M.symm (I.M' i)) = I.plan.part i) ∧
      (∀ i, (I.plan.part i).isSome = false → I.M' i = I.plan.M i)) ∧
    0 < I.γ₀ ∧ 0 < I.eqShare ∧
    (∀ c y, 0 ≤ I.rate c y) ∧
    (∀ (r : Fin E.segs.length) (y : ℝ), y ∈ DivisionToolkit.segIcoSet E r →
      ((I.order exc).map fun c => I.rate c y).sum = 1) ∧
    (I.order exc).Nodup ∧ PhysicalDivision.ExcFirst (DivIn.excColors exc) (I.order exc) ∧
    PhysicalDivision.ChartOK v I.initChart ∧
    PhysicalDivision.chartSet (PhysicalDivision.geo I.initChart) =
      DivisionToolkit.unionSegIco E ∧
    (PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 k) ^ 30 ≤ I.plan.beta ∧
    I.plan.beta ≤ 1 := by
  intro I exc v
  have hR : I.Recorded v := ⟨hE, hbvals⟩
  have hF : I.PlanFacts v := DivIn.planFacts hR hplan.1
  have hexc : I.ExcOK (2 * H_levels k + C_ref) exc := I.exc_spec hplan.2.2.1
  obtain ⟨hOK, -, hU, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  refine ⟨hR, hF, DivIn.frac_valid hR hF, hexc,
    hexc.1.trans (excCard_le_rpow (by omega) hCref), DivIn.rate_span hexc,
    DivIn.M'_facts hR hF (by omega), DivIn.γ₀_pos hF, DivIn.eqShare_pos hR hF (by omega),
    DivIn.rate_nonneg hR hF (by omega), fun r y hy => DivIn.order_sum_on_seg hR hF (by omega) exc hy,
    I.order_nodup exc, I.excFirst exc, hOK, hU, lam30_le_beta (by omega) hb0 hplan.2.1,
    DivIn.beta_le_one hF⟩

end Packaged

/-! ## Section 10: An obstruction in the step-aware division hypotheses

`DivisionToolkit.StepDivHyp.sel` (like `PhysicalDivision.DivHyp.sel`) asks for the basis-selection
contract `SelOKOn` for *every* option statistic `opt = some (Q, c₀)`, including statistics that the
controller never produces. With a positive option rate `Λ`, a constant statistic can make the
denominator of a sequential target arbitrarily small, so no bounded basis exists. Hence no
`StepDivHyp` with `0 < D.Λ` exists, and `spec_division_step` can only be invoked with `D.Λ = 0`, which
gives the restarted rounding no option families (`OptionData.Valid` needs `0 < Λ`). -/

section Obstruction

lemma finRange_last_two (n : ℕ) (h : 2 ≤ n) :
    ∃ pre : List (Fin n), List.finRange n = pre ++ [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨((List.finRange m).map Fin.castSucc).map Fin.castSucc, ?_⟩
  rw [List.finRange_succ_last, List.finRange_succ_last]
  simp [Fin.last, Fin.castSucc]

/-- **No bounded basis for all option statistics**: if the base rates of an attempt after a
restart are constant on some interval `[a, b)` and there are at least two positive buyers, then
the basis-selection contract cannot hold for every option statistic unless `Λ ≤ 0`. -/
theorem selOKOn_all_options_forces_nonpos {k : ℕ} {Base : Type}
    (D : PhysicalDivision.DivData k Base) (Bc : PhysicalDivision.DColor Base D.p → ℕ)
    (sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) → List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ))
    (hp : 2 ≤ D.p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hconst : ∀ c y, y ∈ Set.Ico a b → D.f₁ c y = D.f₁ c a)
    (hsel : ∀ opt, PhysicalDivision.SelOKOn (D.order opt) (D.rates opt) (sel (D.rates opt)) Bc) :
    D.Λ ≤ 0 := by
  by_contra hΛ
  push Not at hΛ
  let i₁ : Fin D.p := ⟨D.p - 2, by omega⟩
  let i₂ : Fin D.p := ⟨D.p - 1, by omega⟩
  let c : PhysicalDivision.DColor Base D.p := Sum.inr (true, i₁)
  let c' : PhysicalDivision.DColor Base D.p := Sum.inr (true, i₂)
  let rest : List (PhysicalDivision.DColor Base D.p) :=
    (List.finRange D.p).map fun i => Sum.inr (false, i)
  let M : ℕ := Bc c + 1
  have hm1 : (1 : ℝ) ≤ (M : ℝ) := by
    have : 1 ≤ M := Nat.le_add_left 1 _
    exact_mod_cast this
  set m : ℝ := (M : ℝ) with hm_def
  have hpR : (2 : ℝ) ≤ (D.p : ℝ) := by exact_mod_cast hp
  set dn : ℝ := (D.p : ℝ) - 1 + 1 / m with hdn
  have hdn_pos : 0 < dn := by
    have : 0 < 1 / m := by positivity
    linarith
  set t : ℝ := ((D.p : ℝ) + 1 - 1 / m) / dn with ht
  let Q : ℝ → ℝ := fun _ => 4 * t
  let opt : Option ((ℝ → ℝ) × ℝ) := some (Q, 0)
  -- the suffix of the processing order
  obtain ⟨pre, hpre⟩ := finRange_last_two D.p hp
  have hXs : (List.finRange D.p).map (fun i => (true, i)) =
      pre.map (fun i => (true, i)) ++ [(true, i₁), (true, i₂)] := by
    rw [hpre]; simp [i₁, i₂]
  have hsuf : (c :: c' :: rest) <:+ D.order opt := by
    refine ⟨D.ordB.map Sum.inl ++ (pre.map fun i => (true, i)).map Sum.inr, ?_⟩
    simp only [PhysicalDivision.DivData.order, PhysicalDivision.DivData.optList, opt]
    rw [hXs]
    simp [c, c', rest]
  -- the one-piece chart `[a, b)`
  let L : List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) := [⟨a, b, none⟩]
  have hgeo : PhysicalDivision.GeoOK L := by
    refine ⟨fun s hs => ?_, by simp [L]⟩
    simp only [L, List.mem_singleton] at hs
    subst hs
    exact ⟨ha, hab, hb⟩
  have hstep : ∀ l, PhysicalDivision.StepOn L (D.rates opt l) := by
    intro l s hs y hy
    simp only [L, List.mem_singleton] at hs
    subst hs
    cases l with
    | inl b₀ =>
        simp only [PhysicalDivision.DivData.rates, opt]
        exact hconst b₀ y hy
    | inr x =>
        obtain ⟨x, i⟩ := x
        simp [PhysicalDivision.DivData.rates, PhysicalDivision.DivData.optRate, opt, Q]
  obtain ⟨hlen, hbnd, hrep⟩ := hsel opt c c' rest L hsuf hgeo hstep
  set ψ : ℝ → ℝ := fun y => PhysicalDivision.seqTarget (c' :: rest)
    (fun l => D.rates opt l y) c' with hψ
  have hψmem : ψ ∈ ((fun _ : ℝ => (1 : ℝ)) ::
      (c' :: rest).map (fun j y => PhysicalDivision.seqTarget (c' :: rest)
        (fun l => D.rates opt l y) j)) := by
    simp [ψ]
  obtain ⟨coef, hcoef, hrepr⟩ := hrep ψ hψmem
  have hval := hrepr ⟨a, b, none⟩ (by simp [L]) rfl a ⟨le_rfl, hab⟩
  -- the bound from the representation
  have hbound : |ψ a| ≤ (Bc c : ℝ) := by
    rw [hval]
    calc |∑ i, coef i * (sel (D.rates opt) (c :: c' :: rest) L).get i a|
        ≤ ∑ i, |coef i * (sel (D.rates opt) (c :: c' :: rest) L).get i a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (sel (D.rates opt) (c :: c' :: rest) L).length, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have h1 := hcoef i
          have h2 := hbnd _ (List.get_mem _ i) a
          have h3 : 0 ≤ |(sel (D.rates opt) (c :: c' :: rest) L).get i a| := abs_nonneg _
          nlinarith
      _ = ((sel (D.rates opt) (c :: c' :: rest) L).length : ℝ) := by simp
      _ ≤ (Bc c : ℝ) := by exact_mod_cast hlen
  -- the value of the target
  have hX : D.rates opt c' a = D.Λ * (1 + t) := by
    show D.Λ * (1 + (if true = true then (1 : ℝ) else -1) * (4 * t - 0) / 4) = _
    simp only [ite_true]; ring
  have hY : ∀ i, D.rates opt (Sum.inr (false, i)) a = D.Λ * (1 - t) := by
    intro i
    show D.Λ * (1 + (if false = true then (1 : ℝ) else -1) * (4 * t - 0) / 4) = _
    simp only [Bool.false_eq_true, ite_false]; ring
  have hsum : ((c' :: rest).map fun l => D.rates opt l a).sum =
      D.Λ * (1 + t) + (D.p : ℝ) * (D.Λ * (1 - t)) := by
    simp only [List.map_cons, List.sum_cons, rest, List.map_map, Function.comp_def, hX, hY]
    rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  have hm0 : m ≠ 0 := by linarith
  have hdn0 : dn ≠ 0 := hdn_pos.ne'
  have e1 : (1 + t) * dn = 2 * D.p := by
    rw [ht, add_mul, div_mul_cancel₀ _ hdn0, hdn]; ring
  have e2 : (1 - t) * dn = -2 + 2 / m := by
    rw [ht, sub_mul, div_mul_cancel₀ _ hdn0, hdn]; ring
  have h1t_pos : 0 < 1 + t := by
    by_contra hneg
    push Not at hneg
    have : (1 + t) * dn ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hdn_pos.le
    rw [e1] at this
    linarith
  have hsum' : D.Λ * (1 + t) + (D.p : ℝ) * (D.Λ * (1 - t)) = D.Λ * (1 + t) / m := by
    apply mul_right_cancel₀ hdn0
    have l1 : (D.Λ * (1 + t) + (D.p : ℝ) * (D.Λ * (1 - t))) * dn =
        D.Λ * ((1 + t) * dn) + D.p * D.Λ * ((1 - t) * dn) := by ring
    have l2 : (D.Λ * (1 + t) / m) * dn = D.Λ * ((1 + t) * dn) / m := by ring
    rw [l1, l2, e1, e2]
    field_simp
    ring
  have hΛ0 : D.Λ ≠ 0 := hΛ.ne'
  have h1t0 : 1 + t ≠ 0 := h1t_pos.ne'
  have hne : D.Λ * (1 + t) / m ≠ 0 := by
    have : 0 < D.Λ * (1 + t) / m := by
      have : 0 < m := by linarith
      positivity
    exact this.ne'
  have hψa : ψ a = m := by
    simp only [ψ, PhysicalDivision.seqTarget]
    rw [hsum, hsum', ite_eq_right hne, hX]
    field_simp
  rw [hψa, abs_of_pos (by linarith)] at hbound
  have : (M : ℝ) = (Bc c : ℝ) + 1 := by simp [M]
  linarith

/-- Consequently every `StepDivHyp` whose base rates are constant on some interval, with at least
two positive buyers, has option rate `Λ = 0`. -/
theorem stepDivHyp_lam_eq_zero {k : ℕ} {Base Out : Type}
    {V : Fin k → CakeValuation} {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkit.StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (hp : 2 ≤ D.p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hconst : ∀ c y, y ∈ Set.Ico a b → D.f₁ c y = D.f₁ c a) :
    D.Λ = 0 :=
  le_antisymm (selOKOn_all_options_forces_nonpos D E.Bc sel hp ha hab hb hconst
    fun opt => (H.sel opt).1) H.Λ_nonneg

end Obstruction

end LeanCubic.UpperBound.OracleDivSetup
