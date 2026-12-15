import LeanCubic.UpperBound.OracleEncBotAudit

/-!
# The enclosed last scale: the decision table on two layouts, with private prices

This module is the second version of `OracleEncBotAudit`. It runs the same decision table of
Lemma C.5, with Section F.5 at `E = ∅`, for an enclosed call at the last scale `j = H + 1`, on the
two completed layouts of Section F.2. We want the table to accept the layouts that the stage of
Appendix D and Sections F.2–F.4 actually builds, so we change four things, and the rest of the
table stays as in `OracleEncBotAudit`.

1. **Home backups up to `5 e₀`.** The stock only guarantees that a whole slot and a home backup
   differ by at most `5 e₀ c_i` (`PreparedStockValid.hHomeBackupBound`, Section F.2). So
   `anchor_bk`, `T_bk` and `wit_bk` ask for `5 e₀`, and the exchange and the two-crop division
   carry the factor (`EncAuditMode.e5`). The numerics have ample room for it.
2. **Witnesses up to a polynomial factor.** A signed list of length `O(k)` (Lemmas A.4 and F.1)
   keeps only a fraction `N^{-4}` of the demand, so `wit_cover` asks for `D_a ≤ P_wit |z_a|` with
   `P_wit = N^4`. To keep the signal of a funded witness, we take the signal range
   `g = t N^{-6}` (`EncAuditMode.gV2`). The host errors `16 k² · 8 · 5 e₀` stay far below `g`,
   and the slack `g / (100 k³)` stays above the reading floor `N^{-1400}`.
3. **Private-price attainers (Appendix D).** Part of the open shortfall of a layout may sit in the
   private grants of a reader class, where no witness can pay it. We record `σ_i(W)` (`sv`) and
   charge the private-price error `b_i = b_{cls i} σ_i(W)`, where `b_c` is the error of the optimal
   private fit of class `c` (`fitL`). The demand `D_i + b_i` covers the shortfall, so the first
   marks cover `2 K_tax max(D_i, b_i, p_i)`. Suppose the anchor ends at a private-price attainer
   `u` and is funded. Then its signal `g = b_u / B_u` lies between `t / 4` and `K_tax⁻¹ / 2`
   (`price_g_bounds`). Every row of `u`'s class reads new cake in one measure, so on the heavy
   private incidences of the class the post-withdrawal table in pool units is the entrance table
   scaled by `σ_u(W) / B_u`, plus title offsets. Hence Lemma D.1 gives a batch of
   reciprocal-degree weight above `1/8` with forcing loss at least `g`. Paying it continues the
   call, charged by `PhaseLeafEvent.privatePrice` (`priceStage_specV2`). An unfunded attainer
   calls the calibrated exit, which may now assume `b_i ≤ 100 t c_i` as well.
4. **One slot per failed reading.** A failed reading of a pool payment returns a piece of up to
   three slots. Measuring the whole piece would split the pool into up to `16` held entries, so we
   first narrow the piece to its slot with the largest gap (`TK.bestDiscrepantSlot`,
   `narrowDiscV2`). This costs six queries and divides the gap by at most three. Then every early
   division that the table returns by itself holds at most `10` entries (`ExitShape`): five after
   a narrowed reading, nine after Lemma C.3, three after Lemma A.2.

## Main results

* `runEncBotAuditV2_spec`: for `C_w ≥ C_w_enc_aud_v2 = 20000`, every run returns an outcome
  satisfying `EnclosedLevelOutcome.Sem` within half of `levelWorkBudget C_w K (H + 1)`. Any
  property `PostExtra` that holds at every leaf of the calibrated exit and at every outcome of
  shape `ExitShape` holds at the returned outcome.
* `runEncBotAuditV2_spec_shape`: the case `PostExtra = ExitShape`.
* `runEncBotAuditV2_spec'` and `runEncBotAuditV2_good`: the plain specification, and the explicit
  count `auditQueriesV2 = 26 k + 6 |activeEdges| + 9` plus the calibrated exit's quarter.
* `EncFineDecisionInput.priceStage_specV2`: the funded private-price attainer.
* `runEncBotAuditV2_leaves`: the shape of the exits, along every run, whatever the replies.

## Where this departs from the prompt

* The fit behind `b_i` runs over the heavy private incidences at the cutoff `levelCutoff K j` of
  the call's level, which is `d_H` at the last scale. The prompt suggested
  `OracleDenseStockPrelim.fitC`, whose cutoff is `OracleDensePrelim.dLev inp = d_{H+1}`. At
  `j = H + 1` this is below `d_H`, and `PhaseLeafEvent.privatePrice` at level `H + 1` deletes only
  incidences at titles of degree at least `d_H`.
* The first marks are `2 K_tax D_a` at a shortfall attainer, so `wit_cover` asks for a witness
  as soon as `t c_a ≤ 2 D_a`. The branch tests are strict: a signed attainer has
  `max(b_u, p_u) < D_u`, and a tie `b_u = p_u` goes to the calibration attainer.
* Nothing is owed when `max(D_i, b_i, p_i) ≤ 0` in every row.
* `runEncBotAuditV2_spec` tracks `PostExtra` along all leaves (`AllLeaves`), so the calibrated
  exit must satisfy it at all its leaves. It bounds the held chart of every early division, but it
  does not describe how the grants arise from the layouts.
-/

set_option maxRecDepth 4000

/-! ## Part 1: The constants of the second version -/

namespace LeanCubic.UpperBound.OracleEncBotAudit.EncAuditMode

open LeanCubic LeanCubic.UpperBound OracleDenseAuditF5

local notation "ypow" => OracleDenseAuditF5.ypow

/-- Guaranteed range `g = t N^{-6}` of a funded signed signal, in pool units. -/
noncomputable def gV2 (m : EncAuditMode) (k : ℕ) : ℝ := m.t_trig k * ypow k 6

/-- The tolerance `5 e₀` between a whole slot and a home backup (Section F.2). -/
noncomputable def e5 (m : EncAuditMode) (k : ℕ) : ℝ := 5 * m.e0_bound k

lemma gV2_eq (m : EncAuditMode) (k : ℕ) : m.gV2 k = ypow k (m.kExp + 89) := by
  unfold gV2 t_trig; exact (ypow_add' k (by omega)).symm

section Numeric

variable {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode)
include hk

lemma gV2_pos : 0 < m.gV2 k := by rw [gV2_eq]; exact ypow_pos hk _
lemma e5_pos : 0 < m.e5 k := by unfold e5; have := m.e0_pos hk; positivity
lemma gV2_le_one : m.gV2 k ≤ 1 := by rw [gV2_eq]; exact ypow_le_one hk _
lemma gV2_le_small : m.gV2 k ≤ 1 / 1000 := by
  rw [gV2_eq]; exact (ypow_anti hk (by omega)).trans (ypow_one_le hk)
lemma gV2_le_t : m.gV2 k ≤ m.t_trig k := by
  unfold gV2; exact mul_le_of_le_one_right (m.t_pos hk).le (ypow_le_one hk 6)
lemma gV2_ge : ypow k 1334 ≤ m.gV2 k := by
  rw [gV2_eq]; exact ypow_anti hk (by have := m.kExp_le; omega)

/-- Host errors fit the signed exchange: `16 k² (8 · 5 e₀) ≤ g`. -/
lemma e5_small : 16 * (k : ℝ) ^ 2 * (8 * m.e5 k) ≤ m.gV2 k := by
  unfold e5 gV2
  rw [m.e0_eq k, θ, ypow_add' k (show 6 + 77 = 83 by norm_num)]
  have h77 : (k : ℝ) ^ 2 * ypow k 77 ≤ 1 / 1000000 := OracleEncBotAudit.EncAuditMode.k2_le_y hk 77
    (by norm_num)
  have ht := (m.t_pos hk).le
  have h6 := (ypow_pos hk 6).le
  have e : 16 * (k : ℝ) ^ 2 * (8 * (5 * (m.t_trig k * (ypow k 6 * ypow k 77)))) =
      640 * (m.t_trig k * ypow k 6) * ((k : ℝ) ^ 2 * ypow k 77) := by ring
  rw [e]
  have h0 : 0 ≤ m.t_trig k * ypow k 6 := mul_nonneg ht h6
  have : 640 * (m.t_trig k * ypow k 6) * ((k : ℝ) ^ 2 * ypow k 77) ≤
      640 * (m.t_trig k * ypow k 6) * (1 / 1000000) :=
    mul_le_mul_of_nonneg_left h77 (by positivity)
  linarith

lemma afford_exch2 :
    (k : ℝ) ^ 2 * (m.t₀ k + 2 * m.κ k + 2 * (8 * m.e5 k) + m.gV2 k / (10 * k) / k) ≤ 1 / 4 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (m.t₀ k + 2 * m.κ k + 2 * (8 * m.e5 k) + m.gV2 k / (10 * k) / k) =
      3 * ((k : ℝ) ^ 2 * m.κ k) + 12 * ((k : ℝ) ^ 2 * m.θ k) +
        80 * ((k : ℝ) ^ 2 * m.e0_bound k) + m.gV2 k / 10 := by
    unfold t₀ e5; field_simp; ring
  rw [e]
  have h1 : (k : ℝ) ^ 2 * m.κ k ≤ 1 / 1000000 := k2_le_y hk _ (by have := m.kExp_ge; omega)
  have h2 : (k : ℝ) ^ 2 * m.θ k ≤ 1 / 1000000 := k2_le_y hk _ (by norm_num)
  have h3 : (k : ℝ) ^ 2 * m.e0_bound k ≤ 1 / 1000000 := k2_le_y hk _ (by omega)
  have h4 := m.gV2_le_one hk
  linarith

lemma afford_graph2 :
    (k : ℝ) ^ 2 * (m.t₀ k + m.gV2 k / (100 * (k : ℝ) ^ 2) / k) ≤ 1 / 4 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (m.t₀ k + m.gV2 k / (100 * (k : ℝ) ^ 2) / k) =
      (k : ℝ) ^ 2 * m.κ k + 12 * ((k : ℝ) ^ 2 * m.θ k) + m.gV2 k / (100 * k) := by
    unfold t₀; field_simp
  rw [e]
  have h1 : (k : ℝ) ^ 2 * m.κ k ≤ 1 / 1000000 := k2_le_y hk _ (by have := m.kExp_ge; omega)
  have h2 : (k : ℝ) ^ 2 * m.θ k ≤ 1 / 1000000 := k2_le_y hk _ (by norm_num)
  have h4 := m.gV2_le_small hk
  have h5 : m.gV2 k / (100 * k) ≤ m.gV2 k := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [m.gV2_pos hk]
  nlinarith

lemma ζ_div_ge2 : ypow k 1400 ≤ m.gV2 k / (100 * (k : ℝ) ^ 2) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_div, le_div_iff₀ (by positivity)]
  have ht := m.gV2_ge hk
  have e : ypow k 1400 = ypow k 1334 * ypow k 66 := ypow_add' k (by norm_num)
  have h66 : ypow k 66 ≤ ypow k 3 := ypow_anti hk (by norm_num)
  have hk3 : (k : ℝ) ^ 3 * ypow k 3 = 1 / 1000000000 := by
    rw [← ypow_def, ← mul_pow, k_mul_y hk]; norm_num
  rw [e]
  have h1 : ypow k 1334 * ypow k 66 * (100 * (k : ℝ) ^ 2 * k) ≤
      ypow k 1334 * (100 * ((k : ℝ) ^ 3 * ypow k 3)) := by
    have : ypow k 66 * (100 * (k : ℝ) ^ 2 * k) ≤ ypow k 3 * (100 * (k : ℝ) ^ 2 * k) :=
      mul_le_mul_of_nonneg_right h66 (by positivity)
    have h0 := (ypow_pos hk 1334).le
    nlinarith
  rw [hk3] at h1
  have := ypow_pos hk 1334
  nlinarith

lemma ζ_le_hEx2 :
    m.gV2 k / (100 * (k : ℝ) ^ 2) / k ≤ m.gV2 k / (10 * k) / k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply div_le_div_of_nonneg_left (m.gV2_pos hk).le (by positivity)
  nlinarith

/-- The two-crop account with the backup tolerance `5 e₀`: `20 e₀ ≤ N^{-22} θ / 4`. -/
lemma a2_e5_le : 4 * m.e5 k ≤ ypow k 22 * (m.θ k / 2) / 2 := by
  unfold e5 θ
  rw [show ypow k 22 * (ypow k 83 / 2) / 2 = ypow k 105 / 4 by
    rw [ypow_add' k (show 22 + 83 = 105 by norm_num)]; ring]
  have h1 : m.e0_bound k ≤ ypow k 106 := (m.e0_le hk).trans (ypow_anti hk (by norm_num))
  have h2 := ypow_succ_le hk 105
  have := ypow_pos hk 105
  linarith

lemma afford_price {g : ℝ} (hg : g ≤ m.κ k) :
    (k : ℝ) ^ 2 * (m.t₀ k + g / k) ≤ 1 / 4 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (m.t₀ k + g / k) =
      (k : ℝ) ^ 2 * m.κ k + 12 * ((k : ℝ) ^ 2 * m.θ k) + k * g := by
    unfold t₀; field_simp
  rw [e]
  have h1 : (k : ℝ) ^ 2 * m.κ k ≤ 1 / 1000000 := k2_le_y hk _ (by have := m.kExp_ge; omega)
  have h2 : (k : ℝ) ^ 2 * m.θ k ≤ 1 / 1000000 := k2_le_y hk _ (by norm_num)
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have h3 : (k : ℝ) * m.κ k ≤ 1 / 1000 := by
    have : m.κ k ≤ ypow k 1 := (m.κ_le hk).trans (ypow_anti hk (by norm_num))
    calc (k : ℝ) * m.κ k ≤ k * ypow k 1 := mul_le_mul_of_nonneg_left this hkR.le
      _ = 1 / 1000 := hy
  have : (k : ℝ) * g ≤ k * m.κ k := mul_le_mul_of_nonneg_left hg hkR.le
  linarith

/-- The signal of a funded private-price attainer: if the anchor ends at `R_u = 2 K_tax b_u` and
`θ c_u ≤ R_u`, then `t / 4 ≤ b_u / (R_u + c_u) ≤ K_tax⁻¹ / 2`. -/
lemma price_g_bounds {R c b : ℝ} (hRb : R = 2 * m.Ktax k * b)
    (hf : m.Ktax k * m.t_trig k * c ≤ R) (hR : 0 < R) (hc : 0 ≤ c) :
    m.t_trig k / 4 ≤ b / (R + c) ∧ b / (R + c) ≤ m.κ k / 2 := by
  have hκ := m.κ_pos hk
  have hKκ : m.κ k * m.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
  have hb : b = m.κ k * R / 2 := by
    rw [hRb]
    calc b = m.κ k * m.Ktax k * b := by rw [hKκ, one_mul]
      _ = m.κ k * (2 * m.Ktax k * b) / 2 := by ring
  have hB : 0 < R + c := by linarith
  have htc : m.t_trig k * c ≤ m.κ k * R := by
    have h1 := mul_le_mul_of_nonneg_left hf hκ.le
    calc m.t_trig k * c = m.κ k * m.Ktax k * m.t_trig k * c := by rw [hKκ, one_mul]
      _ = m.κ k * (m.Ktax k * m.t_trig k * c) := by ring
      _ ≤ m.κ k * R := h1
  have htR : m.t_trig k * R ≤ m.κ k * R := mul_le_mul_of_nonneg_right (m.t_le_κ hk) hR.le
  constructor
  · rw [le_div_iff₀ hB, hb]; nlinarith
  · rw [div_le_iff₀ hB, hb]; nlinarith

/-- The slack of a private-price payment is above the reading floor: `N^{-1400} ≤ g / k`. -/
lemma price_h_ge {g : ℝ} (hg : m.t_trig k / 4 ≤ g) : ypow k 1400 ≤ g / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkR]
  have h1 : ypow k 1400 ≤ ypow k 1329 := ypow_anti hk (by norm_num)
  have h2 : ypow k 1329 = ypow k 1328 * ypow k 1 := ypow_add' k rfl
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have ht := m.t_ge hk
  have h0 := ypow_pos hk 1328
  have h3 : ypow k 1400 * k ≤ ypow k 1328 * (k * ypow k 1) := by
    rw [h2] at h1; nlinarith
  rw [hy] at h3
  linarith

end Numeric

end LeanCubic.UpperBound.OracleEncBotAudit.EncAuditMode

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound OracleDenseAuditF5
open LeanCubic.UpperBound.OracleEncBotAudit

local notation "ypow" => OracleDenseAuditF5.ypow

/-- The fraction `P_wit⁻¹ = N^{-4}` of a funded shortfall demand that its witness retains. It leaves
room for signed lists of length `O(k)` (Lemmas A.4 and F.1). -/
noncomputable def P_wit (k : ℕ) : ℝ := (1000 * (k : ℝ)) ^ 4

lemma P_wit_mul (k : ℕ) (hk : 1 ≤ k) : P_wit k * ypow k 4 = 1 := by
  unfold P_wit
  rw [← ypow_def, ← mul_pow]
  have hN : (1000 * (k : ℝ)) * (N_prec k)⁻¹ = 1 := by
    unfold N_prec
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  rw [hN, one_pow]

lemma P_wit_pos (k : ℕ) (hk : 1 ≤ k) : 0 < P_wit k := by
  unfold P_wit
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

section ReadTol

open TrialToolkit TrialToolkit.TK

variable {k : ℕ} (hk : 1 ≤ k)
include hk

/-- The reading tolerance of a payment is above three times the measured gap. -/
lemma readTol_ge3 {τ h r B : ℝ} (hτ : ypow k 36 ≤ τ) (hτ1 : τ ≤ 1)
    (hh : ypow k 1400 ≤ h) (hrB : B ≤ 2 * r) (hB : 0 < B) :
    3 * (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ paymentReadTol τ (paymentRefTailFrac h r B) := by
  have hb : ypow k 1400 / 40 ≤ paymentRefTailFrac h r B := by
    unfold paymentRefTailFrac
    have h1 : ypow k 1400 ≤ 1 := ypow_le_one hk 1400
    have h0 := ypow_pos hk 1400
    refine le_min (le_min (by linarith) (by linarith)) ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hB]
    nlinarith
  unfold paymentReadTol
  rw [min_eq_left hτ1, gGap_eq]
  unfold gGap
  have e : ypow k 19000 ≤ ypow k 1438 := ypow_anti hk (by norm_num)
  have e2 : ypow k 1438 = ypow k 36 * ypow k 1400 * ypow k 2 := by
    rw [← ypow_add' k (rfl : 36 + 1400 = 1436), ← ypow_add' k (rfl : 1436 + 2 = 1438)]
  have h2 : ypow k 2 ≤ 1 / 1000000 := by
    have e3 : ypow k 2 = ypow k 1 * ypow k 1 := ypow_add' k rfl
    have h1 := ypow_one_le hk
    have h0 := ypow_pos hk 1
    rw [e3]; nlinarith
  have h36 := ypow_pos hk 36
  have h1400 := ypow_pos hk 1400
  have hp : 0 < ypow k 36 * ypow k 1400 := mul_pos h36 h1400
  calc 3 * ypow k 19000 ≤ 3 * (ypow k 36 * ypow k 1400 * ypow k 2) := by
        have := e.trans e2.le; linarith
    _ ≤ ypow k 36 * ypow k 1400 * (1 / 400) := by nlinarith
    _ = ypow k 36 * (ypow k 1400 / 40) / 10 := by ring
    _ ≤ τ * paymentRefTailFrac h r B / 10 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hτ hb (by positivity) (h36.le.trans hτ)

end ReadTol

end LeanCubic.UpperBound.OracleEncBotAuditV2

/-! ## Part 2: The two layouts with the private-price error -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

/-- The optimal private fit of class `c` on the normalized entrance table (Appendix D), over the
heavy private incidences at the cutoff `D_j` of the call's level (`d_H` at the last scale). -/
noncomputable def fitL {n K k : ℕ} (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (c : Fin inp.numCls) :
    OptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp c) (levelCutoff K inp.j)
      (OracleDensePrelim.normTable inp sv) :=
  chooseOptimalPrivateFit _ _ _ _

/-- **The two completed layouts, with the working-slot values** (Section F.2 at `E = ∅`). The
fields of `EncTwoLayouts` keep their meaning, and `sv i` records `σ_i(W)`, from which the
private-price error of Appendix D is computed. -/
structure EncTwoLayoutsV2 (n K k : ℕ) extends EncTwoLayouts n K k where
  /-- The working-slot values `σ_i(W)`. -/
  sv : Fin k → ℝ

/-- The kind of the row whose mark ends the anchor: a signed shortfall attainer, a calibration
attainer (Lemma C.3), or a private-price attainer (Appendix D). -/
inductive AttKind
  | signed
  | calib
  | price

namespace EncTwoLayoutsV2

variable {n K k : ℕ} (L : EncTwoLayoutsV2 n K k) (inp : EnclosedLevelInput n K k)

/-- The private-price error `b_i = b_{cls i} σ_i(W)` of row `i` (Appendix D). -/
noncomputable def b_err (i : Fin k) : ℝ := (fitL inp L.sv (inp.cls i)).b * L.sv i

/-- What row `i` is owed: `max(D_i, b_i, p_i)`. -/
noncomputable def dem (i : Fin k) : ℝ := max (L.D_err i) (max (L.b_err inp i) (L.p i))

/-- Targets of the first anchor marks: `2 K_tax max(D_i, b_i, p_i)`. -/
noncomputable def τ1 (i : Fin k) : ℝ := 2 * L.mode.Ktax k * L.dem inp i

/-- **Precondition of the decision table.** -/
structure Valid (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    Prop where
  ord_zero : ∀ a (hk : 1 ≤ k), L.ord a ⟨0, hk⟩ = inp.depot
  shell_part : ∀ a (hk : 1 ≤ k), IsConsecutiveShellPartition hk (L.T a) (L.shG a)
  src_phys : ∀ a, Lay.Phys inp.W_slot.toSet (L.srcLay inp.depot a)
  src_score : ∀ a i t, (i, t) ∈ inp.G.edges →
    L.A_open a i t = inp.score V (L.srcLay inp.depot a).grantsOf i t
  wit_phys : ∀ w, L.IsWit w → Lay.Phys inp.W_slot.toSet (L.witLay inp.depot w)
  wit_score : ∀ w, L.IsWit w → ∀ i t, (i, t) ∈ inp.G.edges →
    L.A_open w.dst i t = inp.score V (L.witLay inp.depot w).grantsOf i t
  wit_sub : ∀ w, L.IsWit w → w.X.toSet ⊆ w.hostX.toSet ∧ w.Y.toSet ⊆ w.hostY.toSet
  /-- The reference buyer values the two arms of every witness equally. -/
  wit_ref : ∀ a, inp.mval V inp.r_ref (L.wit a).X.toSet = inp.mval V inp.r_ref (L.wit a).Y.toSet
  M_perfect : ∀ a, inp.G.IsPerfectMatching (L.M_open a)
  /-- The recorded working-slot values. -/
  sv_eq : ∀ i, L.sv i = inp.mval V i inp.W_slot.toSet
  /-- The demand and the private-price error cover the open shortfall of both layouts. -/
  D_ge : ∀ a i, inp.G.rowShortfall (L.A_open a) (L.M_open a) i ≤ L.D_err i + L.b_err inp i
  c_eq : ∀ i, L.cVal i = inp.mval V i (slotListSet L.cSlots)
  c_ref : ∀ C, L.C_opt = some C → 0 < L.cVal inp.r_ref
  /-- The shares of the anchor host and of the shell grants. -/
  Fsh_ge : ypow k 16000 ≤ L.Fsh
  anchor_share : L.Fsh * inp.mval V inp.r_ref inp.W_slot.toSet ≤
    inp.mval V inp.r_ref L.anchorHost.toSet
  shell_share : ∀ a (s : Fin k), 1 ≤ s.val →
    L.Fsh / k * inp.mval V inp.r_ref inp.W_slot.toSet ≤ inp.mval V inp.r_ref (L.shG a s).toSet
  /-- The demands passed the excessive-discrepancy test (Section F.5, "Funding the discrepancy"). -/
  dem_fit : ∀ i, 2 * L.mode.Ktax k * max (L.D_err i) (max (L.b_err inp i) (L.p i)) ≤
    L.Fsh / (200 * k) * inp.mval V i inp.W_slot.toSet
  /-- Whole slots are interchangeable with the home backups up to `5 e₀` (Section F.2). -/
  anchor_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i L.anchorHost.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
      5 * L.mode.e0_bound k * L.cVal i
  T_bk : ∀ a i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i (L.T a).toSet - inp.mval V i (L.homeBk t 1).toSet| ≤
      5 * L.mode.e0_bound k * L.cVal i
  /-- The witness of a funded shortfall demand retains the fraction `P_wit⁻¹` of it. -/
  wit_cover : ∀ a, max (L.b_err inp a) (L.p a) < L.D_err a →
    L.mode.t_trig k * L.cVal a ≤ 2 * L.D_err a →
    L.D_err a ≤ P_wit k * |EncTwoLayouts.zOf V inp (L.wit a) a|
  /-- A nontrivial witness has hosts interchangeable with the home backups. -/
  wit_bk : ∀ a, max (L.b_err inp a) (L.p a) < L.D_err a →
    (∀ i, EncTwoLayouts.zOf V inp (L.wit a) i = 0) ∨
    ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
      |inp.mval V i (L.wit a).hostX.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          5 * L.mode.e0_bound k * L.cVal i ∧
        |inp.mval V i (L.wit a).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          5 * L.mode.e0_bound k * L.cVal i
  zVal_eq : ∀ Z a, L.cal_opt = some (Z, a) → ∀ i, L.zVal i = inp.mval V i Z.toSet
  /-- A failed calibration (Lemma C.3) on a prefix `Z` whole at the depot of `wit0`. -/
  cal_fail : L.calPassed = false → ∃ Z a C, L.cal_opt = some (Z, a) ∧ L.C_opt = some C ∧
    (Z, inp.depot) ∈ L.wit0.core ∧ inp.mval V a Z.toSet = L.cVal a ∧ (∀ i, 0 < L.cVal i) ∧
    ∃ w, 2 * L.cVal w < inp.mval V w Z.toSet
  /-- The calibrated exit pays within a quarter of the budget. -/
  calibrated : ∀ C, L.C_opt = some C → (∀ i, 0 < L.cVal i) → L.calPassed = true →
    (∀ i, L.D_err i ≤ 100 * L.mode.t_trig k * L.cVal i) →
    (∀ i, L.b_err inp i ≤ 100 * L.mode.t_trig k * L.cVal i) →
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) L.runCalibrated

end EncTwoLayoutsV2

end LeanCubic.UpperBound.OracleEncBotAuditV2

/-! ## Part 3: Payments with narrowed readings, and the private-price stage -/

namespace LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (I : EncFineDecisionInput n K k)

/-- After a failed reading of a payment, find the slot of the discrepant piece with the largest
gap (`TK.bestDiscrepantSlot`) and measure that slot alone on the saved account. -/
noncomputable def narrowDiscV2 (G' : Fin k → CakeSlot) (piece : List CakeSlot) (i₁ i₂ : Fin k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (bestDiscrepantSlot (inp.reader i₁) (inp.reader i₂) (I.B i₁) (I.B i₂) piece).map fun res =>
    .earlyDivision (I.savedAcct inp G' (I.pieceHeld [res.1])) (.measured i₁ i₂)

/-- A payment from the pool `R ⊔ C` (Lemma A.3) with subsidies `p`, slack `hh` and reading
tolerance `τ'`. A verified payment returns `onVer grants tail readings`, and a failed reading is
narrowed to one slot. -/
noncomputable def payV2 (hk : 0 < k) (G' : Fin k → CakeSlot) (p : Fin k → ℝ) (hh τ' : ℝ)
    (onVer : (Fin k → List CakeSlot) → CakeSlot → (Fin k → Fin k → ℝ) → EnclosedLevelOutcome k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (payClosedComparisonsSlot hk inp.reader (I.payPool).1 (I.payPool).2 I.B
      (max (I.RVal I.u) (I.cVal I.u)) inp.G p I.u (Equiv.refl _) hh τ').bind fun out =>
    match out with
    | .verified grs tail ogv _ => .pure (onVer grs tail ogv)
    | .discrepant piece _ i₁ i₂ => I.narrowDiscV2 inp G' piece i₁ i₂

/-- Pay for the low readers `S` of `j` after installing the exchange with owners `own`. -/
noncomputable def exchPayV2 (g : ℝ) (hk : 0 < k) (G' : Fin k → CakeSlot) (j : Fin k)
    (S : Finset (Fin k)) (own : Fin k ⊕ Fin 4 → Fin k) (Aabs : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (p : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  I.payV2 inp hk G' p (g / (10 * (k : ℝ)) / k) (u_cont_tol TK.T_trial K k inp.j)
    fun grs tail ogv =>
      .continued (I.npLay own G' ++ payLay grs tail).grantsOf tail
        (inp.G.filterEdges fun e => ¬ (e.2 = j ∧ e.1 ∈ S)) M (fun a b => Aabs a b + ogv a b)

/-- Pay for the edges outside the disconnected surviving graph `Gs` and divide. -/
noncomputable def graphPayV2 (hk : 0 < k) (G' : Fin k → CakeSlot)
    (Gs : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (hh : ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  I.payV2 inp hk G' p hh (a_tol TK.A_trial k inp.j / k) fun grs tail _ =>
    .earlyDivision (acctOf (I.npLay I.hosts.own₀ G' ++ payLay grs tail) Gs M) .graph

/-- The signed exchange at `j, l` in orientation `y'`, paying for the low readers `S`. -/
noncomputable def exchBranchV2 (g : ℝ) (hk : 0 < k) (hMne : inp.G.perfectMatchings.Nonempty)
    (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) (j l : Fin k) (y' : Fin k → ℝ)
    (S : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  I.exchPayV2 inp g hk G' j S (I.exchOwn j l y') (I.exchAbs shNew (I.exchOwn j l y'))
    (optM inp.G hMne (I.normTbl (I.exchAbs shNew (I.exchOwn j l y'))))
    (inp.G.minSubsidy (raisedTable (I.normTbl (I.exchAbs shNew (I.exchOwn j l y')))
      (S.image fun s => (s, j)) (g / (10 * (k : ℝ))))
      (optM inp.G hMne (I.normTbl (I.exchAbs shNew (I.exchOwn j l y')))))

open Classical in
/-- Pay for the pruned edges of baseline forcing loss at least `ζ = g/(100k²)` and divide. -/
noncomputable def graphBranchV2 (g : ℝ) (hk : 0 < k) (hMne : inp.G.perfectMatchings.Nonempty)
    (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  I.graphPayV2 inp hk G'
    (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew)) (g / (100 * (k : ℝ) ^ 2)))
    (optM inp.G hMne (I.normTbl (I.A₂ shNew)))
    (inp.G.minSubsidy (raisedTable (I.normTbl (I.A₂ shNew))
      (inp.G.edges.filter fun e => inp.G.HasForcingLossAtLeast hMne (I.normTbl (I.A₂ shNew))
        (g / (100 * (k : ℝ) ^ 2)) e.1 e.2) (g / (100 * (k : ℝ) ^ 2)))
      (optM inp.G hMne (I.normTbl (I.A₂ shNew))))
    (g / (100 * (k : ℝ) ^ 2) / k)

open Classical in
/-- **The exchange stage** with signal range `g` and narrowed readings. -/
noncomputable def exchStageV2 (g : ℝ) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    if hMne : inp.G.perfectMatchings.Nonempty then
      if (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew))
          (g / (100 * (k : ℝ) ^ 2))).toSimpleGraph.Connected then
        if hex : ∃ (jl : Fin k × Fin k) (y' : Fin k → ℝ) (S : Finset (Fin k)),
            ExchChoiceP inp.G hMne (I.normTbl (I.A₂ shNew)) g I.ySig jl.1 jl.2 y' S then
          I.exchBranchV2 inp g hk hMne G' shNew (Classical.choose hex).1
            (Classical.choose hex).2 (Classical.choose (Classical.choose_spec hex))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))
        else .pure (.completed (I.npLay I.hosts.own₀ G').grantsOf I.M₁)
      else I.graphBranchV2 inp g hk hMne G' shNew
    else .pure (.completed (I.npLay I.hosts.own₀ G').grantsOf I.M₁)
  else .pure (.completed I.layout₀.grantsOf I.M₁)

/-- A batch of Lemma D.1: heavy private incidences of the rows `H` at the cutoff `d`, of
reciprocal-degree weight above `1/8`, each with forcing loss at least `g` on the table `T`. -/
def PriceBatch (G : BipOpenGraph (Fin k) (Fin k)) (hMne : G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (H : Finset (Fin k)) (d : ℕ) (g : ℝ)
    (D : Finset (Fin k × Fin k)) : Prop :=
  D ⊆ G.heavyPrivateEdges H d ∧ (1 : ℝ) / 8 < ∑ e ∈ D, G.edgeWeight e ∧
    ∀ e ∈ D, G.HasForcingLossAtLeast hMne T g e.1 e.2

open Classical in
/-- Pay for a private-price batch `D` and delete it. -/
noncomputable def pricePayV2 (hk : 0 < k) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ)
    (D : Finset (Fin k × Fin k)) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (hh : ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  I.payV2 inp hk G' p hh (u_cont_tol TK.T_trial K k inp.j) fun grs tail ogv =>
    .continued (I.npLay I.hosts.own₀ G' ++ payLay grs tail).grantsOf tail
      (inp.G.filterEdges fun e => e ∉ D) M (fun a b => I.A₂ shNew a b + ogv a b)

open Classical in
/-- **The funded private-price attainer** (Section F.5). On the post-withdrawal table `T`, choose
a batch of Lemma D.1 in the class `c` of the attaining row with forcing loss `g = b_u / B_u`, and
pay it from the pool with the minimum subsidies of the raised table (Section A.1). -/
noncomputable def priceStageV2 (c : Fin inp.numCls) (g : ℝ) (G' : Fin k → CakeSlot)
    (shNew : Fin k → Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    if hMne : inp.G.perfectMatchings.Nonempty then
      if hD : ∃ D, PriceBatch inp.G hMne (I.normTbl (I.A₂ shNew))
          (OracleDenseStockPrelim.clsSet inp c) (levelCutoff K inp.j) g D then
        I.pricePayV2 inp hk G' shNew (Classical.choose hD)
          (optM inp.G hMne (I.normTbl (I.A₂ shNew)))
          (inp.G.minSubsidy (raisedTable (I.normTbl (I.A₂ shNew)) (Classical.choose hD) g)
            (optM inp.G hMne (I.normTbl (I.A₂ shNew)))) (g / k)
      else .pure OracleEncBotAudit.dummyOut
    else .pure OracleEncBotAudit.dummyOut
  else .pure OracleEncBotAudit.dummyOut

end LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

/-! ## Part 4: The protocol -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

section Protocol

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k) (inp : EnclosedLevelInput n K k)

open Classical in
/-- The funded signed exchange: read the home backups and the two hosts, and run the exchange
stage with signal range `g = t N^{-6}`. -/
noncomputable def exchRead (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal shNew : Fin k → Fin k → ℝ) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  (readAud inp (fun t => L.homeBk t 0) id).bind fun b1 =>
  (readAud inp (fun t => L.homeBk t 0) (fun _ => inp.depot)).bind fun b2 =>
  (readAll inp w.hostX).bind fun hxf =>
  (readAll inp w.hostY).bind fun hyf =>
  (L.passIn inp.depot w R u RVal shVal
      (fun a t => if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))
      (fun a => hxf (inp.reader a) - xf (inp.reader a)) (fun a => xf (inp.reader a))
      (fun a => hyf (inp.reader a) - yf (inp.reader a)) (fun a => yf (inp.reader a))).exchStageV2
    inp (L.mode.gV2 k) G' shNew

open Classical in
/-- **After a successful boundary shift**: read the old and the shifted shell grants, resolve null
rows, test the reserve share, and pay a funded attainer or call the calibrated exit. A signed
attainer pays the exchange, a calibration attainer the failed-calibration exit of Lemma C.3, and a
private-price attainer a batch of Lemma D.1. -/
noncomputable def passStage (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (kind : AttKind) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  (readAud inp (L.shG w.dst) (L.ord w.dst)).bind fun of =>
  (readAud inp G' (L.ord w.dst)).bind fun nf =>
  if ∃ a, RVal a + L.cVal a = 0 then
    .pure (.earlyDivision ((L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
      (fun _ _ => 0) 0 0 0 0).savedAcct inp G'
      ((L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
        (fun _ _ => 0) 0 0 0 0).poolHeld 0 0)) .null)
  else if hsh : ∃ a b, L.mode.ω k ≤
      |L.cVal a / (RVal a + L.cVal a) - L.cVal b / (RVal b + L.cVal b)| then
    .pure (.earlyDivision ((L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
      (fun _ _ => 0) 0 0 0 0).savedAcct inp G'
      ((L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
        (fun _ _ => 0) 0 0 0 0).poolHeld 0 1))
      (.measured (Classical.choose hsh) (Classical.choose (Classical.choose_spec hsh))))
  else if L.mode.Ktax k * L.mode.t_trig k * L.cVal u ≤ RVal u then
    match kind with
    | .signed =>
        L.exchRead inp w R u RVal (fun a s => of s (inp.reader a)) (fun a s => nf s (inp.reader a))
          xf yf G'
    | .calib => L.c3Stage inp (L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
        (fun _ _ => 0) 0 0 0 0) G'
    | .price => (L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
        (fun _ _ => 0) 0 0 0 0).priceStageV2 inp (inp.cls u) (L.b_err inp u / (RVal u + L.cVal u))
          G' (fun a s => nf s (inp.reader a))
  else L.runCalibrated

open Classical in
/-- **The anchor is marked**: read it, check the shell room in the attaining row, and shift the
shell boundaries of the destination layout (Lemma C.4). -/
noncomputable def afterMark (hk : 1 ≤ k) (w : EncWitness k) (xR : ℝ) (u : Fin k) (kind : AttKind)
    (xf yf : Fin n → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (readAll inp (L.anchorHost.prefixAt xR)).bind fun rf =>
  (readRow (inp.reader u) (L.shG w.dst)).bind fun sf =>
  if hs : ∃ s : Fin k, 1 ≤ s.val ∧ sf s < 25 * rf (inp.reader u) then
    .pure (.discrepancy (L.shG w.dst (Classical.choose hs)) u inp.r_ref)
  else if hP : IsConsecutiveShellPartition hk (L.T w.dst) (L.shG w.dst) then
    (withdrawAnchorMemo hk (bankOf inp) inp.G (L.ord w.dst) (L.T w.dst) (L.shG w.dst) hP u
        (fun i => rf (inp.reader i)) L.cVal (L.mode.θ k)).bind fun res =>
      match res with
      | .failed _ Q _ _ =>
          (readAll inp Q).map fun qf =>
            L.a2Outcome inp (oth w.dst) (L.anchorHost.prefixAt xR) Q (fun i => rf (inp.reader i))
              (fun i => qf (inp.reader i))
      | .passed G' =>
          L.passStage inp w (L.anchorHost.prefixAt xR) u (fun i => rf (inp.reader i)) kind xf yf G'
  else .pure dummyOut

open Classical in
/-- **Marking the anchor (Section F.5, (F.2))**, after reading the working slot (`wf`) and the
anchor host (`af`) in every row. -/
noncomputable def markStage (hk : 1 ≤ k) (wf af : Fin n → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  if h1 : ∃ i, af (inp.reader i) < L.τ1 inp i then
    .pure (.discrepancy L.anchorHost (Classical.choose h1) inp.r_ref)
  else (cutMarks inp L.anchorHost (L.τ1 inp)).bind fun x =>
    if max (L.b_err inp (argmaxFin hk x)) (L.p (argmaxFin hk x)) < L.D_err (argmaxFin hk x) then
      (readAll inp (L.wit (argmaxFin hk x)).X).bind fun xf =>
      (readAll inp (L.wit (argmaxFin hk x)).Y).bind fun yf =>
      if h2 : ∃ i, L.Fsh / (200 * k) * wf (inp.reader i) <
          L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| then
        .pure (zDisc inp (L.wit (argmaxFin hk x)) wf xf yf (Classical.choose h2))
      else if h3 : ∃ i, af (inp.reader i) <
          L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| then
        .pure (.discrepancy L.anchorHost (Classical.choose h3) inp.r_ref)
      else (cutMarks inp L.anchorHost
          (fun i => L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)|)).bind fun y =>
        if y (argmaxFin hk y) ≤ x (argmaxFin hk x) then
          L.afterMark inp hk (L.wit (argmaxFin hk x)) (x (argmaxFin hk x)) (argmaxFin hk x)
            .signed xf yf
        else
          L.afterMark inp hk (L.wit (argmaxFin hk x)) (y (argmaxFin hk y)) (argmaxFin hk y)
            .signed xf yf
    else if L.b_err inp (argmaxFin hk x) ≤ L.p (argmaxFin hk x) then
      L.afterMark inp hk L.wit0 (x (argmaxFin hk x)) (argmaxFin hk x) .calib wf wf
    else L.afterMark inp hk L.wit0 (x (argmaxFin hk x)) (argmaxFin hk x) .price wf wf

end EncTwoLayoutsV2

open Classical in
/-- **The `E = ∅` decision table of an enclosed last-scale call (Lemma C.5, Section F.5), on two
layouts, with private-price attainers.** -/
noncomputable def runEncBotAuditV2 (inp : EnclosedLevelInput n K k) (L : EncTwoLayoutsV2 n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if ∀ i, L.dem inp i ≤ 0 then L.zeroBranch inp
  else if hk : 1 ≤ k then
    (readAll inp inp.W_slot).bind fun wf =>
    (readAll inp L.anchorHost).bind fun af =>
    L.markStage inp hk wf af
  else .pure dummyOut

end Protocol

end LeanCubic.UpperBound.OracleEncBotAuditV2

/-! ## Part 5: The payments with narrowed readings

The lemmas of `OracleEncBotAudit` for the payments after a successful withdrawal, proved again for
payments whose failed readings are narrowed to one slot (`narrowDiscV2`), with the constants
`g = t N^{-6}` and `5 e₀`. The hypotheses of a payment (`PayHypV2`) do not mention the exchange
hosts, so the graph branch and the private-price stage use them without readings of the hosts. -/

namespace LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

variable {n K k : ℕ} (I : EncFineDecisionInput n K k)

/-- Common hypotheses of a payment after a successful withdrawal. -/
structure PayHypV2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (j₀ : ℕ)
    (hk : 1 ≤ k) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) (m : EncAuditMode) :
    Prop where
  hinp : inp.Valid j₀ V
  hj : inp.j = GlobalComplexity.levelsH K + 1
  hP : I.PassValidAud V inp (m.κ k)
  hG' : IsConsecutiveShellPartition hk I.shell G'
  hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet
  hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ m.t₀ k * I.B a
  hBpos : ∀ a, 0 < I.B a

/-- Hypotheses of the exchange stage: a payment, and the readings of the hosts and backups with
the tolerance `5 e₀`. -/
structure ExchHypV2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (j₀ : ℕ)
    (hk : 1 ≤ k) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) (m : EncAuditMode) : Prop
    extends I.PayHypV2 V inp j₀ hk G' shNew m where
  hA : I.ArmValidAud V inp (m.κ k) (m.e5 k)

/-- **Measured division after a failed payment.** -/
lemma measured_of_pieceV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} {piece : List CakeSlot} (hpw : PW piece)
    (hsub : slotListSet piece ⊆ slotListSet ((I.payPool).1 :: (I.payPool).2))
    {i₁ i₂ : Fin k} {e : ℝ} (he : (N_prec k)⁻¹ ^ c_gap_trial ≤ e)
    (hgap : e ≤ |inp.mval V i₂ (slotListSet piece) / I.B i₂ -
      inp.mval V i₁ (slotListSet piece) / I.B i₁|) :
    (EnclosedLevelOutcome.earlyDivision (I.savedAcct inp G' (I.pieceHeld piece))
      (.measured i₁ i₂)).Sem C_w V inp := by
  have hPool := I.poolSlots_pw h.hP.phys h.hP.R_sub
  rw [payPool_set] at hsub
  obtain ⟨hpwH, hUH⟩ := I.phys_pieceHeld hpw hsub hPool
  have hstat : ∀ p ∈ I.pieceHeld piece, 0 ≤ Lay.statOf p ∧ Lay.statOf p ≤ 1 := by
    intro p hp
    simp only [pieceHeld, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨S, -, rfl⟩ | ⟨S, -, rfl⟩ <;> simp [Lay.statOf]
  obtain ⟨hvalid, heff⟩ := I.savedAcct_validAud h.hinp h.hj h.hP hk h.hG' h.hshNew h.hshort
    (I.pieceHeld piece) (I.pieceHeld_held piece) hstat hpwH hUH
  refine ⟨hvalid, fun a => by rw [heff]; exact h.hBpos a, ?_⟩
  have hmean : ∀ a, (I.savedAcct inp G' (I.pieceHeld piece)).effMean V inp a =
      inp.mval V a (slotListSet piece) / I.B a := by
    intro a
    unfold EnclosedAccount.effMean
    rw [heff]
    change wslotStatInt _ ((I.npLay I.hosts.own₀ G' ++ I.pieceHeld piece).heldOf fun _ => 0) / _ = _
    rw [I.statInt_pieceHeld _ _ _ hpw]
    rfl
  rw [hmean, hmean, abs_sub_comm]
  exact he.trans hgap

/-- **A narrowed failed reading is a measured division.** If a piece of at most three slots
separates two rows by `e ≥ 3 N^{-19000}`, its slot with the largest gap still separates them by
the measured gap, and measuring that slot alone costs at most six queries. -/
lemma narrowDisc_specV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} {piece : List CakeSlot} (hpw : PW piece)
    (hsub : slotListSet piece ⊆ slotListSet ((I.payPool).1 :: (I.payPool).2))
    (hlen : piece.length ≤ 3) {i₁ i₂ : Fin k} {e : ℝ}
    (he : 3 * (N_prec k)⁻¹ ^ c_gap_trial ≤ e)
    (hgap : e ≤ |inp.mval V i₂ (slotListSet piece) / I.B i₂ -
      inp.mval V i₁ (slotListSet piece) / I.B i₁|) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) 6 (I.narrowDiscV2 inp G' piece i₁ i₂) := by
  have hfl : 0 < (N_prec k)⁻¹ ^ c_gap_trial := by
    rw [OracleDenseAuditF5.gGap_eq]; unfold OracleDenseAuditF5.gGap
    exact OracleDenseAuditF5.ypow_pos hk _
  have hne : piece ≠ [] := by
    rintro rfl
    simp only [slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty, zero_div,
      sub_zero, abs_zero] at hgap
    linarith
  have hs : ∀ i, inp.mval V i (slotListSet piece) =
      (piece.map fun S => (V (inp.reader i)).val S.toSet).sum :=
    fun i => val_slotListSet_of_pw _ hpw
  unfold narrowDiscV2
  refine ((bestDiscrepantSlot_spec V (inp.reader i₁) (inp.reader i₂) (I.B i₁) (I.B i₂) piece
    hne).map fun res ⟨hmem, hv1, hv2, hle⟩ => ?_).mono_budget (by omega)
  rw [hs, hs] at hgap
  have h3 : (piece.length : ℝ) * |res.2.2 / I.B i₂ - res.2.1 / I.B i₁| ≤
      3 * |res.2.2 / I.B i₂ - res.2.1 / I.B i₁| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (abs_nonneg _)
  have hgS : (N_prec k)⁻¹ ^ c_gap_trial ≤ |inp.mval V i₂ (slotListSet [res.1]) / I.B i₂ -
      inp.mval V i₁ (slotListSet [res.1]) / I.B i₁| := by
    rw [slotListSet_singleton]
    unfold EnclosedLevelInput.mval
    rw [← hv1, ← hv2]
    linarith
  have hsubS : slotListSet [res.1] ⊆ slotListSet ((I.payPool).1 :: (I.payPool).2) := by
    rw [slotListSet_singleton]
    exact (subset_slotListSet_of_mem hmem).trans hsub
  exact I.measured_of_pieceV2 h (pw_singleton _) hsubS le_rfl hgS

lemma hτ_factsV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m) :
    gamma_margin K inp.j ≤ 30 ∧
    I.B I.u ≤ 2 * max (I.RVal I.u) (I.cVal I.u) ∧ 0 < max (I.RVal I.u) (I.cVal I.u) := by
  have hBu := h.hBpos I.u
  have hRu0 := I.RVal_nonnegAud h.hP I.u
  have hcu0 := I.cVal_nonnegAud h.hP I.u
  refine ⟨gamma_le_thirty ?_, ?_, ?_⟩
  · rw [h.hj]
    have : GlobalComplexity.levelsH K = H_levels K := rfl
    omega
  · unfold B; linarith [le_max_left (I.RVal I.u) (I.cVal I.u), le_max_right (I.RVal I.u) (I.cVal I.u)]
  · unfold B at hBu
    rcases le_total (I.RVal I.u) (I.cVal I.u) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith

/-- The query count of a pool payment. -/
noncomputable def payQ (inp : EnclosedLevelInput n K k) : ℕ :=
  1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
    ∑ l, ((inp.G.readers l).image inp.reader).card

/-- **A pool payment with narrowed readings.** If the subsidies `p` support the table `A` in pool
units, the designated incidences have slack `hh`, and the reading tolerance is above three times
the measured gap, then a failed reading gives a measured division, and every verified payment
gives an outcome satisfying `Sem` as soon as `hver` says so. -/
lemma payV2_spec {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    {A : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {p : Fin k → ℝ}
    {designated : Finset (Fin k × Fin k)} {hh τ' : ℝ}
    (hMperf : inp.G.IsPerfectMatching M)
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => A i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4) (hdesig_sub : designated ⊆ inp.G.edges)
    (hslack : ∀ i l, (i, l) ∈ designated →
      hh ≤ BipOpenGraph.supportSlack (fun i' l' => A i' l' / I.B i') M p i l)
    (hh_pos : 0 < hh) (hτ'_pos : 0 < τ')
    (hfloor : 3 * (N_prec k)⁻¹ ^ c_gap_trial ≤
      paymentReadTol τ' (paymentRefTailFrac hh (max (I.RVal I.u) (I.cVal I.u)) (I.B I.u)))
    {onVer : (Fin k → List CakeSlot) → CakeSlot → (Fin k → Fin k → ℝ) → EnclosedLevelOutcome k}
    (hver : ∀ (grs : Fin k → List CakeSlot) (tail : CakeSlot) (ogv : Fin k → Fin k → ℝ),
      (∀ l, PW (grs l)) →
      Pairwise (fun l₁ l₂ : Fin k => Disjoint (slotListSet (grs l₁)) (slotListSet (grs l₂))) →
      (∀ l, Disjoint (slotListSet (grs l)) tail.toSet) →
      (⋃ l, slotListSet (grs l)) ∪ tail.toSet = slotListSet ((I.payPool).1 :: (I.payPool).2) →
      (∀ i l, (i, l) ∈ inp.G.edges → ogv i l = (V (inp.reader i)).val (slotListSet (grs l))) →
      (∀ i, 0 < (V (inp.reader i)).val tail.toSet) →
      (∀ i l, (i, l) ∈ inp.G.edges →
        (A i l + (V (inp.reader i)).val (slotListSet (grs l))) -
          (A i (M i) + (V (inp.reader i)).val (slotListSet (grs (M i)))) ≤
          τ' * (V (inp.reader i)).val tail.toSet) →
      (∀ i l, (i, l) ∈ designated →
        30 * (V (inp.reader i)).val tail.toSet <
          (A i (M i) + (V (inp.reader i)).val (slotListSet (grs (M i)))) -
            (A i l + (V (inp.reader i)).val (slotListSet (grs l)))) →
      (onVer grs tail ogv).Sem C_w V inp) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp) (I.payQ inp + 6)
      (I.payV2 inp hk0 G' p hh τ' onVer) := by
  classical
  unfold payV2 payQ
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨-, hrB, hrun_pos⟩ := I.hτ_factsV2 h
  have hpool_pw := I.payPool_pw h.hP.phys h.hP.R_sub
  have hbankVal : ∀ i, I.B i =
      (V (inp.reader i)).val (slotListSet ((I.payPool).1 :: (I.payPool).2)) :=
    fun i => I.B_eqAud h.hP i
  obtain ⟨-, -, hpay⟩ := OracleLastStep2c.payClosedComparisonsSlot_spec_len V hk0 hcard
    inp.reader I.u (I.payPool).1 (I.payPool).2 hpool_pw I.B (max (I.RVal I.u) (I.cVal I.u))
    hbankVal h.hBpos (I.runRef_eqAud h.hP) hrun_pos inp.G A M p designated (Equiv.refl _)
    hMperf hsupp hp_sum hdesig_sub hslack hh_pos hτ'_pos
  refine hpay.bind (q₂ := 6) fun out hout => ?_
  cases out with
  | verified grs tail ogv tv =>
    obtain ⟨h1, -, h3, h4, h5, -, hogv, htpos, hsh, hld⟩ := hout
    exact RWTree.Spec.pure (hver grs tail ogv h1 h3 h4 h5 hogv htpos hsh hld)
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hpw, hsub, hpv, hgap, hlen⟩ := hout
    have hlen' : piece.length ≤ 3 := by have := I.payPool_other_len; omega
    rw [hpv, hpv] at hgap
    exact I.narrowDisc_specV2 h hpw hsub hlen' hfloor hgap

end LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput


/-! ## Part 6: The verified payments -/

namespace LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

variable {n K k : ℕ} (I : EncFineDecisionInput n K k)

/-- The layout of a verified payment with the hosts at home: the post-withdrawal layout, the
payment grants and the tail. -/
lemma pay_layout₀V2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m)
    {grs : Fin k → List CakeSlot} {tail : CakeSlot}
    (h1 : ∀ l, PW (grs l))
    (h3 : Pairwise fun l₁ l₂ : Fin k => Disjoint (slotListSet (grs l₁)) (slotListSet (grs l₂)))
    (h4 : ∀ l, Disjoint (slotListSet (grs l)) tail.toSet)
    (h5 : (⋃ l, slotListSet (grs l)) ∪ tail.toSet = slotListSet ((I.payPool).1 :: (I.payPool).2)) :
    Lay.Phys inp.W_slot.toSet (I.npLay I.hosts.own₀ G' ++ payLay grs tail) ∧
    (I.npLay I.hosts.own₀ G' ++ payLay grs tail).heldSlots = [tail] ∧
    ∀ a t, (a, t) ∈ inp.G.edges →
      inp.score V (I.npLay I.hosts.own₀ G' ++ payLay grs tail).grantsOf a t =
        I.A₂ shNew a t + inp.mval V a (slotListSet (grs t)) := by
  obtain ⟨hpw, hU⟩ := phys_payLay h1 h3 h4 h5
  rw [payPool_set] at hU
  have hL := I.phys_post h.hP.phys hk (h.hP.shell_part hk) h.hP.R_sub h.hG' I.hosts.own₀ _ hpw hU
  refine ⟨hL, ?_, fun a t hat => ?_⟩
  · rw [heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _), List.nil_append]
    unfold payLay Lay.heldSlots
    rw [List.filter_append, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro p hp
      simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨t', -, S, -, rfl⟩ := hp
      simp [Lay.isHeld]
  · rw [I.score_post₀Aud h.hP h.hshNew _ hL hat, segVal_payLay,
      ← val_slotListSet_of_pw _ (h1 t)]
    rfl

/-- The layout of a verified payment after installing the hosts with owners `own`. -/
lemma pay_layoutV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypV2 V inp j₀ hk G' shNew m) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d)
    {grs : Fin k → List CakeSlot} {tail : CakeSlot}
    (h1 : ∀ l, PW (grs l))
    (h3 : Pairwise fun l₁ l₂ : Fin k => Disjoint (slotListSet (grs l₁)) (slotListSet (grs l₂)))
    (h4 : ∀ l, Disjoint (slotListSet (grs l)) tail.toSet)
    (h5 : (⋃ l, slotListSet (grs l)) ∪ tail.toSet = slotListSet ((I.payPool).1 :: (I.payPool).2)) :
    Lay.Phys inp.W_slot.toSet (I.npLay own G' ++ payLay grs tail) ∧
    (I.npLay own G' ++ payLay grs tail).heldSlots = [tail] ∧
    ∀ a t, (a, t) ∈ inp.G.edges →
      inp.score V (I.npLay own G' ++ payLay grs tail).grantsOf a t =
        I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) +
          inp.mval V a (slotListSet (grs t)) := by
  obtain ⟨hpw, hU⟩ := phys_payLay h1 h3 h4 h5
  rw [payPool_set] at hU
  have hL := I.phys_post h.hP.phys hk (h.hP.shell_part hk) h.hP.R_sub h.hG' own _ hpw hU
  refine ⟨hL, ?_, fun a t hat => ?_⟩
  · rw [heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _), List.nil_append]
    unfold payLay Lay.heldSlots
    rw [List.filter_append, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro p hp
      simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨t', -, S, -, rfl⟩ := hp
      simp [Lay.isHeld]
  · rw [I.score_postAud h.hP h.hA h.hshNew own hown _ hL hat, segVal_payLay,
      ← val_slotListSet_of_pw _ (h1 t)]
    rfl

/-- **A verified payment that deletes its designated incidences continues the call.** The
payment deletes the incidences `D` (those failing `Pk`), keeps a perfect matching `M` off `D`,
guards every deleted incidence by the margin `30` against the tail, and is charged by the event
`hev`. -/
lemma cont_semV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    {G' : Fin k → CakeSlot} {own : Fin k ⊕ Fin 4 → Fin k} {Aabs : Fin k → Fin k → ℝ}
    {Pk : Fin k × Fin k → Prop} [DecidablePred Pk] {D : Finset (Fin k × Fin k)}
    (hγ : gamma_margin K inp.j ≤ 30) (hτ0 : 0 ≤ u_cont_tol TK.T_trial K k inp.j)
    (hDsub : D ⊆ inp.G.edges) (hDne : D.Nonempty) (hDout : ∀ e ∈ D, ¬ Pk e)
    (hPk : ∀ e ∈ inp.G.edges, ¬ Pk e → e ∈ D)
    {M : Fin k ≃ Fin k} (hMperf : inp.G.IsPerfectMatching M) (hMD : ∀ i, (i, M i) ∉ D)
    (hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      (inp.G.filterEdges Pk) inp.j)
    {grs : Fin k → List CakeSlot} {tail : CakeSlot} {ogv : Fin k → Fin k → ℝ}
    (hL : Lay.Phys inp.W_slot.toSet (I.npLay own G' ++ payLay grs tail))
    (hheld : (I.npLay own G' ++ payLay grs tail).heldSlots = [tail])
    (hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.score V (I.npLay own G' ++ payLay grs tail).grantsOf a b = Aabs a b + ogv a b)
    (hogv : ∀ i l, (i, l) ∈ inp.G.edges → ogv i l = (V (inp.reader i)).val (slotListSet (grs l)))
    (htpos : ∀ i, 0 < (V (inp.reader i)).val tail.toSet)
    (hsh : ∀ i l, (i, l) ∈ inp.G.edges →
      (Aabs i l + (V (inp.reader i)).val (slotListSet (grs l))) -
        (Aabs i (M i) + (V (inp.reader i)).val (slotListSet (grs (M i)))) ≤
        u_cont_tol TK.T_trial K k inp.j * (V (inp.reader i)).val tail.toSet)
    (hld : ∀ i l, (i, l) ∈ D →
      30 * (V (inp.reader i)).val tail.toSet <
        (Aabs i (M i) + (V (inp.reader i)).val (slotListSet (grs (M i)))) -
          (Aabs i l + (V (inp.reader i)).val (slotListSet (grs l)))) :
    (EnclosedLevelOutcome.continued (I.npLay own G' ++ payLay grs tail).grantsOf tail
      (inp.G.filterEdges Pk) M (fun a b => Aabs a b + ogv a b)).Sem C_w V inp := by
  classical
  have hG''sub : (inp.G.filterEdges Pk).edges ⊆ inp.G.edges := Finset.filter_subset _ _
  have hmemF : ∀ e, e ∈ (inp.G.filterEdges Pk).edges ↔ e ∈ inp.G.edges ∧ Pk e := by
    intro e; simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
  refine ⟨?_, fun a => htpos a, hG''sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Lay.slotCover hL
    rwa [hheld] at this
  · obtain ⟨e, he⟩ := hDne
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset hG''sub).mpr ⟨e, hDsub he, ?_⟩
    rw [hmemF]
    exact fun h' => hDout e he h'.2
  · intro i
    rw [hmemF]
    refine ⟨hMperf i, ?_⟩
    by_contra hn
    exact hMD i (hPk _ (hMperf i) hn)
  · intro a b hab
    exact (hscoreA a b (hG''sub hab)).symm
  · intro a
    refine OracleLastStep2.rowShortfall_le_of_forall _ M a
      (mul_nonneg hτ0 (htpos a).le) fun l hl => ?_
    have := hsh a l (hG''sub hl)
    rw [← hogv a l (hG''sub hl), ← hogv a (M a) (hMperf a)] at this
    unfold EnclosedLevelInput.mval
    linarith
  · intro a b hab hnot
    have hDab : (a, b) ∈ D := hPk _ hab fun hP => hnot ((hmemF _).mpr ⟨hab, hP⟩)
    have hlead := hld a b hDab
    rw [hscoreA a b hab, hscoreA a (M a) (hMperf a)]
    rw [← hogv a b hab, ← hogv a (M a) (hMperf a)] at hlead
    have htp := htpos a
    unfold EnclosedLevelInput.mval
    have : gamma_margin K inp.j * (V (inp.reader a)).val tail.toSet ≤
        30 * (V (inp.reader a)).val tail.toSet := mul_le_mul_of_nonneg_right hγ htp.le
    linarith
  · exact ⟨_, le_refl _, chain_single hG''sub hev⟩

/-- The exits of the payment for the low readers of `j` after installing the exchange. -/
lemma exch_cont_branchV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k) {j : Fin k}
    {S : Finset (Fin k)} {own : Fin k ⊕ Fin 4 → Fin k}
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) (Aabs : Fin k → Fin k → ℝ)
    (hAabs : ∀ a t, (a, t) ∈ inp.G.edges →
      Aabs a t = I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t))
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} (hMperf : inp.G.IsPerfectMatching M)
    (hMD : ∀ i, (i, M i) ∉ S.image fun s => (s, j))
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => Aabs i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4)
    (hslack : ∀ i l, (i, l) ∈ S.image (fun s => (s, j)) →
      m.gV2 k / (10 * (k : ℝ)) / k ≤ BipOpenGraph.supportSlack (fun i l => Aabs i l / I.B i) M p i l)
    (hSne : S.Nonempty) (hSsub : S ⊆ inp.G.readers j)
    (hdeg : 2 * (inp.G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤
      inp.G.titleDeg j) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp) (I.payQ inp + 6)
      (I.exchPayV2 inp (m.gV2 k) hk0 G' j S own Aabs M p) := by
  classical
  unfold exchPayV2
  obtain ⟨hγ, hrB, -⟩ := I.hτ_factsV2 h.toPayHypV2
  obtain ⟨hτc, hτc1⟩ := u_cont_ge h.hinp h.hj
  rw [xp_pow_eq] at hτc
  have hD : (S.image fun s => (s, j)) ⊆ inp.G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact inp.G.mem_readers.mp (hSsub hu)
  have hhpos : 0 < m.gV2 k / (10 * (k : ℝ)) / k := by
    have := m.gV2_pos hk; have : (0 : ℝ) < k := by exact_mod_cast hk0
    positivity
  have hfloor := OracleEncBotAuditV2.readTol_ge3 hk hτc hτc1
    ((m.ζ_div_ge2 hk).trans (m.ζ_le_hEx2 hk)) hrB (h.hBpos I.u)
  refine I.payV2_spec h.toPayHypV2 hk0 hMperf hsupp hp_sum hD hslack hhpos
    (lt_of_lt_of_le (yN_pos hk 36) hτc) hfloor ?_
  intro grs tail ogv h1 h3 h4 h5 hogv htpos hsh hld
  obtain ⟨hL, hheld, hscore⟩ := I.pay_layoutV2 h own hown h1 h3 h4 h5
  have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.score V (I.npLay own G' ++ payLay grs tail).grantsOf a b = Aabs a b + ogv a b := by
    intro a b hab
    rw [hscore a b hab, hogv a b hab, hAabs a b hab]
    rfl
  have hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      (inp.G.filterEdges fun e => ¬ (e.2 = j ∧ e.1 ∈ S)) inp.j := by
    rw [h.hj]
    have hS1 : 1 ≤ inp.G.titleDeg j := by
      obtain ⟨s, hs⟩ := hSne
      exact Finset.card_pos.mpr ⟨s, hSsub hs⟩
    refine PhaseLeafEvent.degreeHalving (inp.inPT j) ?_ ?_
    · rw [embedToPhase_titleDeg']; exact hS1
    · rw [embedToPhase_titleDeg', embedToPhase_titleDeg']; exact hdeg
  refine I.cont_semV2 hγ ((yN_pos hk 36).le.trans hτc) hD (hSne.image _) ?_ ?_ hMperf hMD hev hL
    hheld hscoreA hogv htpos hsh hld
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    exact fun h' => h' ⟨rfl, hs⟩
  · intro e _ he
    have he' : e.2 = j ∧ e.1 ∈ S := not_not.mp he
    exact Finset.mem_image.mpr ⟨e.1, he'.2, by rw [← he'.1]⟩

/-- The exits of the payment for the pruned edges when the surviving graph is disconnected. -/
lemma graph_branchV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    {Gs : BipOpenGraph (Fin k) (Fin k)} (hGs_sub : Gs.edges ⊆ inp.G.edges)
    (hGs_nc : ¬ Gs.toSimpleGraph.Connected) {D : Finset (Fin k × Fin k)}
    (hDsub : D ⊆ inp.G.edges) (hDout : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ Gs.edges → (a, b) ∈ D)
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} (hMperf : inp.G.IsPerfectMatching M)
    (hMs : Gs.IsPerfectMatching M) {hh : ℝ} (hhpos : 0 < hh) (hhge : ypow k 1400 ≤ hh)
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => I.A₂ shNew i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4)
    (hslack : ∀ i l, (i, l) ∈ D →
      hh ≤ BipOpenGraph.supportSlack (fun i l => I.A₂ shNew i l / I.B i) M p i l) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp) (I.payQ inp + 6)
      (I.graphPayV2 inp hk0 G' Gs M p hh) := by
  classical
  unfold graphPayV2
  obtain ⟨hγ, hrB, -⟩ := I.hτ_factsV2 h
  have hτg := a_tol_div_ge h.hinp h.hj
  rw [xp_pow_eq] at hτg
  have hτg1 := a_tol_div_le_one h.hinp
  have hx36 : ypow k 36 ≤ ypow k 22 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
  have hτpos : 0 < a_tol TK.A_trial k inp.j / k := lt_of_lt_of_le (yN_pos hk 22) hτg
  have hfloor := OracleEncBotAuditV2.readTol_ge3 hk (hx36.trans hτg) hτg1 hhge hrB (h.hBpos I.u)
  refine I.payV2_spec h hk0 hMperf hsupp hp_sum hDsub hslack hhpos hτpos hfloor ?_
  intro grs tail ogv h1 h3 h4 h5 hogv htpos hsh hld
  obtain ⟨hL, hheld, hscore⟩ := I.pay_layout₀V2 h h1 h3 h4 h5
  have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.score V (I.npLay I.hosts.own₀ G' ++ payLay grs tail).grantsOf a b =
        I.A₂ shNew a b + (V (inp.reader a)).val (slotListSet (grs b)) := by
    intro a b hab; rw [hscore a b hab]; rfl
  have hheldv : ∀ a, inp.mval V a (slotListSet
      (I.npLay I.hosts.own₀ G' ++ payLay grs tail).heldSlots) = (V (inp.reader a)).val tail.toSet := by
    intro a; rw [hheld, slotListSet_singleton]; rfl
  refine ⟨acctOf_valid V inp hk hL ?_ hGs_sub hMs ?_ ?_, ?_, hGs_nc ∘ fun hel => hel.1⟩
  · intro p hp hph
    rcases List.mem_append.mp hp with hp | hp
    · rw [I.npLay_owned _ _ p hp] at hph; exact absurd hph (by simp)
    · simp only [payLay, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_singleton] at hp
      rcases hp with ⟨t', -, S, -, rfl⟩ | rfl
      · simp [Lay.isHeld] at hph
      · simp [Lay.statOf]
  · intro a b hab hnot
    refine ⟨M a, hMs a, ?_⟩
    have hlead := hld a b (hDout a b hab hnot)
    rw [hscoreA a b hab, hscoreA a (M a) (hMperf a), hheldv]
    have htp := htpos a
    have : gamma_margin K inp.j * (V (inp.reader a)).val tail.toSet ≤
        30 * (V (inp.reader a)).val tail.toSet := mul_le_mul_of_nonneg_right hγ htp.le
    linarith
  · intro a
    rw [hheldv]
    refine OracleLastStep2.rowShortfall_le_of_forall _ M a
      (mul_nonneg hτpos.le (htpos a).le) fun l hl => ?_
    have := hsh a l (hGs_sub hl)
    rw [hscoreA a l (hGs_sub hl), hscoreA a (M a) (hMperf a)]
    linarith
  · intro a
    change 0 < wslotEffVal _ ((I.npLay I.hosts.own₀ G' ++ payLay grs tail).heldOf fun _ => 0)
    rw [wslotEffVal_heldOf_zero _ hL.pw]
    rw [hheld, slotListSet_singleton]
    exact htpos a

/-- **The installed exchange.** On an open edge, moving the two hosts to `j` and `l` changes the
pool-normalized table by the signed signal up to `8 e_back`. -/
lemma exch_errV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypV2 V inp j₀ hk G' shNew m) {j l : Fin k} (hjl : j ≠ l) {a t : Fin k}
    (hat : (a, t) ∈ inp.G.edges) :
    |(I.hostTbl (I.hosts.own₁ j l) a t - I.hostTbl I.hosts.own₀ a t) / I.B a -
      ((if t = j then I.z a / I.B a else 0) - (if t = l then I.z a / I.B a else 0))| ≤
      8 * m.e5 k := by
  classical
  set bkC : Fin k → Fin k → ℝ := fun a' t' =>
    if (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges then I.bkVal a' t'
    else I.r₁Val a' + I.xVal a' with hbkC
  have hcB : ∀ a', m.e5 k * I.cVal a' ≤ 8 * m.e5 k / 4 * I.B a' := by
    intro a'
    have := I.RVal_nonnegAud h.hP a'
    have := I.cVal_nonnegAud h.hP a'
    have := m.e5_pos hk
    unfold B; nlinarith
  have hint₁ : ∀ a' t', |I.r₁Val a' + I.xVal a' - bkC a' t'| ≤ 8 * m.e5 k / 4 * I.B a' := by
    intro a' t'
    by_cases hr : (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges
    · simp only [hbkC, hr, ite_true]
      exact (h.hA.host_bk a' t' hr).1.trans (hcB a')
    · simp only [hbkC, hr, ite_false, sub_self, abs_zero]
      have := h.hBpos a'; have := m.e5_pos hk; positivity
  have hint₂ : ∀ a' t', |I.r₂Val a' + I.yVal a' - bkC a' t'| ≤ 8 * m.e5 k / 4 * I.B a' := by
    intro a' t'
    by_cases hr : (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges
    · simp only [hbkC, hr, ite_true]
      have := (h.hA.host_bk a' t' hr).2
      have := hcB a'; have := I.cVal_nonnegAud h.hP a'; have := m.e5_pos hk
      linarith
    · simp only [hbkC, hr, ite_false]
      have hM := h.hA.host_bk a' (I.M₁ a') (Or.inl (h.hP.M₁_perfect a'))
      have h1 := abs_le.mp hM.1
      have h2 := abs_le.mp hM.2
      have hc := I.cVal_nonnegAud h.hP a'
      have hR := I.RVal_nonnegAud h.hP a'
      have := m.e5_pos hk
      rw [abs_le]
      unfold B
      constructor <;> nlinarith
  have herr := OracleLastStep2.exchangeHosts_err I.hosts (fun _ _ => 0) bkC I.r₁Val I.xVal I.r₂Val
    I.yVal I.B h.hBpos hint₁ hint₂ hjl a t
  -- recorded host tables agree with the cleaned ones at an open edge
  have hclean : ∀ own : Fin k ⊕ Fin 4 → Fin k,
      (∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) →
      I.hostTbl own a t = (OracleLastStep2.ownedLayout I.hosts.base I.hosts.piece own
        (fun _ _ => 0) (OracleLastStep2.exchPieceVal bkC I.r₁Val I.xVal I.r₂Val I.yVal)).tbl a t := by
    intro own hown
    change _ = 0 + _
    rw [zero_add, hostTbl_eq_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : own i = t := (Finset.mem_filter.mp hi).2
    rcases i with t' | i
    · change I.bkVal a t' = bkC a t'
      have hr : (a, t') ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges := by
        rcases hown t' with h' | h'
        · left; rw [← h', hi']; exact hat
        · right; rw [← h', hi']; exact hat
      simp only [hbkC, hr, ite_true]
    · rfl
  rw [hclean _ (I.own₁_home j l), hclean _ (I.own₀_home)]
  have hz : I.z a = I.yVal a - I.xVal a := rfl
  rw [hz]
  exact herr

/-- **The signed exchange branch.** -/
theorem exchBranch_specV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    (hMne : inp.G.perfectMatchings.Nonempty) {j l : Fin k} {y' : Fin k → ℝ} {S : Finset (Fin k)}
    (hch : ExchChoiceP inp.G hMne (I.normTbl (I.A₂ shNew)) (m.gV2 k) I.ySig j l y' S)
    (hzmax : ∀ a, |I.ySig a| ≤ m.κ k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (I.payQ inp + 6)
      (I.exchBranchV2 inp (m.gV2 k) hk0 hMne G' shNew j l y' S) := by
  classical
  obtain ⟨hy', hlj, hSne, hSsub, hdeg, hforce⟩ := hch
  have hjl_ne : j ≠ l := fun h' => hlj h'.symm
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hP.M₁_perfect
  have ht₀ := m.t₀_nonneg hk
  have hbase_short : ∀ a, inp.G.rowShortfall (I.normTbl (I.A₂ shNew)) I.M₁ a ≤ m.t₀ k :=
    fun a => OracleLastStep2.rowShortfall_div_le _ I.B I.M₁ ht₀ a (h.hBpos a) (h.hshort a)
  unfold exchBranchV2
  generalize hown_def : I.exchOwn j l y' = own
  have hown_home : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d := by
    rw [← hown_def]; exact I.exchOwn_home j l y'
  generalize hA'_def : I.normTbl (I.exchAbs shNew own) = A'
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (inp.G.exists_max_matching hMne A')
  have hMdef : optM inp.G hMne A' = Classical.choose (inp.G.exists_max_matching hMne A') := rfl
  rw [hMdef]
  generalize Classical.choose (inp.G.exists_max_matching hMne A') = M at hMmem hMopt ⊢
  -- the error matrix of the installation
  set E : Fin k → Fin k → ℝ := fun a t => A' a t - I.normTbl (I.A₂ shNew) a t -
    1 * ((if t = j then y' a else 0) - (if t = l then y' a else 0)) with hE_def
  have hE : ∀ a t, (a, t) ∈ inp.G.edges → |E a t| ≤ 8 * m.e5 k := by
    intro a t hat
    have hBa := h.hBpos a
    have hdiff : A' a t - I.normTbl (I.A₂ shNew) a t =
        (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) / I.B a := by
      rw [← hA'_def]; unfold normTbl exchAbs; field_simp; ring
    by_cases hyy : y' = I.ySig
    · have hown : own = I.hosts.own₁ j l := by
        rw [← hown_def]; unfold exchOwn; exact ite_eq_left_iff.mpr (fun h' => absurd hyy h')
      have herr := I.exch_errV2 h hjl_ne hat
      simp only [hE_def]
      rw [hdiff, hown, one_mul, hyy]
      exact herr
    · have hyneg : y' = -I.ySig := hy'.resolve_left hyy
      have hown : own = I.hosts.own₁ l j := by
        rw [← hown_def]; unfold exchOwn; exact ite_eq_right_iff.mpr (fun h' => absurd h' hyy)
      have herr := I.exch_errV2 h hlj hat
      simp only [hE_def]
      rw [hdiff, hown, one_mul, hyneg]
      have hrw : ((if t = j then (-I.ySig) a else 0) - (if t = l then (-I.ySig) a else 0)) =
          ((if t = l then I.z a / I.B a else 0) - (if t = j then I.z a / I.B a else 0)) := by
        split_ifs <;> simp only [Pi.neg_apply, ySig] <;> ring
      rw [hrw]; exact herr
  have hexch : LastScale.exchTable (I.normTbl (I.A₂ shNew)) y' 1 j l E = A' := by
    funext a t; simp only [LastScale.exchTable, hE_def]; ring
  have herrM : ∀ M₁ ∈ inp.G.perfectMatchings, ∀ M₂ ∈ inp.G.perfectMatchings,
      |BipOpenGraph.matchingScore E M₁ - BipOpenGraph.matchingScore E M₂| ≤
        2 * (k : ℝ) * (8 * m.e5 k) := by
    intro M₁ hM₁ M₂ hM₂
    have h1 := abs_matchingScore_le_edges E hE hM₁
    have h2 := abs_matchingScore_le_edges E hE hM₂
    calc _ ≤ |BipOpenGraph.matchingScore E M₁| + |BipOpenGraph.matchingScore E M₂| :=
          abs_sub _ _
      _ ≤ k * (8 * m.e5 k) + k * (8 * m.e5 k) := add_le_add h1 h2
      _ = 2 * (k : ℝ) * (8 * m.e5 k) := by ring
  have hε : 2 * (k : ℝ) * (8 * m.e5 k) ≤ m.gV2 k / (8 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have := m.e5_small hk
    nlinarith
  have hloss : ∀ u ∈ S, inp.G.HasForcingLossAtLeast hMne A' (m.gV2 k / (10 * k)) u j := by
    intro u hu
    have := hforce 1 (2 * (k : ℝ) * (8 * m.e5 k)) E (by norm_num) hε herrM u hu
    rwa [hexch] at this
  have hD : (S.image fun s => (s, j)) ⊆ inp.G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact inp.G.mem_readers.mp (hSsub hu)
  have hlossD : ∀ i l', (i, l') ∈ S.image (fun s => (s, j)) →
      inp.G.HasForcingLossAtLeast hMne A' (m.gV2 k / (10 * k)) i l' := by
    intro i l' hil
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hloss u hu
  have hshort' : ∀ a, inp.G.rowShortfall A' I.M₁ a ≤ m.t₀ k + 2 * m.κ k + 2 * (8 * m.e5 k) := by
    intro a
    have hEB := m.e5_pos hk
    have hκ := m.κ_pos hk
    refine OracleLastStep2.rowShortfall_le_of_forall _ I.M₁ a (by positivity) fun l' hl' => ?_
    have hb := (inp.G.sub_le_rowShortfall _ I.M₁ hl').trans (hbase_short a)
    have hA'eq : ∀ t, A' a t = I.normTbl (I.A₂ shNew) a t +
        ((if t = j then y' a else 0) - (if t = l then y' a else 0)) + E a t := by
      intro t; simp only [hE_def]; ring
    have hy1 := OracleLastStep2.ite_sub_ite_abs_le (y' a) hlj l'
    have hy2 := OracleLastStep2.ite_sub_ite_abs_le (y' a) hlj (I.M₁ a)
    have hya : |y' a| ≤ m.κ k := by
      rcases hy' with h' | h' <;> rw [h']
      · exact hzmax a
      · simp only [Pi.neg_apply, abs_neg]; exact hzmax a
    have he1 := hE a l' hl'
    have he2 := hE a (I.M₁ a) (h.hP.M₁_perfect a)
    rw [hA'eq, hA'eq]
    have := abs_le.mp hy1
    have := abs_le.mp hy2
    have := abs_le.mp he1
    have := abs_le.mp he2
    linarith
  have hEpos : 0 < m.gV2 k / (10 * (k : ℝ)) := by have := m.gV2_pos hk; positivity
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := inp.G.raisedTable_minSubsidy_properties hMne A'
    hM₀mem hMmem hMopt (by have := m.e5_pos hk; have := m.κ_pos hk; positivity) hshort'
    hEpos hD hlossD
  rw [hcard] at hslack hsum
  have hp_sum := hsum.trans (m.afford_exch2 hk)
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  have e : (fun i l => I.exchAbs shNew own i l / I.B i) = A' := hA'_def
  refine I.exch_cont_branchV2 h hk0 hown_home (I.exchAbs shNew own) (fun a t _ => rfl) hMperf hMD
    ?_ hp_sum ?_ hSne hSsub hdeg
  · rw [e]; exact hsupp
  · rw [e]; exact fun i l' hil => hslack i l' hil

/-- **The graph branch.** -/
theorem graphBranch_specV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.PayHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    (hMne : inp.G.perfectMatchings.Nonempty)
    (hnc : ¬ (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew))
      (m.gV2 k / (100 * (k : ℝ) ^ 2))).toSimpleGraph.Connected) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (I.payQ inp + 6)
      (I.graphBranchV2 inp (m.gV2 k) hk0 hMne G' shNew) := by
  classical
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hP.M₁_perfect
  have ht₀ := m.t₀_nonneg hk
  have hbase_short : ∀ a, inp.G.rowShortfall (I.normTbl (I.A₂ shNew)) I.M₁ a ≤ m.t₀ k :=
    fun a => OracleLastStep2.rowShortfall_div_le _ I.B I.M₁ ht₀ a (h.hBpos a) (h.hshort a)
  unfold graphBranchV2
  generalize hT_def : I.normTbl (I.A₂ shNew) = T at hbase_short hnc ⊢
  generalize hζ_def : m.gV2 k / (100 * (k : ℝ) ^ 2) = ζ at hnc ⊢
  have hζpos : 0 < ζ := by rw [← hζ_def]; have := m.gV2_pos hk; positivity
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (inp.G.exists_max_matching hMne T)
  have hMdef : optM inp.G hMne T = Classical.choose (inp.G.exists_max_matching hMne T) := rfl
  rw [hMdef]
  generalize Classical.choose (inp.G.exists_max_matching hMne T) = M at hMmem hMopt ⊢
  have hlossD : ∀ i l, (i, l) ∈ inp.G.edges.filter
      (fun e => inp.G.HasForcingLossAtLeast hMne T ζ e.1 e.2) →
      inp.G.HasForcingLossAtLeast hMne T ζ i l :=
    fun i l hil => (Finset.mem_filter.mp hil).2
  obtain ⟨-, -, hsupp, hslack, hsum, -⟩ := inp.G.raisedTable_minSubsidy_properties hMne T
    hM₀mem hMmem hMopt ht₀ hbase_short hζpos (Finset.filter_subset _ _) hlossD
  rw [hcard] at hslack hsum
  have hp_sum : ∑ l : Fin k, inp.G.minSubsidy (raisedTable T (inp.G.edges.filter
      (fun e => inp.G.HasForcingLossAtLeast hMne T ζ e.1 e.2)) ζ) M l ≤ 1 / 4 := by
    refine hsum.trans ?_
    rw [← hζ_def]; exact m.afford_graph2 hk
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  have hMs : (LastScale.survivingGraph inp.G hMne T ζ).IsPerfectMatching M :=
    BipOpenGraph.mem_perfectMatchings.mp
      (LastScale.max_matching_mem_surviving inp.G hMne T hMmem hMopt hζpos)
  have hhge : ypow k 1400 ≤ ζ / k := by rw [← hζ_def]; exact m.ζ_div_ge2 hk
  have e : (fun i l => I.A₂ shNew i l / I.B i) = T := hT_def
  refine I.graph_branchV2 h hk0 (fun e he => (LastScale.mem_survivingGraph_edges.mp he).1) hnc
    (D := inp.G.edges.filter fun e => inp.G.HasForcingLossAtLeast hMne T ζ e.1 e.2)
    (Finset.filter_subset _ _) ?_ hMperf hMs (by positivity) hhge ?_ hp_sum ?_
  rotate_left
  · rw [e]; exact hsupp
  · rw [e]; exact fun i l hil => hslack i l hil
  intro a b hab hnot
  refine Finset.mem_filter.mpr ⟨hab, ?_⟩
  by_contra hc
  exact hnot (LastScale.mem_survivingGraph_edges.mpr ⟨hab, hc⟩)

/-- **The exchange stage is correct.** -/
theorem exchStage_specV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ}
    (hsig : ∃ i₁ i₂, m.gV2 k ≤ I.ySig i₂ - I.ySig i₁)
    (hzmax : ∀ a, |I.ySig a| ≤ m.κ k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (I.payQ inp + 6)
      (I.exchStageV2 inp (m.gV2 k) G' shNew) := by
  classical
  have hk0 : 0 < k := hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hP.M₁_perfect
  have hMne : inp.G.perfectMatchings.Nonempty := ⟨I.M₁, hM₀mem⟩
  unfold exchStageV2
  rw [dite_eq_left hk0, dite_eq_left hMne]
  split_ifs with hconn hex
  · exact I.exchBranch_specV2 h hk0 hMne
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))) hzmax
  · exfalso
    obtain ⟨-, -, -, -, hrest⟩ := LastScale.funded_exchange_degree_halving inp.G hMne
      (k := k) (le_of_eq hcard) (I.normTbl (I.A₂ shNew)) I.ySig (m.gV2_pos hk) hsig
      (ζ := m.gV2 k / (100 * (k : ℝ) ^ 2)) rfl
    obtain ⟨j, l, y', iHigh, uMin, S, M₀', -, hy', hiHigh, hSsub, hScard, -, -, -, -, -, -,
      hlj, hforce, hdeg, -⟩ := hrest hconn
    have hSne : S.Nonempty := by
      have h1 : 1 ≤ inp.G.titleDeg j := Finset.card_pos.mpr
        ⟨iHigh, LastScale.survivingGraph_readers_subset j hiHigh⟩
      exact Finset.card_pos.mp (by omega)
    exact hex ⟨(j, l), y', S, hy', hlj, hSne, hSsub, hdeg, hforce⟩
  · exact I.graphBranch_specV2 h.toPayHypV2 hk0 hMne hconn

end LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

/-! ## Part 7: The funded private-price attainer (Lemma D.1) -/

namespace LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

variable {n K k : ℕ} (I : EncFineDecisionInput n K k)

/-- **The funded private-price attainer pays a batch of Lemma D.1.** Let `u` be the attaining
row, of class `c`, and `g = b_c σ_u(W) / B_u` its private-price signal in pool units. Every row of
`c` reads new cake in one measure, so on the heavy private incidences of `c` the post-withdrawal
table in pool units is the entrance table scaled by `σ_u(W) / B_u`, plus title offsets. Hence the
fit of `c` on this table has error `g`, and Lemma D.1 gives a batch of reciprocal-degree weight
above `1/8` with forcing loss at least `g`. Paying it continues the call, charged by
`PhaseLeafEvent.privatePrice`; a failed reading gives a measured division. -/
theorem priceStage_specV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    {m : EncAuditMode} (h : I.PayHypV2 V inp j₀ hk G' shNew m) {C_w : ℝ} {sv : Fin k → ℝ}
    (hsv : ∀ i, sv i = inp.mval V i inp.W_slot.toSet) {g : ℝ}
    (hg : g = (OracleEncBotAuditV2.fitL inp sv (inp.cls I.u)).b * sv I.u / I.B I.u)
    (hglo : m.t_trig k / 4 ≤ g) (hghi : g ≤ m.κ k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp) (I.payQ inp + 6)
      (I.priceStageV2 inp (inp.cls I.u) g G' shNew) := by
  classical
  have hk0 : 0 < k := hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hinp := h.hinp
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hP.M₁_perfect
  have hMne : inp.G.perfectMatchings.Nonempty := ⟨I.M₁, hM₀mem⟩
  have ht₀ := m.t₀_nonneg hk
  have hgpos : 0 < g := lt_of_lt_of_le (by have := m.t_pos hk; positivity) hglo
  have hbase_short : ∀ a, inp.G.rowShortfall (I.normTbl (I.A₂ shNew)) I.M₁ a ≤ m.t₀ k :=
    fun a => OracleLastStep2.rowShortfall_div_le _ I.B I.M₁ ht₀ a (h.hBpos a) (h.hshort a)
  obtain ⟨hMmem, hMopt⟩ :=
    Classical.choose_spec (inp.G.exists_max_matching hMne (I.normTbl (I.A₂ shNew)))
  have hMdef : optM inp.G hMne (I.normTbl (I.A₂ shNew)) =
      Classical.choose (inp.G.exists_max_matching hMne (I.normTbl (I.A₂ shNew))) := rfl
  -- the grants after the withdrawal, with the pool held
  have hPpw := I.poolSlots_pw h.hP.phys h.hP.R_sub
  have hL₀ := I.phys_post h.hP.phys hk (h.hP.shell_part hk) h.hP.R_sub h.hG' I.hosts.own₀
    (I.poolHeld 0 0) (by rw [poolHeld_slots]; exact hPpw) (by rw [poolHeld_slots])
  have hA₂ : ∀ a t, (a, t) ∈ inp.G.edges → I.A₂ shNew a t =
      inp.score V (I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 0).grantsOf a t := by
    intro a t hat
    rw [I.score_post₀Aud h.hP h.hshNew _ hL₀ hat, segVal_poolHeld, add_zero]
  -- the rows of the attainer's class read in one measure
  have hcls_u : ∀ i ∈ OracleDenseStockPrelim.clsSet inp (inp.cls I.u), ∀ S,
      inp.mval V i S = inp.mval V I.u S := by
    intro i hi S
    have hci : inp.cls i = inp.cls I.u := by
      simpa [OracleDenseStockPrelim.clsSet] using hi
    exact (OracleDensePayPlan.mval_cls hinp hci S).trans (OracleDensePayPlan.mval_cls hinp rfl S).symm
  have hB_cls : ∀ i ∈ OracleDenseStockPrelim.clsSet inp (inp.cls I.u), I.B i = I.B I.u := by
    intro i hi
    rw [I.B_eqAud h.hP, I.B_eqAud h.hP]
    exact hcls_u i hi _
  have hsv_cls : ∀ i ∈ OracleDenseStockPrelim.clsSet inp (inp.cls I.u), sv i = sv I.u := by
    intro i hi
    rw [hsv, hsv]
    exact hcls_u i hi _
  have hsvu : 0 < sv I.u := by rw [hsv]; exact hinp.mval_pos _
  have hBu := h.hBpos I.u
  -- Lemma D.1 on the scaled entrance table
  have hlam_pos : 0 < sv I.u / I.B I.u := div_pos hsvu hBu
  have hb' := OracleDensePayPlan.optimalPrivateFit_b_smul
    (OracleEncBotAuditV2.fitL inp sv (inp.cls I.u)) hlam_pos
    (chooseOptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp (inp.cls I.u))
      (levelCutoff K inp.j) (fun i l => sv I.u / I.B I.u * OracleDensePrelim.normTable inp sv i l))
  have hgb : g = (chooseOptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp (inp.cls I.u))
      (levelCutoff K inp.j)
      (fun i l => sv I.u / I.B I.u * OracleDensePrelim.normTable inp sv i l)).b := by
    rw [hb', hg]; ring
  have hshift : ∀ e ∈ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp (inp.cls I.u))
      (levelCutoff K inp.j),
      I.normTbl (I.A₂ shNew) e.1 e.2 =
        (fun i l => sv I.u / I.B I.u * OracleDensePrelim.normTable inp sv i l) e.1 e.2 +
          (fun _ : Fin k => (0 : ℝ)) e.1 +
          (fun l => inp.mval V I.u (slotListSet
            ((I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 0).grantsOf l)) / I.B I.u) e.2 := by
    intro e he
    obtain ⟨heG, heH, -, -⟩ := BipOpenGraph.mem_heavyPrivateEdges.mp he
    simp only [normTbl, OracleDensePrelim.normTable]
    rw [hA₂ _ _ heG, hB_cls _ heH, hsv_cls _ heH, EnclosedLevelInput.score, hcls_u _ heH]
    field_simp
    ring
  have hex : ∃ D, PriceBatch inp.G hMne (I.normTbl (I.A₂ shNew))
      (OracleDenseStockPrelim.clsSet inp (inp.cls I.u)) (levelCutoff K inp.j) g D := by
    have hsupp0 := inp.G.isSupportingSubsidy_minSubsidy hMne _ hMmem hMopt
    obtain ⟨E, hEsub, -, hwt, -, hloss, -⟩ :=
      (chooseOptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp (inp.cls I.u))
        (levelCutoff K inp.j)
        (fun i l => sv I.u / I.B I.u * OracleDensePrelim.normTable inp sv i l)).exists_payable_subset
        (A_true := I.normTbl (I.A₂ shNew)) (r := fun _ : Fin k => (0 : ℝ))
        (c := fun l => inp.mval V I.u (slotListSet
          ((I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 0).grantsOf l)) / I.B I.u)
        (by rw [← hgb]; exact hgpos) hshift hMmem hsupp0
    refine ⟨E, hEsub.trans (OptimalPrivateFit.payableEdges_subset _ _ _ _), hwt, fun e he => ?_⟩
    rw [hgb]; exact hloss e he
  unfold priceStageV2
  rw [dite_eq_left hk0, dite_eq_left hMne, dite_eq_left hex]
  have hDspec := Classical.choose_spec hex
  generalize Classical.choose hex = D at hDspec ⊢
  obtain ⟨hDH, hwt, hlossD⟩ := hDspec
  rw [hMdef]
  generalize Classical.choose (inp.G.exists_max_matching hMne (I.normTbl (I.A₂ shNew))) = M
    at hMmem hMopt ⊢
  have hDG : D ⊆ inp.G.edges := fun e he => (BipOpenGraph.mem_heavyPrivateEdges.mp (hDH he)).1
  have hDne : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := inp.G.raisedTable_minSubsidy_properties hMne
    (I.normTbl (I.A₂ shNew)) hM₀mem hMmem hMopt ht₀ hbase_short hgpos hDG
    (fun i l hil => hlossD (i, l) hil)
  rw [hcard] at hslack hsum
  have hp_sum := hsum.trans (m.afford_price hk hghi)
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  obtain ⟨hγ, hrB, -⟩ := I.hτ_factsV2 h
  obtain ⟨hτc, hτc1⟩ := u_cont_ge hinp h.hj
  rw [xp_pow_eq] at hτc
  have hfloor := OracleEncBotAuditV2.readTol_ge3 hk hτc hτc1 (m.price_h_ge hk hglo) hrB hBu
  unfold pricePayV2
  refine I.payV2_spec h hk0 hMperf hsupp hp_sum hDG (fun i l hil => hslack i l hil)
    (div_pos hgpos hkR) (lt_of_lt_of_le (yN_pos hk 36) hτc) hfloor ?_
  intro grs tail ogv h1 h3 h4 h5 hogv htpos hsh hld
  obtain ⟨hL, hheld, hscore⟩ := I.pay_layout₀V2 h h1 h3 h4 h5
  have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.score V (I.npLay I.hosts.own₀ G' ++ payLay grs tail).grantsOf a b =
        I.A₂ shNew a b + ogv a b := by
    intro a b hab; rw [hscore a b hab, hogv a b hab]; rfl
  have hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      (inp.G.filterEdges fun e => e ∉ D) inp.j :=
    OracleDenseStockPrelim.privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hDG
      (fun e he he' => by
        simp only [BipOpenGraph.filterEdges, Finset.mem_filter] at he'
        exact he'.2 he)
      (fun e he => (BipOpenGraph.mem_heavyPrivateEdges.mp (hDH he)).2.2.2) hwt.le
  exact I.cont_semV2 hγ ((yN_pos hk 36).le.trans hτc) hDG hDne (fun e he h' => h' he)
    (fun e _ he => not_not.mp he) hMperf hMD hev hL hheld hscoreA hogv htpos hsh hld

end LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput


/-! ## Part 8: The two-crop division on the source layout with tolerance `5 e₀` (Lemma A.2) -/

namespace LeanCubic.UpperBound.OracleEncBotAudit

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

section TwoCropsSrcAcct5

variable {n K k : ℕ}

/-- Hypotheses of the two-crop division on the source view `s`, with the backup tolerance `5 e₀`. -/
structure SrcHyp5 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (L : EncTwoLayouts n K k) (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) : Prop where
  phys : Lay.Phys inp.W_slot.toSet (L.srcLay inp.depot s)
  score : ∀ a t, (a, t) ∈ inp.G.edges →
    L.A_open s a t = inp.score V (L.srcLay inp.depot s).grantsOf a t
  M_perfect : inp.G.IsPerfectMatching (L.M_open s)
  short : ∀ a, inp.G.rowShortfall (L.A_open s) (L.M_open s) a ≤ L.mode.κ k * Rv a
  anchor_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i L.anchorHost.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
      L.mode.e5 k * L.cVal i
  T_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i (L.T (oth s)).toSet - inp.mval V i (L.homeBk t 1).toSet| ≤
      L.mode.e5 k * L.cVal i
  R_sub : R.toSet ⊆ L.anchorHost.toSet
  Q_sub : Q.toSet ⊆ (L.T (oth s)).toSet
  RQ : Disjoint R.toSet Q.toSet
  R_eq : ∀ a, Rv a = inp.mval V a R.toSet
  Q_eq : ∀ a, Qv a = inp.mval V a Q.toSet
  c_eq : ∀ a, L.cVal a = inp.mval V a (slotListSet L.cSlots)

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

lemma AmvS_close5 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {s : Fin 2}
    {R Q : CakeSlot} {Rv Qv : Fin k → ℝ} (hS : SrcHyp5 V inp L s R Q Rv Qv) (hk : 1 ≤ k)
    (tR tQ : Fin k) {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    |L.AmvS V inp s tR tQ a l - L.A_open s a l| ≤ 2 * L.mode.e5 k * L.cVal a := by
  have h₀ := hS.score a l hal
  rw [score_eq_segVal V inp hS.phys, L.segVal_srcLay] at h₀
  have hbk := L.segVal_bk2Lay (V (inp.reader a)) inp.depot tR tQ l
  have hc := L.cVal_nonneg hS.c_eq a
  have he := L.mode.e5_pos hk
  set AH := (V (inp.reader a)).val L.anchorHost.toSet
  set TT := (V (inp.reader a)).val (L.T (oth s)).toSet
  set b0 := (V (inp.reader a)).val (L.homeBk tR 0).toSet
  set b1 := (V (inp.reader a)).val (L.homeBk tQ 1).toSet
  have key : L.AmvS V inp s tR tQ a l - L.A_open s a l =
      ((if tR = l then AH - b0 else 0) - (if inp.depot = l then AH - b0 else 0)) +
        ((if tQ = l then TT - b1 else 0) - (if inp.depot = l then TT - b1 else 0)) := by
    unfold AmvS
    rw [h₀]
    split_ifs at hbk ⊢ <;> linarith
  rw [key]
  have hrow : ∀ t, (t = l ∨ inp.depot = l) → ((a, t) ∈ inp.G.edges ∨ (a, inp.depot) ∈ inp.G.edges) := by
    intro t ht
    rcases ht with ht | ht
    · left; rw [ht]; exact hal
    · right; rw [ht]; exact hal
  have h1 : |(if tR = l then AH - b0 else 0) - (if inp.depot = l then AH - b0 else 0)| ≤
      L.mode.e5 k * L.cVal a :=
    abs_ite_sub_ite_le (by positivity) fun h => by
      have := hS.anchor_bk a tR (hrow tR h)
      unfold EnclosedLevelInput.mval at this; exact this
  have h2 : |(if tQ = l then TT - b1 else 0) - (if inp.depot = l then TT - b1 else 0)| ≤
      L.mode.e5 k * L.cVal a :=
    abs_ite_sub_ite_le (by positivity) fun h => by
      have := hS.T_bk a tQ (hrow tQ h)
      unfold EnclosedLevelInput.mval at this; exact this
  calc _ ≤ |(if tR = l then AH - b0 else 0) - (if inp.depot = l then AH - b0 else 0)| +
        |(if tQ = l then TT - b1 else 0) - (if inp.depot = l then TT - b1 else 0)| := abs_add_le _ _
    _ ≤ L.mode.e5 k * L.cVal a + L.mode.e5 k * L.cVal a := add_le_add h1 h2
    _ = 2 * L.mode.e5 k * L.cVal a := by ring

/-- **The two-crop account on the source view (Lemma A.2) is valid.** -/
theorem a2_acctS5 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {s : Fin 2}
    {R Q : CakeSlot} {Rv Qv : Fin k → ℝ} (hS : SrcHyp5 V inp L s R Q Rv Qv) (hk : 1 ≤ k)
    {res : TwoCropsRefundResult (Fin k)}
    (hres : EncFineDecisionInput.A2Good inp.G (L.M_open s) Rv Qv L.cVal (L.mode.θ k) res)
    {u : Fin k} (hDu : 0 < L.cVal u + Rv u + Qv u)
    (sR sQ : ℝ) (hs : 0 ≤ sR ∧ sR ≤ 1 ∧ 0 ≤ sQ ∧ sQ ≤ 1) :
    (L.a2Acct inp s R Q res sR sQ).Valid V inp ∧
    (∀ a, (L.a2Acct inp s R Q res sR sQ).effVal V inp a =
      res.Delta * (L.cVal a + Rv a + Qv a)) ∧
    (∀ a, wslotStatInt (V (inp.reader a)) (L.a2Acct inp s R Q res sR sQ).E =
      res.Delta * (sR * Rv a + sQ * Qv a)) := by
  classical
  obtain ⟨hrate, hΔ, hΔlo, hΔhi, hnet⟩ := hres
  set Lr := L.a2LayS inp.depot s R Q res.titleR res.titleQ sR sQ with hLr_def
  have hL : Lay.Phys inp.W_slot.toSet Lr :=
    L.phys_a2S hS.phys hS.R_sub hS.Q_sub hS.RQ _ _ sR sQ
  have hθ := L.mode.θ_pos hk
  have hΔpos : 0 < res.Delta := by linarith
  have hacct : L.a2Acct inp s R Q res sR sQ = ⟨Lr.grantsOf, Lr.heldOf res.refundRate, inp.G,
      L.M_open s⟩ := rfl
  rw [hacct]
  have hQn : ∀ a, 0 ≤ Qv a := fun a => by rw [hS.Q_eq]; exact (V _).val_nonneg _
  have hRn : ∀ a, 0 ≤ Rv a := fun a => by rw [hS.R_eq]; exact (V _).val_nonneg _
  have hcn : ∀ a, 0 ≤ L.cVal a := L.cVal_nonneg hS.c_eq
  -- the held bank is `R ⊔ Q ⊔ C`
  have hheldv : ∀ a, (V (inp.reader a)).val (slotListSet Lr.heldSlots) =
      L.cVal a + Rv a + Qv a := by
    intro a
    have hpw : PW Lr.heldSlots := Lay.sub_pairwise hL.pw Lay.isHeld
    rw [val_slotListSet_of_pw _ hpw, hLr_def, a2LayS_heldSlots]
    rw [hS.Q_eq, hS.R_eq, hS.c_eq]
    unfold EnclosedLevelInput.mval
    have hpc : PW L.cSlots := (L.src_facts hS.phys).2.2.2
    rw [val_slotListSet_of_pw _ hpc]
    simp only [List.cons_append, List.map_cons, List.sum_cons, List.nil_append]
    ring
  have heff : ∀ a, EnclosedAccount.effVal V inp ⟨Lr.grantsOf, Lr.heldOf res.refundRate, inp.G,
      L.M_open s⟩ a = res.Delta * (L.cVal a + Rv a + Qv a) := by
    intro a
    change wslotEffVal _ (Lr.heldOf res.refundRate) = _
    rw [wslotEffVal_heldOf _ hL.pw, hΔ, hheldv]
  have hstat : ∀ a, wslotStatInt (V (inp.reader a)) (Lr.heldOf res.refundRate) =
      res.Delta * (sR * Rv a + sQ * Qv a) := by
    intro a
    rw [wslotStatInt_heldOf, hΔ, hLr_def, L.a2LayS_statSum, hS.Q_eq, hS.R_eq]
    rfl
  refine ⟨?_, heff, hstat⟩
  have hDu_all : ∀ a, 0 ≤ L.cVal a + Rv a + Qv a := fun a => by
    linarith [hcn a, hRn a, hQn a]
  -- the effective score is the moved table plus the net change of Lemma A.2
  have hscore : ∀ a l, EnclosedAccount.effScore V inp
      ⟨Lr.grantsOf, Lr.heldOf res.refundRate, inp.G, L.M_open s⟩ a l =
      L.AmvS V inp s res.titleR res.titleQ a l +
        (res.refundRate l * (L.cVal a + Rv a + Qv a) -
          ((if l = res.titleR then Rv a else 0) + (if l = res.titleQ then Qv a else 0))) := by
    intro a l
    change inp.score V Lr.grantsOf a l + wslotRefundVal _ (Lr.heldOf res.refundRate) l = _
    rw [wslotRefundVal_heldOf _ hL.pw, hheldv, hLr_def,
      L.score_a2S V inp hL hS.R_sub hS.Q_sub a l, hS.Q_eq, hS.R_eq]
    unfold EnclosedLevelInput.mval
    have e1 : (if res.titleR = l then (V (inp.reader a)).val R.toSet else 0) =
        (if l = res.titleR then (V (inp.reader a)).val R.toSet else 0) := by
      by_cases h : l = res.titleR
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    have e2 : (if res.titleQ = l then (V (inp.reader a)).val Q.toSet else 0) =
        (if l = res.titleQ then (V (inp.reader a)).val Q.toSet else 0) := by
      by_cases h : l = res.titleQ
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    rw [e1, e2]
    ring
  have hshort_mv : ∀ a, inp.G.rowShortfall (L.AmvS V inp s res.titleR res.titleQ) (L.M_open s) a ≤
      L.mode.κ k * Rv a + 4 * L.mode.e5 k * L.cVal a := by
    intro a
    have hc := hcn a
    have hR := hRn a
    have hD := hS.short a
    refine OracleLastStep2.rowShortfall_le_of_forall _ (L.M_open s) a
      (by have := L.mode.κ_pos hk; have := L.mode.e5_pos hk; positivity) fun l hl => ?_
    have h1 := L.AmvS_close5 hS hk res.titleR res.titleQ hl
    have h2 := L.AmvS_close5 hS hk res.titleR res.titleQ (hS.M_perfect a)
    have h3 := inp.G.sub_le_rowShortfall (L.A_open s) (L.M_open s) hl
    have := (abs_le.mp h1).2
    have := (abs_le.mp h2).1
    linarith
  -- refund titles
  have hrate0 : ∀ l, l ≠ res.titleR → l ≠ res.titleQ → res.refundRate l = 0 := by
    intro l h1 h2
    have := (hnet (fun _ _ => 0)).2.1 u l
    simp only [h1, h2, ite_false, add_zero, sub_zero] at this
    have h3 := hrate l
    have h4 : res.refundRate l * (L.cVal u + Rv u + Qv u) ≤ 0 := this
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_refl _, hS.M_perfect, ?_, ?_⟩
  · change SlotCover inp.W_slot Lr.grantsOf ((Lr.heldOf res.refundRate).map WeightedSlot.slot)
    rw [Lay.heldOf_map_slot]
    exact Lay.slotCover hL
  · intro e he l
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    exact hrate l
  · intro e he
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    unfold wslotResidual
    simp only
    rw [hΔ]
    have := L.mode.floor_le hk
    linarith
  · intro e he
    obtain ⟨p, hp, hph, rfl⟩ := heldOf_mem he
    rw [hLr_def, a2LayS_eq] at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rw [ownedLay_owned _ p hp] at hph; exact absurd hph (by simp)
      · rw [L.bk2Lay_owned _ _ p hp] at hph; exact absurd hph (by simp)
    · unfold a2Tail at hp
      simp only [cHeld, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
        or_false] at hp
      rcases hp with ((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | (rfl | rfl)) | hp
      · simp [Lay.isHeld] at hph
      · simp [Lay.isHeld] at hph
      · exact ⟨hs.1, hs.2.1⟩
      · exact ⟨hs.2.2.1, hs.2.2.2⟩
      · cases hC : L.C_opt with
        | none => rw [hC] at hp; simp at hp
        | some C => rw [hC] at hp; simp at hp; rw [hp]; simp [Lay.statOf]
  · rw [hj, EncFineDecisionInput.refundCap_last]
    refine (Finset.card_le_card (t := {res.titleR, res.titleQ}) ?_).trans Finset.card_le_two
    intro l hl
    unfold EnclosedAccount.refundTitles at hl
    obtain ⟨e, he, hne⟩ := (Finset.mem_filter.mp hl).2
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    by_contra hlRQ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlRQ
    exact hne (hrate0 l hlRQ.1 hlRQ.2)
  · intro a b hab hnot; exact absurd hab hnot
  · intro a
    rw [heff]
    have hsc : inp.G.rowShortfall (EnclosedAccount.effScore V inp
        ⟨Lr.grantsOf, Lr.heldOf res.refundRate, inp.G, L.M_open s⟩) (L.M_open s) a =
        inp.G.rowShortfall (fun i' l' => L.AmvS V inp s res.titleR res.titleQ i' l' +
          (res.refundRate l' * (L.cVal i' + Rv i' + Qv i') -
            ((if l' = res.titleR then Rv i' else 0) +
              (if l' = res.titleQ then Qv i' else 0)))) (L.M_open s) a := by
      congr 1; funext a' l'; exact hscore a' l'
    rw [hsc]
    refine ((hnet (L.AmvS V inp s res.titleR res.titleQ)).2.2.2 a).trans ?_
    refine (hshort_mv a).trans ?_
    have hc := hcn a
    have hR := hRn a
    have hQ0 := hQn a
    have hτ : ypow k 22 ≤ a_tol TK.A_trial k inp.j / k := by
      rw [← xp_pow_eq]; exact a_tol_div_ge hinp hj
    have hβ : ypow k 22 * (L.mode.θ k / 2) ≤ a_tol TK.A_trial k inp.j / k * res.Delta :=
      mul_le_mul hτ hΔlo (by positivity) (le_trans (yN_pos hk 22).le hτ)
    have hκ := L.mode.a2_κ_le hk
    have he := L.mode.a2_e5_le hk
    have hy0 : 0 ≤ ypow k 22 * (L.mode.θ k / 2) := by have := yN_pos hk 22; positivity
    have hDs : 0 ≤ L.cVal a + Rv a + Qv a := by linarith
    calc L.mode.κ k * Rv a + 4 * L.mode.e5 k * L.cVal a
        ≤ ypow k 22 * (L.mode.θ k / 2) / 2 * Rv a + ypow k 22 * (L.mode.θ k / 2) / 2 * L.cVal a :=
          add_le_add (mul_le_mul_of_nonneg_right hκ hR) (mul_le_mul_of_nonneg_right he hc)
      _ ≤ ypow k 22 * (L.mode.θ k / 2) * (L.cVal a + Rv a + Qv a) := by nlinarith
      _ ≤ a_tol TK.A_trial k inp.j / k * res.Delta * (L.cVal a + Rv a + Qv a) :=
          mul_le_mul_of_nonneg_right hβ hDs
      _ = a_tol TK.A_trial k inp.j / k * (res.Delta * (L.cVal a + Rv a + Qv a)) := by ring

end EncTwoLayouts

end TwoCropsSrcAcct5

section TwoCropsSrcOutcome5

variable {n K k : ℕ}

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

/-- **A failed boundary shift gives a division on the source layout (Lemma A.2).** -/
theorem a2Outcome_sem5 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {s : Fin 2}
    {R Q : CakeSlot} {Rv Qv : Fin k → ℝ} (hS : SrcHyp5 V inp L s R Q Rv Qv) (hk : 1 ≤ k)
    {C_w : ℝ} {w : ℝ} {u i : Fin k}
    (hw : 0 < w ∧ w ≤ 1) (hu : Qv u = w * Rv u) (hupos : 0 < Qv u)
    (hfail : L.mode.θ k * (L.cVal i + Rv i + Qv i) < |Qv i - w * Rv i|) :
    (L.a2Outcome inp s R Q Rv Qv).Sem C_w V inp := by
  classical
  have hθ := L.mode.θ_pos hk
  have hθ1 := L.mode.θ_le_one hk
  have hQn : ∀ a, 0 ≤ Qv a := fun a => by rw [hS.Q_eq]; exact (V _).val_nonneg _
  have hRn : ∀ a, 0 ≤ Rv a := fun a => by rw [hS.R_eq]; exact (V _).val_nonneg _
  have hcn : ∀ a, 0 ≤ L.cVal a := L.cVal_nonneg hS.c_eq
  have hexists : ∃ res, EncFineDecisionInput.A2Good inp.G (L.M_open s) Rv Qv L.cVal
      (L.mode.θ k) res := by
    obtain ⟨res, h1, h2, h3, h4, h5, -⟩ := lemma_A2_refund_two_crops inp.G (L.M_open s) Rv Qv
      L.cVal hRn hQn hcn hw ⟨hθ, hθ1⟩ hu hupos hfail
    exact ⟨res, h1, h2, h3, h4, h5⟩
  have hDn : ∀ a, 0 ≤ L.cVal a + Rv a + Qv a := fun a => by
    linarith [hcn a, hRn a, hQn a]
  have hDu : 0 < L.cVal u + Rv u + Qv u := by linarith [hcn u, hRn u]
  unfold a2Outcome
  rw [dite_eq_left hexists]
  have hres := Classical.choose_spec hexists
  generalize Classical.choose hexists = res at hres ⊢
  have hΔpos : 0 < res.Delta := by linarith [hres.2.2.1]
  split_ifs with hnull hR hQ'
  · obtain ⟨hv, heff, -⟩ := L.a2_acctS5 hinp hj hS hk hres hDu 0 0
      ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
    refine ⟨hv, ?_, ⟨u, ?_⟩⟩
    · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff, ha, mul_zero]⟩
    · rw [heff]; exact mul_pos hΔpos hDu
  · push Not at hnull
    have hDpos : ∀ a, 0 < L.cVal a + Rv a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    obtain ⟨hv, heff, hstat⟩ := L.a2_acctS5 hinp hj hS hk hres hDu 1 0
      ⟨zero_le_one, le_rfl, le_rfl, zero_le_one⟩
    refine ⟨hv, fun a => by rw [heff]; exact mul_pos hΔpos (hDpos a), ?_⟩
    have hmean : ∀ a, (L.a2Acct inp s R Q res 1 0).effMean V inp a =
        Rv a / (L.cVal a + Rv a + Qv a) := by
      intro a
      unfold EnclosedAccount.effMean
      rw [heff, hstat]
      field_simp [hΔpos.ne', (hDpos a).ne']
      ring
    rw [hmean, hmean]
    exact (L.mode.gap_le_θ16 hk).trans (Classical.choose_spec (Classical.choose_spec hR))
  · push Not at hnull
    have hDpos : ∀ a, 0 < L.cVal a + Rv a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    obtain ⟨hv, heff, hstat⟩ := L.a2_acctS5 hinp hj hS hk hres hDu 0 1
      ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    refine ⟨hv, fun a => by rw [heff]; exact mul_pos hΔpos (hDpos a), ?_⟩
    have hmean : ∀ a, (L.a2Acct inp s R Q res 0 1).effMean V inp a =
        Qv a / (L.cVal a + Rv a + Qv a) := by
      intro a
      unfold EnclosedAccount.effMean
      rw [heff, hstat]
      field_simp [hΔpos.ne', (hDpos a).ne']
      ring
    rw [hmean, hmean]
    exact (L.mode.gap_le_θ16 hk).trans (Classical.choose_spec (Classical.choose_spec hQ'))
  · -- impossible: the failed shift separates the share of the anchor or of the crop
    exfalso
    push Not at hnull hR hQ'
    have hDpos : ∀ a, 0 < L.cVal a + Rv a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    set Di := L.cVal i + Rv i + Qv i
    set Du := L.cVal u + Rv u + Qv u
    have hDi := hDpos i
    have hx := hR i u
    have hy := hQ' i u
    have hyu : Qv u / Du - w * (Rv u / Du) = 0 := by
      rw [hu]; field_simp; ring
    have hyi : L.mode.θ k < |Qv i / Di - w * (Rv i / Di)| := by
      have e : Qv i / Di - w * (Rv i / Di) = (Qv i - w * Rv i) / Di := by
        field_simp
      rw [e, abs_div, abs_of_pos hDi, lt_div_iff₀ hDi]
      exact hfail
    have hsplit : Qv i / Di - w * (Rv i / Di) =
        (Qv i / Di - Qv u / Du) - w * (Rv i / Di - Rv u / Du) +
          (Qv u / Du - w * (Rv u / Du)) := by ring
    rw [hsplit, hyu, add_zero] at hyi
    have h1 := abs_sub _ _ |>.trans_lt' hyi
    have h2 : |w * (Rv i / Di - Rv u / Du)| ≤ L.mode.θ k / 16 := by
      rw [abs_mul, abs_of_pos hw.1]
      calc w * |Rv i / Di - Rv u / Du| ≤ 1 * (L.mode.θ k / 16) :=
            mul_le_mul hw.2 hx.le (abs_nonneg _) zero_le_one
        _ = L.mode.θ k / 16 := one_mul _
    have h3 := (abs_sub _ _).trans (add_le_add hy.le h2)
    linarith

end EncTwoLayouts

end TwoCropsSrcOutcome5

end LeanCubic.UpperBound.OracleEncBotAudit


/-! ## Part 9: The destination view, and the failed-calibration exit -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

lemma c3_gap2 {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode) :
    OracleDenseAuditF5.gGap k * (10 * (2 * m.Ktax k)) ≤ ypow k 84 := by
  unfold OracleDenseAuditF5.gGap
  have e : ypow k 19000 = ypow k 17755 * ypow k 1245 :=
    OracleDenseAuditF5.ypow_add' k (by norm_num)
  have hK := m.Ktax_pos hk
  have h1 : ypow k 1245 * m.Ktax k ≤ 1 := by
    have := m.κ_ge hk
    have h2 : m.κ k * m.Ktax k = 1 := mul_inv_cancel₀ (m.κ_pos hk).ne'
    nlinarith
  have h3 : ypow k 17755 ≤ ypow k 85 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
  have h4 := OracleDenseAuditF5.ypow_succ_le hk 84
  have h0 := yN_pos hk 17755
  rw [e]
  calc ypow k 17755 * ypow k 1245 * (10 * (2 * m.Ktax k))
      = 20 * ypow k 17755 * (ypow k 1245 * m.Ktax k) := by ring
    _ ≤ 20 * ypow k 17755 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ypow k 84 := by linarith

section PassFacts

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

lemma b_err_nonneg {inp : EnclosedLevelInput n K k} {C_w : ℝ} {V : Fin n → CakeValuation}
    (hL : L.Valid C_w V inp) (i : Fin k) : 0 ≤ L.b_err inp i := by
  unfold b_err
  rw [hL.sv_eq]
  exact mul_nonneg (OptimalPrivateFit.b_nonneg _) ((V _).val_nonneg _)

lemma dem_nonneg (inp : EnclosedLevelInput n K k) (i : Fin k) : 0 ≤ L.dem inp i :=
  (L.p_nonneg i).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma τ1_nonneg (hk : 1 ≤ k) (inp : EnclosedLevelInput n K k) (i : Fin k) : 0 ≤ L.τ1 inp i := by
  unfold τ1
  have := L.mode.Ktax_pos hk
  have := L.dem_nonneg inp i
  positivity

lemma le_τ1 (hk : 1 ≤ k) (inp : EnclosedLevelInput n K k) {i : Fin k} {x : ℝ}
    (hx : x ≤ L.dem inp i) : 2 * L.mode.Ktax k * x ≤ L.τ1 inp i :=
  mul_le_mul_of_nonneg_left hx (by have := L.mode.Ktax_pos hk; positivity)

lemma D_le_dem (inp : EnclosedLevelInput n K k) (i : Fin k) : L.D_err i ≤ L.dem inp i :=
  le_max_left _ _

lemma b_le_dem (inp : EnclosedLevelInput n K k) (i : Fin k) : L.b_err inp i ≤ L.dem inp i :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma p_le_dem (inp : EnclosedLevelInput n K k) (i : Fin k) : L.p i ≤ L.dem inp i :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma κ_τ1 (hk : 1 ≤ k) (inp : EnclosedLevelInput n K k) (i : Fin k) :
    L.mode.κ k * L.τ1 inp i = 2 * L.dem inp i := by
  unfold τ1
  have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ (L.mode.κ_pos hk).ne'
  calc L.mode.κ k * (2 * L.mode.Ktax k * L.dem inp i) =
      2 * (L.mode.κ k * L.mode.Ktax k) * L.dem inp i := by ring
    _ = 2 * L.dem inp i := by rw [hKκ, mul_one]

/-- **The anchor covers the open shortfall of both layouts**: `D_i + b_i ≤ 2 max(D_i, b_i)`. -/
lemma short_le {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.Valid C_w V inp) (hk : 1 ≤ k) {R : Fin k → ℝ} (hcov : ∀ i, L.τ1 inp i ≤ R i)
    (a : Fin 2) (i : Fin k) :
    inp.G.rowShortfall (L.A_open a) (L.M_open a) i ≤ L.mode.κ k * R i := by
  have h1 := hL.D_ge a i
  have h2 := L.D_le_dem inp i
  have h3 := L.b_le_dem inp i
  calc inp.G.rowShortfall (L.A_open a) (L.M_open a) i ≤ L.D_err i + L.b_err inp i := h1
    _ ≤ 2 * L.dem inp i := by linarith
    _ = L.mode.κ k * L.τ1 inp i := (L.κ_τ1 hk inp i).symm
    _ ≤ L.mode.κ k * R i := mul_le_mul_of_nonneg_left (hcov i) (L.mode.κ_pos hk).le

/-- **The destination view of a witness is valid after marking the anchor.** -/
theorem passValid {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.Valid C_w V inp) (hk : 1 ≤ k) {w : EncWitness k} (hw : L.IsWit w) {xR : ℝ}
    {u : Fin k} {RVal : Fin k → ℝ} {shVal bkVal : Fin k → Fin k → ℝ} {r₁ x r₂ y : Fin k → ℝ}
    (hR : ∀ a, RVal a = inp.mval V a (L.anchorHost.prefixAt xR).toSet)
    (hsh : ∀ a s, (a, L.ord w.dst s) ∈ inp.G.edges →
      shVal a s = inp.mval V a (L.shG w.dst s).toSet)
    (hcov : ∀ a, L.τ1 inp a ≤ RVal a) :
    (L.passIn inp.depot w (L.anchorHost.prefixAt xR) u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).PassValidAud V inp (L.mode.κ k) where
  phys := hL.wit_phys w hw
  ord_zero := fun hk => hL.ord_zero w.dst hk
  shell_part := hL.shell_part w.dst
  R_sub := L.anchorHost.prefixAt_subset xR
  A₁_eq := hL.wit_score w hw
  shVal_eq := hsh
  c_eq := fun a => by rw [EncTwoLayouts.passIn_cSlots]; exact hL.c_eq a
  R_eq := hR
  M₁_perfect := hL.M_perfect w.dst
  cover_short := fun a => by
    change inp.G.rowShortfall (L.A_open w.dst) (L.M_open w.dst) a ≤ L.mode.κ k * RVal a
    exact L.short_le hL hk hcov w.dst a

open Classical in
/-- **The funded exchange's readings are valid.** -/
theorem armValid5 {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.Valid C_w V inp) {a0 : Fin k} {R : CakeSlot} {u : Fin k} {RVal : Fin k → ℝ}
    {shVal : Fin k → Fin k → ℝ} {b1 b2 : Fin k → Fin n → ℝ} {hxf hyf xf yf : Fin n → ℝ}
    (hb1 : ∀ s a, (a, s) ∈ inp.G.edges → b1 s (inp.reader a) = inp.mval V a (L.homeBk s 0).toSet)
    (hb2 : ∀ s a, (a, inp.depot) ∈ inp.G.edges →
      b2 s (inp.reader a) = inp.mval V a (L.homeBk s 0).toSet)
    (hhx : ∀ a, hxf (inp.reader a) = inp.mval V a (L.wit a0).hostX.toSet)
    (hhy : ∀ a, hyf (inp.reader a) = inp.mval V a (L.wit a0).hostY.toSet)
    (hx : ∀ a, xf (inp.reader a) = inp.mval V a (L.wit a0).X.toSet)
    (hy : ∀ a, yf (inp.reader a) = inp.mval V a (L.wit a0).Y.toSet)
    (hRz : ∀ a, L.mode.Ktax k * |yf (inp.reader a) - xf (inp.reader a)| ≤ RVal a)
    (hbk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
      |inp.mval V i (L.wit a0).hostX.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e5 k * L.cVal i ∧
        |inp.mval V i (L.wit a0).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e5 k * L.cVal i) (hk : 1 ≤ k) :
    (L.passIn inp.depot (L.wit a0) R u RVal shVal
      (fun a t => if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))
      (fun a => hxf (inp.reader a) - xf (inp.reader a)) (fun a => xf (inp.reader a))
      (fun a => hyf (inp.reader a) - yf (inp.reader a)) (fun a => yf (inp.reader a)) :
      EncFineDecisionInput n K k).ArmValidAud V inp (L.mode.κ k) (L.mode.e5 k) := by
  have hsub := hL.wit_sub (L.wit a0) (Or.inr ⟨a0, rfl⟩)
  have hminus : ∀ (T P : CakeSlot), P.toSet ⊆ T.toSet → ∀ a,
      inp.mval V a (slotListSet (SlotCut.minus T P)) = inp.mval V a T.toSet - inp.mval V a P.toSet := by
    intro T P hTP a
    unfold EnclosedLevelInput.mval
    rw [val_slotListSet_of_pw _ (SlotCut.minus_pw _ _)]
    exact EncTwoLayouts.val_minus_sub _ hTP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t hat
    change (if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a)) =
      inp.mval V a (L.homeBk t 0).toSet
    split_ifs with h
    · exact hb1 t a h
    · exact hb2 t a (hat.resolve_left h)
  · intro a
    change hxf (inp.reader a) - xf (inp.reader a) = _
    rw [hhx, hx]
    exact (hminus _ _ hsub.1 a).symm
  · intro a; exact hx a
  · intro a
    change hyf (inp.reader a) - yf (inp.reader a) = _
    rw [hhy, hy]
    exact (hminus _ _ hsub.2 a).symm
  · intro a; exact hy a
  · intro a
    change |yf (inp.reader a) - xf (inp.reader a)| ≤ L.mode.κ k * RVal a
    have h1 := hRz a
    have hκ := L.mode.κ_pos hk
    have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
    calc |yf (inp.reader a) - xf (inp.reader a)|
        = L.mode.κ k * (L.mode.Ktax k * |yf (inp.reader a) - xf (inp.reader a)|) := by
          rw [← mul_assoc, hKκ, one_mul]
      _ ≤ L.mode.κ k * RVal a := mul_le_mul_of_nonneg_left h1 hκ.le
  · intro a t hat
    change |hxf (inp.reader a) - xf (inp.reader a) + xf (inp.reader a) -
        (if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))| ≤ _ ∧
      |hyf (inp.reader a) - yf (inp.reader a) + yf (inp.reader a) -
        (if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))| ≤ _
    have hbv : (if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a)) =
        inp.mval V a (L.homeBk t 0).toSet := by
      split_ifs with h
      · exact hb1 t a h
      · exact hb2 t a (hat.resolve_left h)
    rw [hbv, sub_add_cancel, sub_add_cancel, hhx, hhy]
    exact hbk a t hat
  · change yf (inp.reader inp.r_ref) - xf (inp.reader inp.r_ref) = 0
    rw [hx, hy, hL.wit_ref a0, sub_self]

lemma p_of_failedV2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.Valid C_w V inp) {Z : CakeSlot} {a : Fin k} (hcal : L.calPassed = false)
    (hZ : L.cal_opt = some (Z, a)) (i : Fin k) :
    L.p i = |inp.mval V i Z.toSet - L.cVal i| := by
  unfold EncTwoLayouts.p; rw [hcal, hZ]; simp only; rw [hL.zVal_eq Z a hZ i]

/-- **The failed-calibration exit returns a measured division.** -/
theorem c3Stage_specV2 {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hL : L.Valid C_w V inp) (hk : 1 ≤ k) {R : CakeSlot} {u : Fin k} {RVal : Fin k → ℝ}
    {shVal : Fin k → Fin k → ℝ} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (hP : (L.passIn inp.depot L.wit0 R u RVal shVal (fun _ _ => 0) 0 0 0 0 :
      EncFineDecisionInput n K k).PassValidAud V inp (L.mode.κ k))
    (hG' : IsConsecutiveShellPartition hk (L.T L.wit0.dst) G')
    (hshNew : ∀ a s, (a, L.ord L.wit0.dst s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hshort : ∀ a, inp.G.rowShortfall
      ((L.passIn inp.depot L.wit0 R u RVal shVal (fun _ _ => 0) 0 0 0 0 :
        EncFineDecisionInput n K k).A₂ shNew) (L.M_open L.wit0.dst) a ≤
          L.mode.t₀ k * (RVal a + L.cVal a))
    (hBpos : ∀ a, 0 < RVal a + L.cVal a)
    (hshare : ∀ a b, |L.cVal a / (RVal a + L.cVal a) - L.cVal b / (RVal b + L.cVal b)| < L.mode.ω k)
    (hcal : L.calPassed = false) (hcov : ∀ i, 2 * L.mode.Ktax k * L.p i ≤ RVal i)
    (hatt : RVal u = 2 * L.mode.Ktax k * L.p u) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (4 * k)
      (L.c3Stage inp (L.passIn inp.depot L.wit0 R u RVal shVal (fun _ _ => 0) 0 0 0 0) G') := by
  classical
  set I : EncFineDecisionInput n K k := L.passIn inp.depot L.wit0 R u RVal shVal (fun _ _ => 0)
    0 0 0 0 with hI_def
  obtain ⟨Z, a, C, hcalZ, hC, hZd, haZ, hcpos, w, hw⟩ := hL.cal_fail hcal
  have hp := L.p_of_failedV2 hL hcal hcalZ
  have hcS : I.cSlots = [C] := by
    rw [hI_def, EncTwoLayouts.passIn_cSlots]; unfold EncTwoLayouts.cSlots; rw [hC]
  have hpoolS : I.poolSlots = [R, C] := by
    change I.R :: I.cSlots = _; rw [hcS]; rfl
  have hcv : ∀ i, inp.mval V i (slotListSet [C]) = L.cVal i := by
    intro i; rw [← hcS]; exact (hP.c_eq i).symm
  have hBdef : ∀ i, I.B i = RVal i + L.cVal i := fun _ => rfl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the saved account
  have hPpw := I.poolSlots_pw hP.phys hP.R_sub
  have hstat : ∀ p ∈ I.poolHeld 0 0, 0 ≤ Lay.statOf p ∧ Lay.statOf p ≤ 1 := by
    intro p hp'
    simp only [EncFineDecisionInput.poolHeld, EncFineDecisionInput.cHeld, List.mem_cons] at hp'
    rcases hp' with rfl | hp'
    · simp [Lay.statOf]
    · cases hC' : I.C_opt with
      | none => rw [hC'] at hp'; simp at hp'
      | some C' => rw [hC'] at hp'; simp at hp'; rw [hp']; simp [Lay.statOf]
  have hshort' : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ L.mode.t₀ k * I.B a := hshort
  obtain ⟨hvalid, heff⟩ := I.savedAcct_validAud hinp hj hP hk hG' hshNew hshort' (I.poolHeld 0 0)
    (I.poolHeld_held 0 0) hstat (by rw [EncFineDecisionInput.poolHeld_slots]; exact hPpw)
    (by rw [EncFineDecisionInput.poolHeld_slots])
  have hshortA := savedAcct_short I hP hk hG' hshNew hshort' (I.poolHeld 0 0) (I.poolHeld_held 0 0)
    (by rw [EncFineDecisionInput.poolHeld_slots]; exact hPpw)
    (by rw [EncFineDecisionInput.poolHeld_slots])
  have hpoolv : ∀ i, inp.mval V i (slotListSet I.poolSlots) = RVal i + L.cVal i := by
    intro i
    rw [← EncFineDecisionInput.payPool_set, ← I.B_eqAud hP]; rfl
  -- bounds of the withdrawal
  have hRn : ∀ i, 0 ≤ RVal i := fun i => I.RVal_nonnegAud hP i
  have hcn : ∀ i, 0 ≤ L.cVal i := fun i => (hcpos i).le
  have hκ := L.mode.κ_pos hk
  have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
  have hpR : ∀ i, L.p i ≤ L.mode.κ k * RVal i := by
    intro i
    have hK := L.mode.Ktax_pos hk
    have hp0 := L.p_nonneg i
    have hKp : L.mode.Ktax k * L.p i ≤ RVal i := by
      have := hcov i
      have : 0 ≤ L.mode.Ktax k * L.p i := mul_nonneg hK.le hp0
      linarith
    calc L.p i = L.mode.κ k * (L.mode.Ktax k * L.p i) := by rw [← mul_assoc, hKκ, one_mul]
      _ ≤ L.mode.κ k * RVal i := mul_le_mul_of_nonneg_left hKp hκ.le
  have hcw : L.cVal w / (RVal w + L.cVal w) < L.mode.κ k := by
    have hpw : L.cVal w < L.p w := by
      rw [hp]
      have : inp.mval V w Z.toSet - L.cVal w ≤ |inp.mval V w Z.toSet - L.cVal w| := le_abs_self _
      linarith
    rw [div_lt_iff₀ (hBpos w)]
    have := hpR w
    have := hRn w
    have := mul_nonneg hκ.le (hcn w)
    nlinarith
  have hci : ∀ i, L.cVal i ≤ (L.mode.κ k + L.mode.ω k) * (RVal i + L.cVal i) := by
    intro i
    have h1 := (abs_lt.mp (hshare i w)).2
    have h2 : L.cVal i / (RVal i + L.cVal i) < L.mode.κ k + L.mode.ω k := by linarith
    rw [div_lt_iff₀ (hBpos i)] at h2
    linarith
  have hZi : ∀ i, inp.mval V i Z.toSet ≤
      (2 * L.mode.κ k + L.mode.ω k) * (RVal i + L.cVal i) := by
    intro i
    have h1 : inp.mval V i Z.toSet - L.cVal i ≤ L.p i := by rw [hp]; exact le_abs_self _
    have h2 := hpR i
    have h3 := hci i
    have h4 : L.mode.κ k * RVal i ≤ L.mode.κ k * (RVal i + L.cVal i) :=
      mul_le_mul_of_nonneg_left (by linarith [hcn i]) hκ.le
    nlinarith
  have h3 : OracleDenseProp334.C3Hyp V inp (I.savedAcct inp G' (I.poolHeld 0 0)) I.poolSlots [C]
      inp.depot Z a u (fun _ => 0) RVal (2 * L.mode.Ktax k) 0 (L.mode.ω k) := by
    refine ⟨hvalid, fun i => by rw [heff]; exact hBpos i, hPpw, ?_, ?_, List.pairwise_singleton _ _,
      ?_, subset_refl _, ?_, ?_, fun _ => le_rfl, hRn, ?_, ?_, by have := L.mode.Ktax_pos hk; positivity,
      ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · -- the held chart is the pool
      change slotListSet I.poolSlots = slotListSet (((I.npLay I.hosts.own₀ G' ++
        I.poolHeld 0 0).heldOf fun _ => 0).map WeightedSlot.slot)
      rw [Lay.heldOf_map_slot, heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _),
        heldSlots_of_held _ (I.poolHeld_held 0 0), List.nil_append,
        EncFineDecisionInput.poolHeld_slots]
    · -- `Z` is a whole slot of the depot grant
      change Z ∈ ((I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 0).filter
        (Lay.owns inp.depot)).map Prod.fst
      refine List.mem_map.mpr ⟨(Z, Sum.inl inp.depot), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · refine List.mem_append_left _ ?_
        unfold EncFineDecisionInput.npLay
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
        exact List.mem_map.mpr ⟨(Z, inp.depot), hZd, rfl⟩
      · simp [Lay.owns]
    · intro x hx
      rw [slotListSet_singleton] at hx
      rw [hpoolS, slotListSet_cons, slotListSet_singleton]
      exact Or.inr hx
    · intro i
      have hr := hshortA i
      rw [heff]
      have hZ := hZi i
      have hroom := L.mode.room_le hk
      have hτ : ypow k 22 ≤ a_tol TK.A_trial k inp.j / k := by
        rw [← xp_pow_eq]; exact a_tol_div_ge hinp hj
      have hB := hBpos i
      have hZ0 : 0 ≤ inp.mval V i Z.toSet := (V _).val_nonneg _
      have hb : (L.mode.t₀ k + 2 * L.mode.κ k + L.mode.ω k) * (RVal i + L.cVal i) ≤
          a_tol TK.A_trial k inp.j / k * (RVal i + L.cVal i) :=
        mul_le_mul_of_nonneg_right (hroom.trans hτ) hB.le
      have hτ0 : 0 ≤ a_tol TK.A_trial k inp.j / k := (yN_pos hk 22).le.trans hτ
      change _ + _ ≤ a_tol TK.A_trial k inp.j / k * (I.B i + inp.mval V i Z.toSet)
      rw [hBdef] at hr ⊢
      nlinarith
    · intro i
      rw [hpoolv, hcv]; ring
    · intro i; rw [hcv]; exact hcpos i
    · rw [hcv]; exact haZ
    · intro i; rw [hcv, ← hp]; exact hcov i
    · intro i _; simp
    · intro i j _ _
      rw [hpoolv, hpoolv, hcv, hcv]
      exact (hshare i j).le
    · rw [mul_inv, Ktax_inv]
      have h1 : L.mode.κ k ≤ 1 / 4 := (L.mode.κ_le hk).trans ((OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 332 by norm_num)).trans ((OracleDenseAuditF5.ypow_one_le hk).trans (by norm_num)))
      have h2 : L.mode.ω k ≤ 1 / 4 := (OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 3652 by norm_num)).trans ((OracleDenseAuditF5.ypow_one_le hk).trans (by norm_num))
      linarith
    · rw [div_eq_mul_inv, mul_inv, Ktax_inv]
      have h1 : L.mode.κ k ≤ 1 / 1000 := (L.mode.κ_le hk).trans ((OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 332 by norm_num)).trans (OracleDenseAuditF5.ypow_one_le hk))
      have h2 : L.mode.ω k ≤ 1 / 1000 := (OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 3652 by norm_num)).trans (OracleDenseAuditF5.ypow_one_le hk)
      linarith
    · rw [hcv, ← hp]; exact hatt
    · exact c3_gap2 hk L.mode
  unfold EncTwoLayouts.c3Stage
  rw [hcalZ, hC]
  refine ((OracleDenseProp334.runPropC3Failed_spec C_w hk h3).map fun o ho => ?_).mono_budget ?_
  · obtain ⟨hsem, hdone⟩ := ho
    obtain ⟨out, rfl⟩ := hdone ⟨w, by rw [hcv]; exact hw⟩
    exact hsem
  · rw [hpoolS]; simp only [List.length_cons, List.length_nil]; omega


end EncTwoLayoutsV2

end PassFacts

end LeanCubic.UpperBound.OracleEncBotAuditV2


/-! ## Part 10: After a successful withdrawal -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

section PassStage

variable {n K k : ℕ}

/-- A funded signed attainer has signal range `g = t N^{-6}` in pool units. -/
lemma signal_of_funded2 {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode) {R c z : ℝ} (hR : 0 ≤ R)
    (hf : m.Ktax k * m.t_trig k * c ≤ R) (hz : R ≤ 2 * P_wit k * m.Ktax k * |z|) :
    m.gV2 k * (R + c) ≤ |z| := by
  have hκ := m.κ_pos hk
  have hKκ : m.κ k * m.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
  have htc : m.t_trig k * c ≤ m.κ k * R := by
    have h1 := mul_le_mul_of_nonneg_left hf hκ.le
    calc m.t_trig k * c = m.κ k * m.Ktax k * m.t_trig k * c := by rw [hKκ, one_mul]
      _ = m.κ k * (m.Ktax k * m.t_trig k * c) := by ring
      _ ≤ m.κ k * R := h1
  have htκ := m.t_le_κ hk
  have hzR : m.κ k * R ≤ 2 * P_wit k * |z| := by
    have h1 := mul_le_mul_of_nonneg_left hz hκ.le
    calc m.κ k * R ≤ m.κ k * (2 * P_wit k * m.Ktax k * |z|) := h1
      _ = 2 * P_wit k * |z| * (m.κ k * m.Ktax k) := by ring
      _ = 2 * P_wit k * |z| := by rw [hKκ, mul_one]
  have hPy := P_wit_mul k hk
  have e6 : ypow k 6 = ypow k 4 * ypow k 2 := OracleDenseAuditF5.ypow_add' k rfl
  have h2 : ypow k 2 ≤ 1 / 4 := by
    have := (OracleDenseAuditF5.ypow_anti hk (show 1 ≤ 2 by norm_num)).trans
      (OracleDenseAuditF5.ypow_one_le hk)
    linarith
  have hy6 := (yN_pos hk 6).le
  unfold EncAuditMode.gV2
  have htR : m.t_trig k * R ≤ m.κ k * R := mul_le_mul_of_nonneg_right htκ hR
  have A : m.t_trig k * ypow k 6 * (R + c) ≤ ypow k 6 * (2 * (m.κ k * R)) := by
    have : m.t_trig k * ypow k 6 * (R + c) = ypow k 6 * (m.t_trig k * R + m.t_trig k * c) := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hy6
  have B : ypow k 6 * (2 * (m.κ k * R)) ≤ ypow k 6 * (2 * (2 * P_wit k * |z|)) :=
    mul_le_mul_of_nonneg_left (by linarith) hy6
  have C : ypow k 6 * (2 * (2 * P_wit k * |z|)) = 4 * ypow k 2 * |z| := by
    rw [e6]
    calc ypow k 4 * ypow k 2 * (2 * (2 * P_wit k * |z|)) =
        4 * (P_wit k * ypow k 4) * ypow k 2 * |z| := by ring
      _ = 4 * ypow k 2 * |z| := by rw [hPy]; ring
  have D : 4 * ypow k 2 * |z| ≤ |z| := by
    have := abs_nonneg z
    nlinarith
  linarith

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

/-- What the marks guarantee about the anchor `R = anchorHost.prefixAt xR` and its attaining
row `u` of kind `kind`. -/
structure MarkFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (w : EncWitness k) (xR : ℝ) (u : Fin k) (kind : AttKind) (xf yf : Fin n → ℝ) : Prop where
  wit : L.IsWit w
  cov1 : ∀ i, L.τ1 inp i ≤ inp.mval V i (L.anchorHost.prefixAt xR).toSet
  pos : 0 < inp.mval V u (L.anchorHost.prefixAt xR).toSet
  fit : inp.mval V u (L.anchorHost.prefixAt xR).toSet ≤
    L.Fsh / (200 * k) * inp.mval V u inp.W_slot.toSet
  signedF : kind = .signed → ∃ a0, w = L.wit a0 ∧ max (L.b_err inp a0) (L.p a0) < L.D_err a0 ∧
    (∀ i, xf (inp.reader i) = inp.mval V i (L.wit a0).X.toSet) ∧
    (∀ i, yf (inp.reader i) = inp.mval V i (L.wit a0).Y.toSet) ∧
    (∀ i, L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤
      inp.mval V i (L.anchorHost.prefixAt xR).toSet) ∧
    (L.mode.Ktax k * L.mode.t_trig k * L.cVal u ≤ inp.mval V u (L.anchorHost.prefixAt xR).toSet →
      inp.mval V u (L.anchorHost.prefixAt xR).toSet ≤
        2 * P_wit k * L.mode.Ktax k * |yf (inp.reader u) - xf (inp.reader u)|)
  calibF : kind = .calib → w = L.wit0 ∧
    inp.mval V u (L.anchorHost.prefixAt xR).toSet = 2 * L.mode.Ktax k * L.p u
  priceF : kind = .price → w = L.wit0 ∧
    inp.mval V u (L.anchorHost.prefixAt xR).toSet = 2 * L.mode.Ktax k * L.b_err inp u

/-- **The funded signed exchange.** -/
theorem exchRead_spec {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp) (hk : 1 ≤ k) {a0 : Fin k} {xR : ℝ}
    {u : Fin k} {RVal : Fin k → ℝ} {shVal shNew : Fin k → Fin k → ℝ} {xf yf : Fin n → ℝ}
    {G' : Fin k → CakeSlot}
    (hR : ∀ a, RVal a = inp.mval V a (L.anchorHost.prefixAt xR).toSet)
    (hcov : ∀ a, L.τ1 inp a ≤ RVal a)
    (hsh : ∀ a s, (a, L.ord (L.wit a0).dst s) ∈ inp.G.edges →
      shVal a s = inp.mval V a (L.shG (L.wit a0).dst s).toSet)
    (hG' : IsConsecutiveShellPartition hk (L.T (L.wit a0).dst) G')
    (hshNew : ∀ a s, (a, L.ord (L.wit a0).dst s) ∈ inp.G.edges →
      shNew a s = inp.mval V a (G' s).toSet)
    (hshort : ∀ a, inp.G.rowShortfall
      ((L.passIn inp.depot (L.wit a0) (L.anchorHost.prefixAt xR) u RVal shVal (fun _ _ => 0)
        0 0 0 0 : EncFineDecisionInput n K k).A₂ shNew) (L.M_open (L.wit a0).dst) a ≤
          L.mode.t₀ k * (RVal a + L.cVal a))
    (hBpos : ∀ a, 0 < RVal a + L.cVal a)
    (hx : ∀ i, xf (inp.reader i) = inp.mval V i (L.wit a0).X.toSet)
    (hy : ∀ i, yf (inp.reader i) = inp.mval V i (L.wit a0).Y.toSet)
    (hRz : ∀ i, L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤ RVal i)
    (hbk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
      |inp.mval V i (L.wit a0).hostX.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e5 k * L.cVal i ∧
        |inp.mval V i (L.wit a0).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e5 k * L.cVal i)
    (hsig : L.mode.gV2 k * (RVal u + L.cVal u) ≤ |yf (inp.reader u) - xf (inp.reader u)|) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (12 * k + 2 * inp.activeEdges.card + 9)
      (L.exchRead inp (L.wit a0) (L.anchorHost.prefixAt xR) u RVal shVal shNew xf yf G') := by
  classical
  unfold EncTwoLayoutsV2.exchRead
  have hb1s := readAud_spec V inp (fun t => L.homeBk t 0) id
  have hb2s := readAud_spec V inp (fun t => L.homeBk t 0) (fun _ => inp.depot)
  have hc1 : ∑ s : Fin k, audCard inp (id s) ≤ k + inp.activeEdges.card := sum_audCard_le inp
  have hc2 := EncTwoLayouts.sum_audCard_const_le hinp hj₀
  refine (hb1s.bind fun b1 hb1 => hb2s.bind fun b2 hb2 =>
    (readAll_spec V inp (L.wit a0).hostX).bind fun hxf hhx =>
    (readAll_spec V inp (L.wit a0).hostY).bind
      (q₂ := 8 * k + inp.activeEdges.card + 9) fun hyf hhy => ?_).mono_budget ?_
  · set I' : EncFineDecisionInput n K k := L.passIn inp.depot (L.wit a0)
      (L.anchorHost.prefixAt xR) u RVal shVal
      (fun a t => if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))
      (fun a => hxf (inp.reader a) - xf (inp.reader a)) (fun a => xf (inp.reader a))
      (fun a => hyf (inp.reader a) - yf (inp.reader a)) (fun a => yf (inp.reader a)) with hI'
    have hP : I'.PassValidAud V inp (L.mode.κ k) :=
      L.passValid hL hk (Or.inr ⟨a0, rfl⟩) hR hsh hcov
    have hA : I'.ArmValidAud V inp (L.mode.κ k) (L.mode.e5 k) :=
      L.armValid5 hL (fun s a h => hb1 s a h) (fun s a h => hb2 s a h) hhx hhy hx hy hRz hbk hk
    have hB : ∀ a, I'.B a = RVal a + L.cVal a := fun _ => rfl
    have hh : I'.ExchHypV2 V inp j₀ hk G' shNew L.mode :=
      ⟨⟨hinp, hj, hP, hG', hshNew, hshort, fun a => hBpos a⟩, hA⟩
    have hz : ∀ a, I'.z a = yf (inp.reader a) - xf (inp.reader a) := fun _ => rfl
    have hrange : ∃ i₁ i₂, L.mode.gV2 k ≤ I'.ySig i₂ - I'.ySig i₁ := by
      have hr : I'.ySig inp.r_ref = 0 := by
        unfold EncFineDecisionInput.ySig; rw [hA.ref_arms, zero_div]
      have hyu : L.mode.gV2 k ≤ |I'.ySig u| := by
        unfold EncFineDecisionInput.ySig
        rw [abs_div, hB u, abs_of_pos (hBpos u), le_div_iff₀ (hBpos u), hz]
        exact hsig
      rcases le_abs'.mp hyu with h | h
      · exact ⟨u, inp.r_ref, by rw [hr]; linarith⟩
      · exact ⟨inp.r_ref, u, by rw [hr]; linarith⟩
    have hzmax : ∀ a, |I'.ySig a| ≤ L.mode.κ k := by
      intro a
      unfold EncFineDecisionInput.ySig
      rw [abs_div, hB a, abs_of_pos (hBpos a), div_le_iff₀ (hBpos a)]
      have h1 : |I'.z a| ≤ L.mode.κ k * RVal a := hA.cover_arm a
      have h2 := L.cVal_nonneg hL.c_eq a
      have h3 := L.mode.κ_pos hk
      nlinarith
    refine (I'.exchStage_specV2 hh hrange hzmax).mono_budget ?_
    unfold EncFineDecisionInput.payQ
    have hlen : (I'.payPool).2.length ≤ 1 := I'.payPool_other_len
    have haud := sum_image_readers_le inp
    have h2 : 2 * k * ((I'.payPool).2.length + 1) ≤ 4 * k := by
      have := Nat.mul_le_mul_left (2 * k) (show (I'.payPool).2.length + 1 ≤ 2 by omega)
      omega
    generalize 2 * k * ((I'.payPool).2.length + 1) = X at h2 ⊢
    omega
  · simp only [id] at hc1 ⊢
    omega


/-- **The stage after a successful withdrawal is correct.** -/
theorem passStage_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) {w : EncWitness k} {xR : ℝ} {u : Fin k} {kind : AttKind} {xf yf : Fin n → ℝ}
    (hM : L.MarkFacts V inp w xR u kind xf yf) {RVal : Fin k → ℝ}
    (hR : ∀ a, RVal a = inp.mval V a (L.anchorHost.prefixAt xR).toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition hk (L.T w.dst) G')
    (hC4 : ∀ (A : Fin k → Fin k → ℝ) (i : Fin k) (l₁ l₂ : Fin k),
      (i, l₁) ∈ inp.G.edges → (i, l₂) ∈ inp.G.edges →
      |((A i l₁ - anchorShiftNetLoss (bankOf inp) V (L.ord w.dst) hk
          (L.anchorHost.prefixAt xR).toSet (L.shG w.dst) G' i l₁) -
          (A i l₂ - anchorShiftNetLoss (bankOf inp) V (L.ord w.dst) hk
            (L.anchorHost.prefixAt xR).toSet (L.shG w.dst) G' i l₂)) -
        (A i l₁ - A i l₂)| ≤
          12 * L.mode.θ k * (L.cVal i + (bankOf inp).normVal V i (L.anchorHost.prefixAt xR).toSet)) :
    Good C_w V inp (((14 * k + 4 * inp.activeEdges.card + 9 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j)
      (L.passStage inp w (L.anchorHost.prefixAt xR) u RVal kind xf yf G') := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  set Q4 := (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j with hQ4_def
  set R := L.anchorHost.prefixAt xR with hR_def
  unfold passStage
  have hs1 := readAud_spec V inp (L.shG w.dst) (L.ord w.dst)
  have hs2 := readAud_spec V inp G' (L.ord w.dst)
  have hc := sum_audCard_comp_le inp (L.ord w.dst)
  refine Good.mono (good_bind hs1 fun of hof => good_bind hs2
    (B := ((12 * k + 2 * inp.activeEdges.card + 9 : ℕ) : ℝ) + Q4) fun nf hnf => ?_) ?_
  rotate_left
  · have hc' : ((∑ s, audCard inp (L.ord w.dst s) : ℕ) : ℝ) ≤ (k : ℝ) + inp.activeEdges.card := by
      exact_mod_cast hc
    push_cast at hc' ⊢
    linarith
  have hsh : ∀ a s, (a, L.ord w.dst s) ∈ inp.G.edges →
      (fun a s => of s (inp.reader a)) a s = inp.mval V a (L.shG w.dst s).toSet :=
    fun a s h => hof s a h
  have hshN : ∀ a s, (a, L.ord w.dst s) ∈ inp.G.edges →
      (fun a s => nf s (inp.reader a)) a s = inp.mval V a (G' s).toSet := fun a s h => hnf s a h
  have hcov : ∀ a, L.τ1 inp a ≤ RVal a := fun a => (hM.cov1 a).trans (hR a).ge
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal
    (fun a s => of s (inp.reader a)) (fun _ _ => 0) 0 0 0 0 with hI_def
  have hP : I.PassValidAud V inp (L.mode.κ k) := L.passValid hL hk hM.wit hR hsh hcov
  have hshort : ∀ a, inp.G.rowShortfall (I.A₂ (fun a s => nf s (inp.reader a))) I.M₁ a ≤
      L.mode.t₀ k * I.B a := fun a => I.post_shortfallAud hP hk hshN hC4 a
  have hRn : ∀ a, 0 ≤ RVal a := fun a => by rw [hR]; exact (V _).val_nonneg _
  have hcn : ∀ a, 0 ≤ L.cVal a := L.cVal_nonneg hL.c_eq
  have hRu : 0 < RVal u := by rw [hR]; exact hM.pos
  have hPpw := I.poolSlots_pw hP.phys hP.R_sub
  have hpoolH : ∀ sR sC : ℝ, 0 ≤ sR → sR ≤ 1 → 0 ≤ sC → sC ≤ 1 →
      (I.savedAcct inp G' (I.poolHeld sR sC)).Valid V inp ∧
        ∀ a, (I.savedAcct inp G' (I.poolHeld sR sC)).effVal V inp a = I.B a := by
    intro sR sC h0 h1 h2 h3
    refine I.savedAcct_validAud hinp hj hP hk hG' hshN hshort _ (I.poolHeld_held sR sC) ?_ ?_ ?_
    · intro p hp
      simp only [EncFineDecisionInput.poolHeld, EncFineDecisionInput.cHeld, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨h0, h1⟩
      · cases hC : I.C_opt with
        | none => rw [hC] at hp; simp at hp
        | some C => rw [hC] at hp; simp at hp; rw [hp]; exact ⟨h2, h3⟩
    · rw [EncFineDecisionInput.poolHeld_slots]; exact hPpw
    · rw [EncFineDecisionInput.poolHeld_slots]
  have hBdef : ∀ a, I.B a = RVal a + L.cVal a := fun _ => rfl
  have hκ := L.mode.κ_pos hk
  have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
  have hK := L.mode.Ktax_pos hk
  -- a target of the first marks is at most `K_tax⁻¹ R / 2`
  have hhalf : ∀ i {x : ℝ}, x ≤ L.dem inp i → x ≤ L.mode.κ k * RVal i := by
    intro i x hx
    have h1 := (L.le_τ1 hk inp hx).trans (hcov i)
    have h2 : 2 * x = L.mode.κ k * (2 * L.mode.Ktax k * x) := by
      calc 2 * x = 2 * (L.mode.κ k * L.mode.Ktax k) * x := by rw [hKκ]; ring
        _ = L.mode.κ k * (2 * L.mode.Ktax k * x) := by ring
    have h3 : L.mode.κ k * (2 * L.mode.Ktax k * x) ≤ L.mode.κ k * RVal i :=
      mul_le_mul_of_nonneg_left h1 hκ.le
    have h4 : 0 ≤ L.mode.κ k * RVal i := mul_nonneg hκ.le (hRn i)
    linarith
  split_ifs with hnull hshr hfund
  · -- a null row on the pool
    obtain ⟨hv, heff⟩ := hpoolH 0 0 le_rfl zero_le_one le_rfl zero_le_one
    refine good_pure ⟨hv, ?_, ?_⟩ (by positivity)
    · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff, hBdef]; exact ha⟩
    · exact ⟨u, by rw [heff, hBdef]; linarith [hcn u]⟩
  · -- the reserve shares differ
    push Not at hnull
    have hBpos : ∀ a, 0 < RVal a + L.cVal a := fun a =>
      lt_of_le_of_ne (by linarith [hRn a, hcn a]) (Ne.symm (hnull a))
    obtain ⟨hv, heff⟩ := hpoolH 0 1 le_rfl zero_le_one zero_le_one le_rfl
    refine good_pure ⟨hv, fun a => by rw [heff, hBdef]; exact hBpos a, ?_⟩ (by positivity)
    have hgap' := Classical.choose_spec (Classical.choose_spec hshr)
    have hmean : ∀ a, (I.savedAcct inp G' (I.poolHeld 0 1)).effMean V inp a =
        L.cVal a / (RVal a + L.cVal a) := by
      intro a
      unfold EnclosedAccount.effMean
      rw [heff, hBdef]
      change wslotStatInt _ ((I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 1).heldOf fun _ => 0) / _ = _
      have hc := hP.c_eq a
      change L.cVal a = inp.mval V a (slotListSet I.cSlots) at hc
      rw [I.statInt_poolHeld, hc]
      unfold EnclosedLevelInput.mval
      ring
    rw [hmean, hmean]
    exact (L.mode.gap_le_ω hk).trans hgap'
  · -- a funded attainer
    push Not at hnull hshr
    have hBpos : ∀ a, 0 < RVal a + L.cVal a := fun a =>
      lt_of_le_of_ne (by linarith [hRn a, hcn a]) (Ne.symm (hnull a))
    cases kind with
    | signed =>
      -- the signed exchange
      obtain ⟨a0, hw0, hpa, hx, hy, hRz, hsig⟩ := hM.signedF rfl
      subst hw0
      have hsig' := hsig (by rw [← hR]; exact hfund)
      rw [← hR] at hsig'
      have hbk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
          |inp.mval V i (L.wit a0).hostX.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
              L.mode.e5 k * L.cVal i ∧
            |inp.mval V i (L.wit a0).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
              L.mode.e5 k * L.cVal i := by
        rcases hL.wit_bk a0 hpa with h0 | h0
        · exfalso
          have hz := h0 u
          unfold EncTwoLayouts.zOf at hz
          rw [← hx u, ← hy u] at hz
          rw [hz, abs_zero, mul_zero] at hsig'
          linarith
        · exact h0
      have hsignal := signal_of_funded2 hk L.mode (hRn u) hfund hsig'
      have hRz' : ∀ i, L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤ RVal i :=
        fun i => (hRz i).trans (hR i).ge
      have hspec := L.exchRead_spec hinp hj hj₀ hL hk hR hcov hsh hG' hshN hshort hBpos hx hy
        hRz' hbk hsignal
      refine good_of_spec hspec ?_
      linarith
    | calib =>
      -- the failed-calibration exit
      obtain ⟨hw0, hatt⟩ := hM.calibF rfl
      subst hw0
      have hcal : L.calPassed = false := by
        by_contra hc'
        have hpass : L.calPassed = true := by simpa using hc'
        rw [L.p_of_passed hpass, mul_zero] at hatt
        linarith [hM.pos]
      have hcovp : ∀ i, 2 * L.mode.Ktax k * L.p i ≤ RVal i := fun i =>
        (L.le_τ1 hk inp (L.p_le_dem inp i)).trans (hcov i)
      have hspec := L.c3Stage_specV2 hinp hj hL hk hP hG' hshN hshort hBpos hshr hcal hcovp
        (by rw [hR]; exact hatt)
      refine good_of_spec hspec ?_
      have h4 : ((4 * k : ℕ) : ℝ) ≤ ((12 * k + 2 * inp.activeEdges.card + 9 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      linarith
    | price =>
      -- a private-price batch of Lemma D.1
      obtain ⟨hw0, hattb⟩ := hM.priceF rfl
      subst hw0
      have h : I.PayHypV2 V inp j₀ hk G' (fun a s => nf s (inp.reader a)) L.mode :=
        ⟨hinp, hj, hP, hG', hshN, hshort, fun a => hBpos a⟩
      have hRb : RVal u = 2 * L.mode.Ktax k * L.b_err inp u := by rw [hR]; exact hattb
      obtain ⟨hglo, hghi⟩ := L.mode.price_g_bounds hk hRb hfund hRu (hcn u)
      have hspec := I.priceStage_specV2 h (C_w := C_w) hL.sv_eq
        (g := L.b_err inp u / (RVal u + L.cVal u)) rfl hglo (hghi.trans (by linarith))
      refine good_of_spec hspec ?_
      have hlen : (I.payPool).2.length ≤ 1 := I.payPool_other_len
      have haud := sum_image_readers_le inp
      have hq : I.payQ inp + 6 ≤ 12 * k + 2 * inp.activeEdges.card + 9 := by
        unfold EncFineDecisionInput.payQ
        have h2 : 2 * k * ((I.payPool).2.length + 1) ≤ 4 * k := by
          have := Nat.mul_le_mul_left (2 * k) (show (I.payPool).2.length + 1 ≤ 2 by omega)
          omega
        generalize 2 * k * ((I.payPool).2.length + 1) = X at h2 ⊢
        omega
      have hq' : ((I.payQ inp + 6 : ℕ) : ℝ) ≤ ((12 * k + 2 * inp.activeEdges.card + 9 : ℕ) : ℝ) := by
        exact_mod_cast hq
      linarith
  · -- an unfunded attainer: the calibrated exit
    push Not at hnull hshr
    have hBpos : ∀ a, 0 < RVal a + L.cVal a := fun a =>
      lt_of_le_of_ne (by linarith [hRn a, hcn a]) (Ne.symm (hnull a))
    have huf := unfunded_facts hk L.mode hRn hBpos hshr hfund
    have hcpos : ∀ i, 0 < L.cVal i := fun i => (huf i).1
    have htκ := L.mode.κω_le_t hk
    have ht := L.mode.t_eq k
    have hsmall : ∀ i, L.mode.κ k * RVal i ≤ 4 * L.mode.t_trig k * L.cVal i := by
      intro i
      have h1 := mul_le_mul_of_nonneg_left (huf i).2 hκ.le
      have h2 := hcn i
      have e : L.mode.κ k * (2 * (L.mode.θ k + L.mode.ω k) * L.cVal i) =
          2 * (L.mode.κ k * L.mode.θ k + L.mode.κ k * L.mode.ω k) * L.cVal i := by ring
      rw [e, ← ht] at h1
      nlinarith
    have hle : ∀ i {x : ℝ}, x ≤ L.dem inp i → x ≤ 4 * L.mode.t_trig k * L.cVal i :=
      fun i x hx => (hhalf i hx).trans (hsmall i)
    have hCsome : ∃ C, L.C_opt = some C := by
      cases hC : L.C_opt with
      | none =>
          exfalso
          have h1 := hL.c_eq u
          unfold EncTwoLayouts.cSlots at h1; rw [hC] at h1
          simp only [slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty] at h1
          linarith [hcpos u]
      | some C => exact ⟨C, rfl⟩
    obtain ⟨C, hC⟩ := hCsome
    have ht4 : 4 * L.mode.t_trig k ≤ 1 / 2 := by
      have := (L.mode.t_le hk).trans ((OracleDenseAuditF5.ypow_anti hk (show 1 ≤ 415 by norm_num)).trans
        (OracleDenseAuditF5.ypow_one_le hk))
      linarith
    have hpass : L.calPassed = true := by
      by_contra hc'
      have hcal : L.calPassed = false := by simpa using hc'
      obtain ⟨Z, a, C', hZ, -, -, -, -, w', hw'⟩ := hL.cal_fail hcal
      have hp := L.p_of_failedV2 hL hcal hZ w'
      have h1 := hle w' (L.p_le_dem inp w')
      have h2 : L.cVal w' < L.p w' := by
        rw [hp]
        have : inp.mval V w' Z.toSet - L.cVal w' ≤ |inp.mval V w' Z.toSet - L.cVal w'| :=
          le_abs_self _
        linarith
      have h3 := hcpos w'
      nlinarith
    have ht0 : 0 ≤ L.mode.t_trig k := (L.mode.t_pos hk).le
    have hD : ∀ i, L.D_err i ≤ 100 * L.mode.t_trig k * L.cVal i := by
      intro i
      have h1 := hle i (L.D_le_dem inp i)
      have h3 : 0 ≤ L.mode.t_trig k * L.cVal i := mul_nonneg ht0 (hcn i)
      nlinarith
    have hb : ∀ i, L.b_err inp i ≤ 100 * L.mode.t_trig k * L.cVal i := by
      intro i
      have h1 := hle i (L.b_le_dem inp i)
      have h3 : 0 ≤ L.mode.t_trig k * L.cVal i := mul_nonneg ht0 (hcn i)
      nlinarith
    have hcal := hL.calibrated C hC hcpos hpass hD hb
    refine Good.mono hcal ?_
    have : (0 : ℝ) ≤ ((12 * k + 2 * inp.activeEdges.card + 9 : ℕ) : ℝ) := by positivity
    linarith

end EncTwoLayoutsV2

end PassStage

end LeanCubic.UpperBound.OracleEncBotAuditV2


/-! ## Part 11: Withdrawing and marking the anchor -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

lemma one_le_P_wit (k : ℕ) (hk : 1 ≤ k) : 1 ≤ P_wit k := by
  unfold P_wit
  have : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact one_le_pow₀ this

section AfterMark

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)


lemma shG_sub_W {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.Valid C_w V inp) {w : EncWitness k} (hw : L.IsWit w) (s : Fin k) :
    (L.shG w.dst s).toSet ⊆ inp.W_slot.toSet := by
  have hph := hL.wit_phys w hw
  set I0 : EncFineDecisionInput n K k := L.passIn inp.depot w L.anchorHost inp.depot
    (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 0
  have h0 : Lay.Phys inp.W_slot.toSet I0.layout₀ := hph
  rw [← h0.cover]
  refine subset_slotListSet_of_mem ?_
  rw [EncFineDecisionInput.layout₀_slots]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  exact List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩

lemma anchor_sub_W {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.Valid C_w V inp) : L.anchorHost.toSet ⊆ inp.W_slot.toSet := by
  have hph := hL.src_phys 0
  rw [← hph.cover]
  refine subset_slotListSet_of_mem ?_
  rw [EncTwoLayouts.srcLay_eq, Lay.slots_append, EncTwoLayouts.srcTail_slots]
  exact List.mem_append_right _ (List.mem_append_left _ (by simp))

/-- **Withdrawing the marked anchor is correct.** -/
theorem afterMark_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) {w : EncWitness k} {xR : ℝ} {u : Fin k} {kind : AttKind} {xf yf : Fin n → ℝ}
    (hM : L.MarkFacts V inp w xR u kind xf yf) :
    Good C_w V inp (((20 * k + 6 * inp.activeEdges.card + 9 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.afterMark inp hk w xR u kind xf yf) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  set Q4 := (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j with hQ4_def
  set R := L.anchorHost.prefixAt xR with hR_def
  unfold afterMark
  refine Good.mono (good_bind (readAll_spec V inp R) fun rf hrf =>
    good_bind (readRow_spec V (inp.reader u) (L.shG w.dst))
      (B := ((18 * k + 6 * inp.activeEdges.card + 9 : ℕ) : ℝ) + Q4) fun sf hsf => ?_) ?_
  rotate_left
  · push_cast; linarith
  have hR : ∀ a, (fun i => rf (inp.reader i)) a = inp.mval V a R.toSet := fun a => hrf a
  have hRu : rf (inp.reader u) = inp.mval V u R.toSet := hrf u
  have hsfv : ∀ s, sf s = inp.mval V u (L.shG w.dst s).toSet := fun s => hsf s
  split_ifs with hs hP
  · -- a shell grant too small for the shifts
    obtain ⟨hs1, hs2⟩ := Classical.choose_spec hs
    refine good_pure ?_ (by positivity)
    refine disc_of_shares hinp (L.shG_sub_W hL hM.wit _)
      (α := L.Fsh / k) (β := 25 * (L.Fsh / (200 * k))) (hL.shell_share w.dst _ hs1) ?_
      (gap_shell hk hL.Fsh_ge)
    rw [hsfv] at hs2
    have := hM.fit
    linarith [hRu]
  · -- the boundary shifts (Lemma C.4)
    push Not at hs
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hRpos : 0 < inp.mval V u R.toSet := hM.pos
    set I0 : EncFineDecisionInput n K k := L.passIn inp.depot w L.anchorHost inp.depot
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 0
    have h0 : Lay.Phys inp.W_slot.toSet I0.layout₀ := hL.wit_phys w hM.wit
    have hdisj : Disjoint R.toSet (L.T w.dst).toSet :=
      (I0.shell_disj_anchor h0 hk hP).symm.mono_left (L.anchorHost.prefixAt_subset xR)
    have hC4 := withdrawAnchorMemo_spec hk (bankOf inp) V inp.G (L.ord w.dst) (L.T w.dst)
      (L.shG w.dst) hP (R := R.toSet) hdisj (F := 100 * k * inp.mval V u R.toSet) (u := u)
      (θ := L.mode.θ k) (valR := fun i => rf (inp.reader i)) (c0 := L.cVal)
      (by positivity) (fun i => by rw [bankOf_normVal]; exact hR i)
      (by rw [bankOf_normVal]; exact hRpos)
      (by rw [bankOf_normVal]; field_simp; rfl)
      (fun t ht => by
        rw [bankOf_normVal]
        have h := hs t ht
        rw [hsfv, hRu] at h
        have e : 100 * (k : ℝ) * inp.mval V u R.toSet / (4 * k) = 25 * inp.mval V u R.toSet := by
          field_simp; ring
        rw [e]; exact h)
      (L.cVal_nonneg hL.c_eq) (L.mode.θ_pos hk) (L.mode.θ_le_third hk)
    have haud : ∑ l, ((inp.G.readers l).image (bankOf inp).buyerIdx).card ≤
        k + inp.activeEdges.card := sum_image_readers_le inp
    refine Good.mono (good_bind hC4 (B := ((14 * k + 4 * inp.activeEdges.card + 9 : ℕ) : ℝ) + Q4)
      fun res hres => ?_) ?_
    rotate_left
    · have h1 : ((2 * (∑ l, ((inp.G.readers l).image (bankOf inp).buyerIdx).card) + 2 * k : ℕ) : ℝ)
          ≤ ((4 * k + 2 * inp.activeEdges.card : ℕ) : ℝ) := by exact_mod_cast (by omega)
      push_cast at h1 ⊢
      linarith
    cases res with
    | failed t Q wgt i =>
      obtain ⟨hpos, hQsub, hRQ, -, hw0, hw1, -, hu, hupos, hfail, -⟩ := hres
      refine good_map (readAll_spec V inp Q) (fun qf hqf => ?_) ?_
      · have hQv : ∀ a, (fun i => qf (inp.reader i)) a = inp.mval V a Q.toSet := hqf
        simp only [bankOf_normVal] at hu hupos hfail
        have hS : SrcHyp5 V inp L.toEncTwoLayouts (oth w.dst) R Q (fun i => rf (inp.reader i))
            (fun i => qf (inp.reader i)) := by
          refine ⟨hL.src_phys _, hL.src_score _, hL.M_perfect _, fun a => ?_, hL.anchor_bk,
            hL.T_bk _, L.anchorHost.prefixAt_subset xR, ?_, hRQ, hR, hQv, hL.c_eq⟩
          · exact L.short_le hL hk (fun i => (hM.cov1 i).trans (hrf i).ge) (oth w.dst) a
          · rw [oth_oth]; exact hQsub.trans (hP.subset_shell t)
        refine L.toEncTwoLayouts.a2Outcome_sem5 hinp hj hS hk ⟨hw0, hw1⟩ (u := u) (i := i) ?_ ?_ ?_
        · rw [hqf u, hrf u]; exact hu
        · rw [hqf u]; exact hupos
        · rw [hqf i, hrf i]; exact hfail
      · have : (0 : ℝ) ≤ ((14 * k + 4 * inp.activeEdges.card + 9 : ℕ) : ℝ) := by positivity
        have h1 : ((k : ℕ) : ℝ) ≤ ((14 * k + 4 * inp.activeEdges.card + 9 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        linarith
    | passed G' =>
      obtain ⟨hG', -, hcmp⟩ := hres
      exact L.passStage_good hCw0 hinp hj hj₀ hL hk hM hR hG' hcmp
  · exact absurd (hL.shell_part w.dst hk) hP

lemma arms_sub_W {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.Valid C_w V inp) {w : EncWitness k} (hw : L.IsWit w) :
    w.X.toSet ⊆ inp.W_slot.toSet ∧ w.Y.toSet ⊆ inp.W_slot.toSet := by
  have hph := hL.wit_phys w hw
  set I0 : EncFineDecisionInput n K k := L.passIn inp.depot w L.anchorHost inp.depot
    (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 0
  have h0 : Lay.Phys inp.W_slot.toSet I0.layout₀ := hph
  constructor
  · rw [← h0.cover]
    refine subset_slotListSet_of_mem ?_
    simp [I0, EncFineDecisionInput.layout₀, EncFineDecisionInput.hostLay, Lay.slots,
      EncTwoLayouts.passIn]
  · rw [← h0.cover]
    refine subset_slotListSet_of_mem ?_
    simp [I0, EncFineDecisionInput.layout₀, EncFineDecisionInput.hostLay, Lay.slots,
      EncTwoLayouts.passIn]

/-- The arm discrepancy is a discrepancy on the working slot. -/
lemma zDisc_sem {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (hL : L.Valid C_w V inp) {a0 : Fin k}
    {wf xf yf : Fin n → ℝ} (hwf : ∀ a, wf (inp.reader a) = inp.mval V a inp.W_slot.toSet)
    (hx : ∀ a, xf (inp.reader a) = inp.mval V a (L.wit a0).X.toSet)
    (hy : ∀ a, yf (inp.reader a) = inp.mval V a (L.wit a0).Y.toSet) {i : Fin k}
    (hi : L.Fsh / (200 * k) * wf (inp.reader i) <
      L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)|) :
    (zDisc inp (L.wit a0) wf xf yf i).Sem C_w V inp := by
  obtain ⟨hXW, hYW⟩ := L.arms_sub_W hL (Or.inr ⟨a0, rfl⟩)
  have hWi := hinp.mval_pos i
  have hWr := hinp.mval_pos inp.r_ref
  have hXY := hL.wit_ref a0
  rw [hwf, hx, hy] at hi
  set Wi := inp.mval V i inp.W_slot.toSet
  set Wr := inp.mval V inp.r_ref inp.W_slot.toSet
  set Xi := inp.mval V i (L.wit a0).X.toSet
  set Yi := inp.mval V i (L.wit a0).Y.toSet
  set Xr := inp.mval V inp.r_ref (L.wit a0).X.toSet
  set Yr := inp.mval V inp.r_ref (L.wit a0).Y.toSet
  have hκ := L.mode.κ_pos hk
  have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
  have hzW : L.Fsh * L.mode.κ k / (200 * k) < |Yi - Xi| / Wi := by
    rw [lt_div_iff₀ hWi]
    have h1 := mul_lt_mul_of_pos_left hi hκ
    have e1 : L.mode.κ k * (L.Fsh / (200 * k) * Wi) = L.Fsh * L.mode.κ k / (200 * k) * Wi := by
      ring
    have e2 : L.mode.κ k * (L.mode.Ktax k * |Yi - Xi|) = |Yi - Xi| := by
      rw [← mul_assoc, hKκ, one_mul]
    rw [e1, e2] at h1
    exact h1
  have htri : |Yi - Xi| / Wi ≤ |Xi / Wi - Xr / Wr| + |Yi / Wi - Yr / Wr| := by
    have e : (Yi - Xi) / Wi = (Yi / Wi - Yr / Wr) - (Xi / Wi - Xr / Wr) := by
      rw [hXY]; field_simp; ring
    rw [← abs_of_pos hWi, ← abs_div, e]
    rw [abs_of_pos hWi]
    calc |(Yi / Wi - Yr / Wr) - (Xi / Wi - Xr / Wr)| ≤
        |Yi / Wi - Yr / Wr| + |Xi / Wi - Xr / Wr| := abs_sub _ _
      _ = _ := add_comm _ _
  have hgap := gap_z hk L.mode hL.Fsh_ge
  have hhalf : L.Fsh * L.mode.κ k / (400 * k) = (L.Fsh * L.mode.κ k / (200 * k)) / 2 := by
    field_simp; ring
  unfold zDisc
  rw [hwf, hwf, hx, hx, hy, hy]
  split_ifs with hle
  · refine ⟨hXW, ?_⟩
    rw [OracleDenseAuditF5.disc_eq]
    linarith
  · refine ⟨hYW, ?_⟩
    rw [OracleDenseAuditF5.disc_eq]
    push Not at hle
    linarith

/-- **Marking the anchor is correct.** -/
theorem markStage_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) {wf af : Fin n → ℝ}
    (hwf : ∀ a, wf (inp.reader a) = inp.mval V a inp.W_slot.toSet)
    (haf : ∀ a, af (inp.reader a) = inp.mval V a L.anchorHost.toSet)
    (hdem : ¬ ∀ i, L.dem inp i ≤ 0) :
    Good C_w V inp (((24 * k + 6 * inp.activeEdges.card + 9 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.markStage inp hk wf af) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  set Q4 := (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j with hQ4_def
  have hKpos := L.mode.Ktax_pos hk
  have hFk : ∀ i, L.τ1 inp i ≤ L.Fsh / (200 * k) * inp.mval V i inp.W_slot.toSet :=
    fun i => hL.dem_fit i
  have hP1 : 1 ≤ P_wit k := one_le_P_wit k hk
  unfold markStage
  split_ifs with h1
  · -- the anchor host is too small in some row
    have hi := Classical.choose_spec h1
    refine good_pure ?_ (by positivity)
    refine disc_of_shares hinp (L.anchor_sub_W hL) (α := L.Fsh) (β := L.Fsh / (200 * k))
      hL.anchor_share ?_ (gap_anchor hk hL.Fsh_ge)
    rw [haf] at hi
    exact hi.le.trans (hFk _)
  · push Not at h1
    have hτ : ∀ i, 0 ≤ L.τ1 inp i ∧ L.τ1 inp i ≤ inp.mval V i L.anchorHost.toSet :=
      fun i => ⟨L.τ1_nonneg hk inp i, by rw [← haf]; exact h1 i⟩
    refine Good.mono (good_bind (cutMarks_spec V inp L.anchorHost (L.τ1 inp) hτ)
      (B := ((23 * k + 6 * inp.activeEdges.card + 9 : ℕ) : ℝ) + Q4) fun x hx => ?_) ?_
    rotate_left
    · push_cast; linarith
    have hpos : ∃ i, 0 < L.τ1 inp i := by
      push Not at hdem
      obtain ⟨i, hi⟩ := hdem
      refine ⟨i, ?_⟩
      unfold τ1
      exact mul_pos (by positivity) hi
    have hu0pos : 0 < L.τ1 inp (argmaxFin hk x) := argmax_pos hk hx hpos
    have hxle : ∀ i, x i ≤ x (argmaxFin hk x) := fun i => le_argmaxFin hk x i
    have hcov1x : ∀ i, L.τ1 inp i ≤
        inp.mval V i (L.anchorHost.prefixAt (x (argmaxFin hk x))).toSet := fun i => by
      rw [← (hx i).2.2]; exact mval_prefix_mono V inp _ (hxle i) i
    have hRu0 : inp.mval V (argmaxFin hk x)
        (L.anchorHost.prefixAt (x (argmaxFin hk x))).toSet = L.τ1 inp (argmaxFin hk x) :=
      (hx (argmaxFin hk x)).2.2
    split_ifs with hD hbp
    · -- a shortfall attainer: read its witness
      have hdemD : L.dem inp (argmaxFin hk x) = L.D_err (argmaxFin hk x) := by
        unfold dem; exact max_eq_left hD.le
      refine Good.mono (good_bind (readAll_spec V inp (L.wit (argmaxFin hk x)).X) fun xf hxf =>
        good_bind (readAll_spec V inp (L.wit (argmaxFin hk x)).Y)
          (B := ((21 * k + 6 * inp.activeEdges.card + 9 : ℕ) : ℝ) + Q4) fun yf hyf => ?_) ?_
      rotate_left
      · push_cast; linarith
      split_ifs with h2 h3
      · -- the arms themselves separate a row from the reference buyer
        exact good_pure (L.zDisc_sem hinp hk hL hwf hxf hyf (Classical.choose_spec h2))
          (by positivity)
      · -- the anchor host is too small for the arm demand
        push Not at h2
        have hi := Classical.choose_spec h3
        refine good_pure ?_ (by positivity)
        refine disc_of_shares hinp (L.anchor_sub_W hL) (α := L.Fsh) (β := L.Fsh / (200 * k))
          hL.anchor_share ?_ (gap_anchor hk hL.Fsh_ge)
        rw [haf] at hi
        have := h2 (Classical.choose h3)
        rw [hwf] at this
        linarith
      · push Not at h2 h3
        have hτ2 : ∀ i, 0 ≤ L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ∧
            L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤
              inp.mval V i L.anchorHost.toSet :=
          fun i => ⟨by positivity, by rw [← haf]; exact h3 i⟩
        refine Good.mono (good_bind (cutMarks_spec V inp L.anchorHost _ hτ2)
          (B := ((20 * k + 6 * inp.activeEdges.card + 9 : ℕ) : ℝ) + Q4) fun y hy => ?_) ?_
        rotate_left
        · push_cast; linarith
        have hyle : ∀ i, y i ≤ y (argmaxFin hk y) := fun i => le_argmaxFin hk y i
        have hzcov : ∀ xR, y (argmaxFin hk y) ≤ xR → ∀ i,
            L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤
              inp.mval V i (L.anchorHost.prefixAt xR).toSet := by
          intro xR hxR i
          rw [← (hy i).2.2]
          exact mval_prefix_mono V inp _ ((hyle i).trans hxR) i
        have hzw : ∀ i, EncTwoLayouts.zOf V inp (L.wit (argmaxFin hk x)) i =
            yf (inp.reader i) - xf (inp.reader i) := by
          intro i; unfold EncTwoLayouts.zOf; rw [hxf, hyf]
        split_ifs with hyx
        · -- the first marks attain
          refine L.afterMark_good hCw0 hinp hj hj₀ hL hk
            ⟨Or.inr ⟨argmaxFin hk x, rfl⟩, hcov1x, by rw [hRu0]; exact hu0pos,
              by rw [hRu0]; exact hFk _,
              fun _ => ⟨argmaxFin hk x, rfl, hD, hxf, hyf, hzcov _ hyx, ?_⟩,
              fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
          intro hfund
          rw [hRu0] at hfund ⊢
          unfold τ1 at hfund ⊢
          rw [hdemD] at hfund ⊢
          have htc : L.mode.t_trig k * L.cVal (argmaxFin hk x) ≤ 2 * L.D_err (argmaxFin hk x) := by
            have h' : L.mode.Ktax k * (L.mode.t_trig k * L.cVal (argmaxFin hk x)) ≤
                L.mode.Ktax k * (2 * L.D_err (argmaxFin hk x)) := by linarith
            exact le_of_mul_le_mul_left h' hKpos
          have hcv := hL.wit_cover _ hD htc
          rw [hzw] at hcv
          calc 2 * L.mode.Ktax k * L.D_err (argmaxFin hk x) ≤
              2 * L.mode.Ktax k * (P_wit k * |yf (inp.reader (argmaxFin hk x)) -
                xf (inp.reader (argmaxFin hk x))|) :=
                mul_le_mul_of_nonneg_left hcv (by positivity)
            _ = _ := by ring
        · -- the arm marks attain
          push Not at hyx
          have hu2pos : 0 < L.mode.Ktax k *
              |yf (inp.reader (argmaxFin hk y)) - xf (inp.reader (argmaxFin hk y))| := by
            by_contra hle
            push Not at hle
            have h0 := (hy (argmaxFin hk y)).2.1 hle
            have := (hx (argmaxFin hk x)).1
            linarith
          have hRu2 : inp.mval V (argmaxFin hk y)
              (L.anchorHost.prefixAt (y (argmaxFin hk y))).toSet =
                L.mode.Ktax k * |yf (inp.reader (argmaxFin hk y)) -
                  xf (inp.reader (argmaxFin hk y))| := (hy (argmaxFin hk y)).2.2
          refine L.afterMark_good hCw0 hinp hj hj₀ hL hk
            ⟨Or.inr ⟨argmaxFin hk x, rfl⟩, fun i => ?_, by rw [hRu2]; exact hu2pos, ?_,
              fun _ => ⟨argmaxFin hk x, rfl, hD, hxf, hyf, hzcov _ le_rfl, ?_⟩,
              fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
          · rw [← (hx i).2.2]
            exact mval_prefix_mono V inp _ ((hxle i).trans hyx.le) i
          · rw [hRu2]
            have := h2 (argmaxFin hk y)
            rw [hwf] at this
            exact this
          · intro _
            rw [hRu2]
            have := abs_nonneg (yf (inp.reader (argmaxFin hk y)) - xf (inp.reader (argmaxFin hk y)))
            nlinarith
    · -- a calibration attainer
      have hdemp : L.dem inp (argmaxFin hk x) = L.p (argmaxFin hk x) := by
        push Not at hD
        unfold dem
        rw [max_eq_right hbp] at hD ⊢
        exact max_eq_right hD
      refine Good.mono (L.afterMark_good (kind := .calib) (xf := wf) (yf := wf) hCw0 hinp hj hj₀
        hL hk ⟨Or.inl rfl, hcov1x, by rw [hRu0]; exact hu0pos, by rw [hRu0]; exact hFk _,
          fun h => absurd h (by simp), fun _ => ⟨rfl, ?_⟩, fun h => absurd h (by simp)⟩) ?_
      · rw [hRu0]
        unfold τ1
        rw [hdemp]
      · push_cast; linarith
    · -- a private-price attainer
      have hdemb : L.dem inp (argmaxFin hk x) = L.b_err inp (argmaxFin hk x) := by
        push Not at hD hbp
        unfold dem
        rw [max_eq_left hbp.le] at hD ⊢
        exact max_eq_right hD
      refine Good.mono (L.afterMark_good (kind := .price) (xf := wf) (yf := wf) hCw0 hinp hj hj₀
        hL hk ⟨Or.inl rfl, hcov1x, by rw [hRu0]; exact hu0pos, by rw [hRu0]; exact hFk _,
          fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => ⟨rfl, ?_⟩⟩) ?_
      · rw [hRu0]
        unfold τ1
        rw [hdemb]
      · push_cast; linarith

end EncTwoLayoutsV2

end AfterMark

end LeanCubic.UpperBound.OracleEncBotAuditV2


/-! ## Part 12: Nothing owed, the main theorem and the query budget -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

section Main

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

/-- **Nothing is owed.** -/
theorem zeroBranch_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) (hzero : ∀ i, L.dem inp i ≤ 0) :
    Good C_w V inp ((1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.zeroBranch inp) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  have hph := hL.src_phys 0
  have hD0 : ∀ i, L.D_err i ≤ 0 := fun i => (L.D_le_dem inp i).trans (hzero i)
  have hb0 : ∀ i, L.b_err inp i = 0 := fun i =>
    le_antisymm ((L.b_le_dem inp i).trans (hzero i)) (L.b_err_nonneg hL i)
  have hp0 : ∀ i, L.p i = 0 := fun i =>
    le_antisymm ((L.p_le_dem inp i).trans (hzero i)) (L.p_nonneg i)
  have hsh0 : ∀ a, inp.G.rowShortfall (L.A_open 0) (L.M_open 0) a ≤ 0 := fun a => by
    have := hL.D_ge 0 a; rw [hb0 a] at this; linarith [hD0 a]
  have hfav : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.score V (L.srcLay inp.depot 0).grantsOf a b ≤
        inp.score V (L.srcLay inp.depot 0).grantsOf a (L.M_open 0 a) := by
    intro a b hab
    have h1 := inp.G.sub_le_rowShortfall (L.A_open 0) (L.M_open 0) hab
    have h2 := hsh0 a
    rw [← hL.src_score 0 a b hab, ← hL.src_score 0 a _ (hL.M_perfect 0 a)]
    linarith
  unfold EncTwoLayouts.zeroBranch
  cases hC : L.C_opt with
  | none =>
    refine good_pure ⟨?_, hL.M_perfect 0, hfav⟩ hQ4
    have hcov := Lay.slotCover hph
    rw [EncTwoLayouts.srcLay_heldSlots] at hcov
    unfold EncTwoLayouts.cSlots at hcov
    rw [hC] at hcov
    exact hcov
  | some C =>
    simp only
    split_ifs with hnull
    · -- a null row on the reserve
      have hheld : ∀ a, inp.mval V a (slotListSet (L.srcLay inp.depot 0).heldSlots) = L.cVal a := by
        intro a; rw [EncTwoLayouts.srcLay_heldSlots, hL.c_eq]
      have hv : (acctOf (L.srcLay inp.depot 0) inp.G (L.M_open 0)).Valid V inp := by
        refine acctOf_valid V inp hk hph ?_ (subset_refl _) (hL.M_perfect 0) ?_ ?_
        · intro p hp hph'
          rw [EncTwoLayouts.srcLay_eq] at hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · rw [ownedLay_owned _ p hp] at hph'; exact absurd hph' (by simp)
            · rw [L.bk2Lay_owned _ _ p hp] at hph'; exact absurd hph' (by simp)
          · rcases List.mem_append.mp hp with hp | hp
            · simp at hp; rcases hp with rfl | rfl <;> simp [Lay.isHeld] at hph'
            · unfold EncTwoLayouts.cHeld at hp; rw [hC] at hp; simp at hp; rw [hp]; simp [Lay.statOf]
        · intro a b hab hnot; exact absurd hab hnot
        · intro a
          rw [hheld]
          have h0 : inp.G.rowShortfall (inp.score V (L.srcLay inp.depot 0).grantsOf) (L.M_open 0) a =
              inp.G.rowShortfall (L.A_open 0) (L.M_open 0) a :=
            rowShortfall_congr (hL.M_perfect 0 a) fun l hl => (hL.src_score 0 a l hl).symm
          rw [h0]
          have h1 := hsh0 a
          have hτ : 0 ≤ a_tol TK.A_trial k inp.j / k := by
            unfold a_tol N_prec; positivity
          have := L.cVal_nonneg hL.c_eq a
          nlinarith
      have heff : ∀ a, (acctOf (L.srcLay inp.depot 0) inp.G (L.M_open 0)).effVal V inp a =
          L.cVal a := by
        intro a
        change wslotEffVal _ ((L.srcLay inp.depot 0).heldOf fun _ => 0) = _
        rw [wslotEffVal_heldOf_zero _ hph.pw]
        exact hheld a
      refine good_pure ⟨hv, ?_, ⟨inp.r_ref, ?_⟩⟩ hQ4
      · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff]; exact ha⟩
      · rw [heff]; exact hL.c_ref C hC
    · -- the calibrated exit
      push Not at hnull
      have hcpos : ∀ i, 0 < L.cVal i := fun i =>
        lt_of_le_of_ne (L.cVal_nonneg hL.c_eq i) (Ne.symm (hnull i))
      have hpass : L.calPassed = true := by
        by_contra hc'
        have hcal : L.calPassed = false := by simpa using hc'
        obtain ⟨Z, a, C', hZ, -, -, -, -, w', hw'⟩ := hL.cal_fail hcal
        have hp := L.p_of_failedV2 hL hcal hZ w'
        rw [hp0 w'] at hp
        have : inp.mval V w' Z.toSet - L.cVal w' ≤ |inp.mval V w' Z.toSet - L.cVal w'| :=
          le_abs_self _
        linarith [hcpos w']
      have hD : ∀ i, L.D_err i ≤ 100 * L.mode.t_trig k * L.cVal i := by
        intro i
        have := L.mode.t_pos hk
        have := hcpos i
        have : 0 ≤ 100 * L.mode.t_trig k * L.cVal i := by positivity
        linarith [hD0 i]
      have hb : ∀ i, L.b_err inp i ≤ 100 * L.mode.t_trig k * L.cVal i := by
        intro i
        rw [hb0 i]
        have := L.mode.t_pos hk
        have := hcpos i
        positivity
      exact hL.calibrated C hC hcpos hpass hD hb

end EncTwoLayoutsV2

/-- The weight constant of the decision table. -/
noncomputable def C_w_enc_aud_v2 : ℝ := 20000

lemma C_w_enc_aud_v2_pos : 0 < C_w_enc_aud_v2 := by unfold C_w_enc_aud_v2; norm_num

/-- Explicit count of the queries before the calibrated exit. -/
noncomputable def auditQueriesV2 (inp : EnclosedLevelInput n K k) : ℕ :=
  26 * k + 6 * inp.activeEdges.card + 9

/-- **The decision table, with its explicit count.** -/
theorem runEncBotAuditV2_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    {L : EncTwoLayoutsV2 n K k} (hL : L.Valid C_w V inp) :
    Good C_w V inp ((auditQueriesV2 inp : ℝ) + (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j)
      (runEncBotAuditV2 inp L) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  unfold runEncBotAuditV2
  split_ifs with hzero
  · refine Good.mono (L.zeroBranch_good hCw0 hL hk hzero) ?_
    have : (0 : ℝ) ≤ (auditQueriesV2 inp : ℝ) := by positivity
    linarith
  · refine Good.mono (good_bind (readAll_spec V inp inp.W_slot) fun wf hwf =>
      good_bind (readAll_spec V inp L.anchorHost) fun af haf =>
        L.markStage_good hCw0 hinp hj hj₀ hL hk (fun a => hwf a) (fun a => haf a) hzero) ?_
    unfold auditQueriesV2
    push_cast
    linarith

/-- The count fits a quarter of the level budget at the last scale. -/
lemma auditQueriesV2_le_budget {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {C_w : ℝ}
    (hCw : C_w_enc_aud_v2 ≤ C_w) :
    (auditQueriesV2 inp : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set H := GlobalComplexity.levelsH K with hH
  have hTK := OracleLastEnclosed.scaleT_levelsH_le_of_large hinp.K_cutoff
  rw [← hH] at hTK
  have hkK := hinp.k_le
  set P : ℝ := (128 : ℝ) ^ (4 * H) with hP
  set T : ℝ := (GlobalComplexity.scaleT H : ℝ) with hT
  have hPpos : 0 < P := by positivity
  have hTeq : T = (128 : ℝ) ^ (5 * H) := by
    rw [hT]; unfold GlobalComplexity.scaleT; push_cast; ring
  have hPT : P ≤ T := by
    rw [hTeq, hP]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hTKr : T ≤ K := by rw [hT]; exact_mod_cast hTK
  have hPK : P ≤ K := hPT.trans hTKr
  have hW : levelWorkBudget C_w K inp.j = C_w * (K : ℝ) ^ 2 / P := by
    unfold levelWorkBudget; rw [hj, Nat.add_sub_cancel]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans hk hkK
  have hKP : (K : ℝ) ≤ (K : ℝ) ^ 2 / P := by
    rw [le_div_iff₀ hPpos, sq]
    exact mul_le_mul_of_nonneg_left hPK (by linarith)
  have hCw' : (20000 : ℝ) ≤ C_w := hCw
  have hX1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 / P := hK1.trans hKP
  have hcount : (auditQueriesV2 inp : ℝ) = 26 * k + 6 * inp.activeEdges.card + 9 := by
    unfold auditQueriesV2; push_cast; ring
  rw [hcount, hW]
  have h1 : C_w * (K : ℝ) ^ 2 / P = C_w * ((K : ℝ) ^ 2 / P) := by ring
  rw [h1]
  have hk' : (k : ℝ) ≤ (K : ℝ) ^ 2 / P := (by exact_mod_cast hkK : (k : ℝ) ≤ K).trans hKP
  have haud := hinp.audience
  rw [hj, Nat.add_sub_cancel] at haud
  have hA : GlobalComplexity.budgetA K H = (K : ℝ) ^ 2 / T := rfl
  rw [hA] at haud
  unfold C_aud at haud
  have hact : (inp.activeEdges.card : ℝ) ≤ 601 * ((K : ℝ) ^ 2 / P) :=
    haud.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hPpos hPT)
      (by norm_num))
  have h2 : 20000 * ((K : ℝ) ^ 2 / P) ≤ C_w * ((K : ℝ) ^ 2 / P) :=
    mul_le_mul_of_nonneg_right hCw' (by positivity)
  nlinarith

/-- **The `E = ∅` decision table of an enclosed last-scale call on two layouts (Lemma C.5 with
Section F.5 and Appendix D).** On a valid input, every run returns an outcome satisfying
`EnclosedLevelOutcome.Sem` within half of the level-`(H + 1)` budget, including the calibrated
exit's quarter. -/
theorem runEncBotAuditV2_spec' {n K k : ℕ} {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.Valid C_w V inp) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runEncBotAuditV2 inp L) := by
  have hCw0 : 0 ≤ C_w := C_w_enc_aud_v2_pos.le.trans hCw
  have h := runEncBotAuditV2_good hCw0 hinp hj hj₀ hL
  have hb := auditQueriesV2_le_budget hinp hj hCw
  refine SpecDep.mono h fun out q ⟨hq, hsem⟩ => ⟨?_, hsem⟩
  linarith

end Main

end LeanCubic.UpperBound.OracleEncBotAuditV2

/-! ## Part 13: The shape of the exits, and the main theorem

Every exit of the decision table other than the calibrated exit has a short held chart. A failed
reading of a payment is narrowed to one slot, so its account holds that slot and the complement
of the slot in the pool (at most `5` entries). Lemma C.3 triples the chart `R ⊔ C ⊔ Z` (`9`
entries), and the two-crop division of Lemma A.2 holds `R ⊔ Q ⊔ C` (`3` entries). These are facts
about the leaves of the query tree, whatever the replies (`AllLeaves`). -/

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open Set MeasureTheory
open scoped BigOperators

section Leaves

/-- Every leaf of a query tree satisfies `P`, whatever the replies. -/
inductive AllLeaves {n : ℕ} {α : Type} (P : α → Prop) : RWTree n α → Prop
  | pure {x : α} : P x → AllLeaves P (.pure x)
  | eval {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      (∀ r, AllLeaves P (k r)) → AllLeaves P (.eval i a b k)
  | cut {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      (∀ r, AllLeaves P (k r)) → AllLeaves P (.cut i a t k)

variable {n : ℕ}

lemma AllLeaves.bind {α β : Type} {P : β → Prop} (t : RWTree n α) {f : α → RWTree n β}
    (h : ∀ x, AllLeaves P (f x)) : AllLeaves P (t.bind f) := by
  induction t with
  | pure x => exact h x
  | eval i a b k ih => exact .eval fun r => ih r
  | cut i a t k ih => exact .cut fun r => ih r

lemma AllLeaves.map {α β : Type} {P : β → Prop} {Q : α → Prop} {t : RWTree n α} {f : α → β}
    (ht : AllLeaves Q t) (hf : ∀ x, Q x → P (f x)) : AllLeaves P (t.map f) := by
  unfold RWTree.map
  induction ht with
  | pure hx => exact .pure (hf _ hx)
  | eval _ ih => exact .eval fun r => ih r
  | cut _ ih => exact .cut fun r => ih r

lemma AllLeaves.map' {α β : Type} {P : β → Prop} (t : RWTree n α) {f : α → β}
    (hf : ∀ x, P (f x)) : AllLeaves P (t.map f) := by
  unfold RWTree.map
  exact AllLeaves.bind t fun x => .pure (hf x)

lemma AllLeaves.mono {α : Type} {P Q : α → Prop} {t : RWTree n α} (h : AllLeaves P t)
    (hPQ : ∀ x, P x → Q x) : AllLeaves Q t := by
  induction h with
  | pure hx => exact .pure (hPQ _ hx)
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

/-- A specification and a property of all leaves combine. -/
lemma specDep_and_leaves {α : Type} {V : Fin n → CakeValuation} {post : α → ℕ → Prop}
    {P : α → Prop} {t : RWTree n α} (hs : SpecDep V post t) (hl : AllLeaves P t) :
    SpecDep V (fun x m => post x m ∧ P x) t := by
  induction hs with
  | pure hp =>
      cases hl with
      | pure hx => exact .pure ⟨hp, hx⟩
  | eval ha0 hab hb1 _ ih =>
      cases hl with
      | eval hk => exact .eval ha0 hab hb1 (ih (hk _))
  | cut ha0 ha1 ht0 ht1 _ ih =>
      cases hl with
      | cut hk => exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hk b)

end Leaves

section Shape

variable {n K k : ℕ}

/-- **The shape of an exit**: an early division holds a chart of at most `10` entries. -/
def ExitShape (out : EnclosedLevelOutcome k) : Prop :=
  ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ 10

lemma exitShape_div {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (h : acct.E.length ≤ 10) : ExitShape (.earlyDivision acct kind) := by
  intro a b he
  cases he
  exact h

lemma exitShape_completed (g : Fin k → List CakeSlot) (M : Fin k ≃ Fin k) :
    ExitShape (.completed g M) := by
  intro a b he; cases he

lemma exitShape_continued (g : Fin k → List CakeSlot) (T : CakeSlot)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (A : Fin k → Fin k → ℝ) :
    ExitShape (.continued g T G M A) := by
  intro a b he; cases he

lemma exitShape_disc (D : CakeSlot) (i₁ i₂ : Fin k) : ExitShape (.discrepancy D i₁ i₂) := by
  intro a b he; cases he

lemma exitShape_dummy : ExitShape (dummyOut : EnclosedLevelOutcome k) :=
  exitShape_completed _ _

lemma length_heldOf (L : Lay k) (f : Fin k → ℝ) : (L.heldOf f).length = L.heldSlots.length := by
  simp [Lay.heldOf, Lay.heldSlots]

lemma acctOf_E_length (L : Lay k) (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) :
    (acctOf L G M).E.length = L.heldSlots.length :=
  length_heldOf L _

lemma length_minusList (Ts : List CakeSlot) (S : CakeSlot) :
    (SlotCut.minusList Ts S).length = 2 * Ts.length := by
  induction Ts with
  | nil => simp [SlotCut.minusList]
  | cons T rest ih =>
      unfold SlotCut.minusList at ih ⊢
      rw [List.flatMap_cons, List.length_append, ih]
      simp [SlotCut.minus]
      ring

lemma payLay_heldSlots (grs : Fin k → List CakeSlot) (tail : CakeSlot) :
    (payLay grs tail).heldSlots = [tail] := by
  unfold payLay Lay.heldSlots
  rw [List.filter_append, List.filter_eq_nil_iff.mpr]
  · rfl
  · intro p hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨t', -, S, -, rfl⟩ := hp
    simp [Lay.isHeld]

namespace EncFineDecisionInputV2

variable (I : EncFineDecisionInput n K k) (inp : EnclosedLevelInput n K k)

lemma cSlots_length_le : I.cSlots.length ≤ 1 := by
  unfold EncFineDecisionInput.cSlots
  cases I.C_opt <;> simp

lemma poolSlots_length_le : I.poolSlots.length ≤ 2 := by
  have := cSlots_length_le I
  simp only [EncFineDecisionInput.poolSlots, List.length_cons]
  omega

lemma savedAcct_E_length (G' : Fin k → CakeSlot) {H : Lay k}
    (hH : ∀ p ∈ H, Lay.isHeld p = true) :
    (I.savedAcct inp G' H).E.length = H.length := by
  unfold EncFineDecisionInput.savedAcct
  rw [acctOf_E_length, heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _),
    heldSlots_of_held _ hH, List.nil_append]
  simp [Lay.slots]

lemma pieceHeld_single_length (S : CakeSlot) : (I.pieceHeld [S]).length ≤ 5 := by
  have h1 : (I.pieceHeld [S]).length = (I.pieceHeld [S]).slots.length := by simp [Lay.slots]
  rw [h1, EncFineDecisionInput.pieceHeld_slots, List.length_append]
  have h2 : (SlotCut.complement I.poolSlots [S]).length = 2 * I.poolSlots.length := by
    simp only [SlotCut.complement, List.foldl_cons, List.foldl_nil]
    exact length_minusList _ _
  rw [h2]
  have := poolSlots_length_le I
  simp only [List.length_singleton]
  omega

lemma poolHeld_length (sR sC : ℝ) : (I.poolHeld sR sC).length ≤ 2 := by
  have h1 : (I.poolHeld sR sC).length = (I.poolHeld sR sC).slots.length := by simp [Lay.slots]
  rw [h1, EncFineDecisionInput.poolHeld_slots]
  exact poolSlots_length_le I

variable {P : EnclosedLevelOutcome k → Prop} (hP : ∀ out, ExitShape out → P out)
include hP

lemma narrowDisc_leaves (G' : Fin k → CakeSlot) (piece : List CakeSlot) (i₁ i₂ : Fin k) :
    AllLeaves P (I.narrowDiscV2 inp G' piece i₁ i₂) := by
  unfold EncFineDecisionInput.narrowDiscV2
  refine AllLeaves.map' _ fun res => hP _ (exitShape_div ?_)
  rw [savedAcct_E_length I inp G' (I.pieceHeld_held _)]
  have := pieceHeld_single_length I res.1
  omega

lemma payV2_leaves (hk : 0 < k) (G' : Fin k → CakeSlot) (p : Fin k → ℝ) (hh τ' : ℝ)
    {onVer : (Fin k → List CakeSlot) → CakeSlot → (Fin k → Fin k → ℝ) → EnclosedLevelOutcome k}
    (hver : ∀ grs tail ogv, P (onVer grs tail ogv)) :
    AllLeaves P (I.payV2 inp hk G' p hh τ' onVer) := by
  unfold EncFineDecisionInput.payV2
  refine AllLeaves.bind _ fun out => ?_
  cases out with
  | verified grs tail ogv tv => exact .pure (hver grs tail ogv)
  | discrepant piece pv i₁ i₂ => exact narrowDisc_leaves I inp hP G' piece i₁ i₂

open Classical in
lemma exchStage_leaves (g : ℝ) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) :
    AllLeaves P (I.exchStageV2 inp g G' shNew) := by
  unfold EncFineDecisionInput.exchStageV2
  split_ifs with hk hMne hconn hex
  · unfold EncFineDecisionInput.exchBranchV2 EncFineDecisionInput.exchPayV2
    exact payV2_leaves I inp hP hk _ _ _ _ fun _ _ _ => hP _ (exitShape_continued _ _ _ _ _)
  · exact .pure (hP _ (exitShape_completed _ _))
  · unfold EncFineDecisionInput.graphBranchV2 EncFineDecisionInput.graphPayV2
    refine payV2_leaves I inp hP hk _ _ _ _ fun grs tail _ => hP _ (exitShape_div ?_)
    rw [acctOf_E_length, heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _),
      payLay_heldSlots]
    simp
  · exact .pure (hP _ (exitShape_completed _ _))
  · exact .pure (hP _ (exitShape_completed _ _))

open Classical in
lemma priceStage_leaves (c : Fin inp.numCls) (g : ℝ) (G' : Fin k → CakeSlot)
    (shNew : Fin k → Fin k → ℝ) :
    AllLeaves P (I.priceStageV2 inp c g G' shNew) := by
  unfold EncFineDecisionInput.priceStageV2
  split_ifs with hk hMne hD
  · unfold EncFineDecisionInput.pricePayV2
    exact payV2_leaves I inp hP hk _ _ _ _ fun _ _ _ => hP _ (exitShape_continued _ _ _ _ _)
  · exact .pure (hP _ exitShape_dummy)
  · exact .pure (hP _ exitShape_dummy)
  · exact .pure (hP _ exitShape_dummy)

end EncFineDecisionInputV2

lemma length_splitFlaggedBy_false' {Title : Type} (e : CakeSlot × (Title → ℝ) × Bool)
    (he : e.2.2 = false) (X : CakeSlot) : (TK.splitFlaggedBy e X).length = 3 := by
  unfold TK.splitFlaggedBy
  rw [he]
  simp

/-- Lemma F.2 on one slot triples the chart. -/
lemma length_buildIndicatorUnspent_single {Title : Type} [Fintype Title]
    (E : List (TK.WeightedSlot Title)) (X : CakeSlot) (w m : ℝ) :
    (TK.buildIndicatorUnspent E [X] w m).length = 3 * E.length := by
  unfold TK.buildIndicatorUnspent
  simp only [List.length_map, TK.splitFlaggedByList]
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih,
      length_splitFlaggedBy_false' _ rfl, List.length_cons]
    ring

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k) (inp : EnclosedLevelInput n K k)
variable {P : EnclosedLevelOutcome k → Prop} (hP : ∀ out, ExitShape out → P out)
include hP

open Classical in
lemma a2Outcome_shape (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) :
    P (L.a2Outcome inp s R Q Rv Qv) := by
  have hlen : ∀ (res : TwoCropsRefundResult (Fin k)) (sR sQ : ℝ),
      (L.a2Acct inp s R Q res sR sQ).E.length ≤ 10 := by
    intro res sR sQ
    change ((L.a2LayS inp.depot s R Q res.titleR res.titleQ sR sQ).heldOf res.refundRate).length ≤ 10
    rw [length_heldOf, EncTwoLayouts.a2LayS_heldSlots]
    have : L.cSlots.length ≤ 1 := by unfold EncTwoLayouts.cSlots; cases L.C_opt <;> simp
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  apply hP
  unfold EncTwoLayouts.a2Outcome
  split_ifs
  · exact exitShape_div (hlen _ _ _)
  · exact exitShape_div (hlen _ _ _)
  · exact exitShape_div (hlen _ _ _)
  · exact exitShape_dummy
  · exact exitShape_dummy

lemma c3Stage_leaves (I : EncFineDecisionInput n K k) (G' : Fin k → CakeSlot) :
    AllLeaves P (L.c3Stage inp I G') := by
  unfold EncTwoLayouts.c3Stage
  split
  · rename_i Za C0 _ _
    refine AllLeaves.map (Q := fun o => ExitShape (plOut o)) ?_ fun o ho => hP _ ho
    unfold OracleDenseProp334.runPropC3Failed
    refine AllLeaves.bind _ fun zV => AllLeaves.bind _ fun cV => AllLeaves.bind _ fun bV => ?_
    have hE : ((I.savedAcct inp G' (I.poolHeld 0 0)).E ++
        [OracleDenseProp334.tailEntry Za.1]).length ≤ 3 := by
      rw [List.length_append, EncFineDecisionInputV2.savedAcct_E_length I inp G'
        (I.poolHeld_held 0 0)]
      have := EncFineDecisionInputV2.poolHeld_length I 0 0
      simp only [List.length_singleton]
      omega
    split_ifs
    · refine .pure (exitShape_div ?_)
      show (TK.buildIndicatorUnspent _ [Za.1] _ _).length ≤ 10
      rw [length_buildIndicatorUnspent_single]
      omega
    · refine .pure (exitShape_div ?_)
      show (TK.buildIndicatorUnspent _ [C0] _ _).length ≤ 10
      rw [length_buildIndicatorUnspent_single]
      omega
    · exact .pure (show ExitShape (dummyOut : EnclosedLevelOutcome k) from exitShape_dummy)
  · exact .pure (hP _ exitShape_dummy)

variable (hcal : AllLeaves P L.runCalibrated)
include hcal

omit hcal in
lemma exchRead_leaves (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal shNew : Fin k → Fin k → ℝ) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
    AllLeaves P (L.exchRead inp w R u RVal shVal shNew xf yf G') := by
  unfold exchRead
  exact AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ =>
    AllLeaves.bind _ fun _ => EncFineDecisionInputV2.exchStage_leaves _ inp hP _ _ _

lemma passStage_leaves (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (kind : AttKind) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
    AllLeaves P (L.passStage inp w R u RVal kind xf yf G') := by
  unfold passStage
  refine AllLeaves.bind _ fun of => AllLeaves.bind _ fun nf => ?_
  split_ifs
  · refine .pure (hP _ (exitShape_div ?_))
    rw [EncFineDecisionInputV2.savedAcct_E_length _ inp G' (EncFineDecisionInput.poolHeld_held _ 0 0)]
    have := EncFineDecisionInputV2.poolHeld_length
      (L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a)) (fun _ _ => 0) 0 0 0 0) 0 0
    omega
  · refine .pure (hP _ (exitShape_div ?_))
    rw [EncFineDecisionInputV2.savedAcct_E_length _ inp G' (EncFineDecisionInput.poolHeld_held _ 0 1)]
    have := EncFineDecisionInputV2.poolHeld_length
      (L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a)) (fun _ _ => 0) 0 0 0 0) 0 1
    omega
  · cases kind with
    | signed => exact L.exchRead_leaves inp hP _ _ _ _ _ _ _ _ _
    | calib => exact L.c3Stage_leaves inp hP _ _
    | price => exact EncFineDecisionInputV2.priceStage_leaves _ inp hP _ _ _ _
  · exact hcal

lemma afterMark_leaves (hk : 1 ≤ k) (w : EncWitness k) (xR : ℝ) (u : Fin k) (kind : AttKind)
    (xf yf : Fin n → ℝ) : AllLeaves P (L.afterMark inp hk w xR u kind xf yf) := by
  unfold afterMark
  refine AllLeaves.bind _ fun rf => AllLeaves.bind _ fun sf => ?_
  split_ifs with hs hP'
  · exact .pure (hP _ (exitShape_disc _ _ _))
  · refine AllLeaves.bind _ fun res => ?_
    cases res with
    | failed t Q wgt i => exact AllLeaves.map' _ fun qf => L.a2Outcome_shape inp hP _ _ _ _ _
    | passed G' => exact L.passStage_leaves inp hP hcal _ _ _ _ _ _ _ _
  · exact .pure (hP _ exitShape_dummy)

lemma markStage_leaves (hk : 1 ≤ k) (wf af : Fin n → ℝ) :
    AllLeaves P (L.markStage inp hk wf af) := by
  unfold markStage
  split_ifs with h1
  · exact .pure (hP _ (exitShape_disc _ _ _))
  · refine AllLeaves.bind _ fun x => ?_
    split_ifs with hD hbp
    · refine AllLeaves.bind _ fun xf => AllLeaves.bind _ fun yf => ?_
      split_ifs with h2 h3
      · refine .pure (hP _ ?_)
        unfold zDisc
        split_ifs
        · exact exitShape_disc _ _ _
        · exact exitShape_disc _ _ _
      · exact .pure (hP _ (exitShape_disc _ _ _))
      · refine AllLeaves.bind _ fun y => ?_
        split_ifs
        · exact L.afterMark_leaves inp hP hcal hk _ _ _ _ _ _
        · exact L.afterMark_leaves inp hP hcal hk _ _ _ _ _ _
    · exact L.afterMark_leaves inp hP hcal hk _ _ _ _ _ _
    · exact L.afterMark_leaves inp hP hcal hk _ _ _ _ _ _

end EncTwoLayoutsV2

open Classical in
/-- **Every leaf of the decision table other than the calibrated exit has the shape of an exit.**
If a property `P` holds at every leaf of the calibrated exit and at every outcome whose early
division holds at most `10` entries, it holds at every leaf of `runEncBotAuditV2`. -/
theorem runEncBotAuditV2_leaves (inp : EnclosedLevelInput n K k) (L : EncTwoLayoutsV2 n K k)
    {P : EnclosedLevelOutcome k → Prop} (hP : ∀ out, ExitShape out → P out)
    (hcal : AllLeaves P L.runCalibrated) : AllLeaves P (runEncBotAuditV2 inp L) := by
  unfold runEncBotAuditV2
  split_ifs with hzero hk
  · unfold EncTwoLayouts.zeroBranch
    split
    · exact .pure (hP _ (exitShape_completed _ _))
    · split_ifs
      · refine .pure (hP _ (exitShape_div ?_))
        rw [acctOf_E_length, EncTwoLayouts.srcLay_heldSlots]
        have : L.cSlots.length ≤ 1 := by unfold EncTwoLayouts.cSlots; cases L.C_opt <;> simp
        omega
      · exact hcal
  · exact AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ =>
      L.markStage_leaves inp hP hcal hk _ _
  · exact .pure (hP _ exitShape_dummy)

/-- **The `E = ∅` decision table of an enclosed last-scale call on two layouts, with
private-price attainers (Lemma C.5, Section F.5 and Appendix D).** On a valid input, every run
returns an outcome satisfying `EnclosedLevelOutcome.Sem` within half of the level-`(H + 1)`
budget. Moreover, any property `PostExtra` that holds at every leaf of the calibrated exit and at
every outcome of the shape `ExitShape` (an early division holds at most `10` entries) holds at
the returned outcome. -/
theorem runEncBotAuditV2_spec {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.Valid C_w V inp)
    (PostExtra : EnclosedLevelOutcome k → Prop) (hPost : ∀ out, ExitShape out → PostExtra out)
    (hcalPost : AllLeaves PostExtra L.runCalibrated) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp ∧ PostExtra out)
      (runEncBotAuditV2 inp L) :=
  (specDep_and_leaves (runEncBotAuditV2_spec' hCw V j₀ inp hj hj₀ hinp L hL)
    (runEncBotAuditV2_leaves inp L hPost hcalPost)).mono fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩

/-- **Single-slot discrepancies.** If the calibrated exit returns only short held charts, then so
does the whole decision table: every early division holds at most `10` entries. -/
theorem runEncBotAuditV2_spec_shape {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.Valid C_w V inp)
    (hcal : AllLeaves ExitShape L.runCalibrated) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp ∧ ExitShape out)
      (runEncBotAuditV2 inp L) :=
  runEncBotAuditV2_spec hCw V j₀ inp hj hj₀ hinp L hL ExitShape (fun _ h => h) hcal

end Shape

end LeanCubic.UpperBound.OracleEncBotAuditV2

namespace LeanCubic.UpperBound.OracleEncBotAuditV2

export OracleEncBotAudit (EncAuditMode EncWitness)

end LeanCubic.UpperBound.OracleEncBotAuditV2
