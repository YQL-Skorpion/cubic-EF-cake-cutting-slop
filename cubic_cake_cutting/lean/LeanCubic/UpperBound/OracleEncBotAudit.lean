import LeanCubic.UpperBound.OracleEncBotFull
import LeanCubic.UpperBound.OracleEncBotStep2
import LeanCubic.UpperBound.OracleDenseProp334
import LeanCubic.UpperBound.OracleLastOpenPay

/-!
# The enclosed last scale: the decision table on two layouts

This module runs the decision table of Lemma C.5 with Section F.5 specialized to `E = ∅`, for an
enclosed call at the last scale `j = H + 1` (`OracleDenseTypes.EnclosedLevelInput`). It starts
from the two completed layouts that the stock stage prepares (Section F.2). We want every run to
return an `EnclosedLevelOutcome` that satisfies `EnclosedLevelOutcome.Sem` within half of
`levelWorkBudget C_w K (H + 1)`, and `runEncBotAudit_spec` proves this for
`C_w ≥ C_w_enc_aud = 20000`.

`OracleEncBotStep2` proved the same table on one layout. There, a failed boundary shift had to
move the crop's shell slot to another title, so all shell slots had to be interchangeable
(`sh_sh`). Here we follow the paper. On a failed shift we return to the intact source layout,
where the anchor host and the whole shell slot `T dst` sit at the depot, and we swap each of them
with a home backup.

## The input (`EncTwoLayouts`, `EncTwoLayouts.Valid`)

Layout `a` cuts its shell slot `T a` into consecutive grants `shG a` (depot first), keeps the
anchor host and the other layout's shell slot `T (oth a)` whole at the depot, and gives every
title `t` two home backups `homeBk t 0` and `homeBk t 1`. Each layout has the exact open-edge
table `A_open a`, and the demand `D_err` covers the open shortfall of both. Layout `a` enters
twice. As a source (`srcLay a`), we need it for Lemma A.2. As a destination (the `core` of a
witness with `dst = a`), we keep it after a successful shift.

The signed witnesses come as a family `wit : Fin k → EncWitness k`, one per demanding row. The
paper extracts the witness for the row whose mark ends the anchor, and that row is known only
after the marks are cut, so the input must offer a witness for every row that may attain.
`wit_cover` asks that a funded shortfall demand keep a fixed fraction, `D_a ≤ 200 |z_a|`, and
`wit_bk` asks that a nontrivial witness have hosts interchangeable with the backups. The default
view `wit0` serves the attainers without a signed witness. In the precision mode `mode`
(Appendix G.4, `x = N^{-83}`), the constants are `θ = x`, `K_tax⁻¹ = x^4` or `x^15`, the trigger
`t = x K_tax⁻¹`, `e₀ = x t` (`lastQ` or `lastEta`), and `ω = x^{44}`.

## The decision table (`runEncBotAudit`)

1. If nothing is owed, layout `0` is a completion, or a null row divides on the reserve, or we
   call the calibrated exit.
2. Otherwise we read the working slot and the anchor host in every row and mark the anchor
   (Section F.5, (F.2)). The first marks cover `K_tax max(D_i, p_i)`. If they end at a shortfall
   attainer, we read its witness and extend the anchor to cover `K_tax |z_i|`. An excessive arm
   demand, or an anchor host too small for a demand, is a discrepancy on the working slot.
3. We check the shell room in the attaining row (otherwise a discrepancy) and shift the
   boundaries of the destination layout (Lemma C.4, `TK.withdrawAnchorMemo`).
4. A failed shift returns the two-crop division of Lemma A.2 on the source layout
   (`a2Outcome`). The anchor host moves to `titleR` and the shell slot `T dst` to `titleQ`, each
   in exchange for its own home backup, so the two moves never compete for one backup.
5. After a successful shift we read the old and the shifted shell grants, resolve null rows and
   test the reserve share (`passStage`). A funded signed attainer pays the degree-halving
   exchange (`exchRead`, `exchStageAud`), and a funded calibration attainer the failed-calibration
   exit of Lemma C.3 (`c3Stage`). An unfunded attainer calls the calibrated exit.

## Main results

* `runEncBotAudit_spec`: the verified return within `½ levelWorkBudget C_w K inp.j` queries.
* `runEncBotAudit_good`: the same with the explicit count `auditQueries` plus the quarter of the
  budget that the calibrated exit may use.
* `EncTwoLayouts.a2Outcome_sem`, `EncTwoLayouts.passStage_good`, `EncTwoLayouts.c3Stage_spec`,
  `EncTwoLayouts.exchRead_spec`, `EncTwoLayouts.afterMark_good`, `EncTwoLayouts.markStage_good`:
  the stages.

## Where this departs from the prompt

* The signed witness is a family indexed by the attaining row (see above), with a default view
  `wit0`. A single witness cannot cover the row that the marks select.
* The auxiliary demand is `p_i = |σ_i(Z) - c_i|` only after a failed calibration. A passed
  calibration needs no auxiliary demand (Lemma C.3), and then `runPropC3Failed` would decline.
* The calibrated exit is called when `C_opt = some C`, every `c_i > 0`, the calibration passed and
  `D_i ≤ 100 t c_i`. The arm differences of the unread witnesses are not bounded there.
* The main theorem also asks for `j₀ < inp.j`. The depot is then private, so reading the backups
  in its audience costs `k` queries.
* The lemmas of `OracleEncBotStep2` for the exchange stage are proved again from the parts of
  `Valid` that they use (`PassValidAud`, `ArmValidAud`), with the signal range `g = t / 400` as a
  parameter. They are declared in `OracleEncBotStep2.EncFineDecisionInput` with the suffix `Aud`,
  so that dot notation works.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotAudit

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

/-! ## Part 1: The two precision modes (Appendix G.4) -/

/-- The precision mode of the stock: comparable or fixed stock, or fine stock (Appendix G.4,
`x = N^{-83}`). -/
inductive EncAuditMode
  | compOrFixed
  | fineMode

namespace EncAuditMode

/-- Exponent of `K_tax⁻¹` as a power of `N⁻¹`: `x^4 = N^{-332}` or `x^15 = N^{-1245}`. -/
def kExp : EncAuditMode → ℕ
  | .compOrFixed => 332
  | .fineMode => 1245

lemma kExp_ge (m : EncAuditMode) : 332 ≤ m.kExp := by cases m <;> decide
lemma kExp_le (m : EncAuditMode) : m.kExp ≤ 1245 := by cases m <;> decide

/-- Tolerance `θ = x` of the boundary shifts. -/
noncomputable def θ (_m : EncAuditMode) (k : ℕ) : ℝ := ypow k 83
/-- `K_tax⁻¹`. -/
noncomputable def κ (m : EncAuditMode) (k : ℕ) : ℝ := ypow k m.kExp
/-- The tax multiplier `K_tax`. -/
noncomputable def Ktax (m : EncAuditMode) (k : ℕ) : ℝ := (m.κ k)⁻¹
/-- Funding trigger `t = x K_tax⁻¹`. -/
noncomputable def t_trig (m : EncAuditMode) (k : ℕ) : ℝ := ypow k (m.kExp + 83)
/-- Host interchangeability `e_0 = x t`: `x^6` (`lastQ`) or `x^17` (`lastEta`). -/
noncomputable def e0_bound (m : EncAuditMode) (k : ℕ) : ℝ := ypow k (m.kExp + 166)
/-- Share-range threshold `ω = x^{44}`. -/
noncomputable def ω (_m : EncAuditMode) (k : ℕ) : ℝ := ypow k 3652
/-- Guaranteed range `g = t / 400` of a funded signed signal, in pool units. -/
noncomputable def gS (m : EncAuditMode) (k : ℕ) : ℝ := m.t_trig k / 400

/-- The inherited error after a successful withdrawal, `t₀ = K_tax⁻¹ + 12 θ`. -/
noncomputable def t₀ (m : EncAuditMode) (k : ℕ) : ℝ := m.κ k + 12 * m.θ k

lemma t_eq (m : EncAuditMode) (k : ℕ) : m.t_trig k = m.κ k * m.θ k :=
  OracleDenseAuditF5.ypow_add' k rfl

lemma e0_eq (m : EncAuditMode) (k : ℕ) : m.e0_bound k = m.t_trig k * m.θ k := by
  unfold e0_bound t_trig θ; exact OracleDenseAuditF5.ypow_add' k (by omega)

end EncAuditMode

lemma e0_bound_compOrFixed (k : ℕ) :
    EncAuditMode.compOrFixed.e0_bound k = OracleLastStep1.lastQ k := by
  unfold EncAuditMode.e0_bound OracleLastStep1.lastQ OracleLastStep1.xBase
  rw [← OracleDenseAuditF5.ypow_def, ← pow_mul]
  rfl

lemma e0_bound_fineMode (k : ℕ) :
    EncAuditMode.fineMode.e0_bound k = OracleLastStep1.lastEta k := by
  unfold EncAuditMode.e0_bound OracleLastStep1.lastEta OracleLastStep1.xBase
  rw [← OracleDenseAuditF5.ypow_def, ← pow_mul]
  rfl

section Numeric

open OracleDenseAuditF5 in
lemma yN_pos {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : 0 < ypow k m := ypow_pos hk m

variable {k : ℕ} (hk : 1 ≤ k)
include hk

open OracleDenseAuditF5

lemma y_anti {a b : ℕ} (h : a ≤ b) : ypow k b ≤ ypow k a := ypow_anti hk h

lemma y_le_one (m : ℕ) : ypow k m ≤ 1 := ypow_le_one hk m

/-- `k N^{-(m+1)} = N^{-m} / 1000`. -/
lemma k_mul_y_succ (m : ℕ) : (k : ℝ) * ypow k (m + 1) = ypow k m / 1000 := by
  rw [ypow_add' k (rfl : m + 1 = m + 1), ypow_one]
  have := k_mul_y hk
  calc (k : ℝ) * (ypow k m * (N_prec k)⁻¹) = ypow k m * ((k : ℝ) * (N_prec k)⁻¹) := by ring
    _ = ypow k m / 1000 := by rw [this]; ring

/-- `k² N^{-(m+2)} ≤ N^{-m} / 10^6`. -/
lemma k2_mul_y (m : ℕ) : (k : ℝ) ^ 2 * ypow k (m + 2) = ypow k m / 1000000 := by
  have h1 := k_mul_y_succ hk (m + 1)
  have h2 := k_mul_y_succ hk m
  calc (k : ℝ) ^ 2 * ypow k (m + 2) = (k : ℝ) * ((k : ℝ) * ypow k (m + 1 + 1)) := by ring
    _ = (k : ℝ) * (ypow k (m + 1) / 1000) := by rw [h1]
    _ = ((k : ℝ) * ypow k (m + 1)) / 1000 := by ring
    _ = ypow k m / 1000000 := by rw [h2]; ring

lemma one_div_k_eq : 1 / (k : ℝ) = 1000 * ypow k 1 := by
  have h := k_mul_y hk
  rw [← ypow_one] at h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  linarith

namespace EncAuditMode

variable (m : EncAuditMode)

lemma θ_pos : 0 < m.θ k := ypow_pos hk 83
lemma θ_le_third : m.θ k ≤ 1 / 3 := θf_le_third hk
lemma θ_le_one : m.θ k ≤ 1 := θf_le_one hk
lemma κ_pos : 0 < m.κ k := ypow_pos hk _
lemma t_pos : 0 < m.t_trig k := ypow_pos hk _
lemma e0_pos : 0 < m.e0_bound k := ypow_pos hk _
lemma ω_pos : 0 < m.ω k := ypow_pos hk _
lemma gS_pos : 0 < m.gS k := by unfold gS; have := m.t_pos hk; positivity
lemma Ktax_pos : 0 < m.Ktax k := inv_pos.mpr (m.κ_pos hk)

lemma κ_le : m.κ k ≤ ypow k 332 := ypow_anti hk m.kExp_ge
lemma κ_ge : ypow k 1245 ≤ m.κ k := ypow_anti hk m.kExp_le
lemma Ktax_mul_κ : m.Ktax k * m.κ k = 1 := inv_mul_cancel₀ (m.κ_pos hk).ne'
lemma t_le : m.t_trig k ≤ ypow k 415 := ypow_anti hk (by have := m.kExp_ge; omega)
lemma t_ge : ypow k 1328 ≤ m.t_trig k := ypow_anti hk (by have := m.kExp_le; omega)
lemma e0_le : m.e0_bound k ≤ ypow k 498 := ypow_anti hk (by have := m.kExp_ge; omega)
/-- `K_tax t = θ`. -/
lemma Ktax_mul_t : m.Ktax k * m.t_trig k = m.θ k := by
  rw [m.t_eq k, ← mul_assoc, m.Ktax_mul_κ hk, one_mul]
lemma t_le_κ : m.t_trig k ≤ m.κ k := by
  rw [m.t_eq k]; exact mul_le_of_le_one_right (m.κ_pos hk).le (m.θ_le_one hk)
lemma κ_le_θ : m.κ k ≤ m.θ k := ypow_anti hk (by have := m.kExp_ge; omega)
lemma ω_le_t : m.ω k ≤ m.t_trig k := ypow_anti hk (by have := m.kExp_le; omega)
lemma ω_le_θ : m.ω k ≤ m.θ k := ypow_anti hk (by norm_num)
lemma κω_le_t : m.κ k * m.ω k ≤ m.t_trig k := by
  rw [m.t_eq k]
  exact mul_le_mul_of_nonneg_left (m.ω_le_θ hk) (m.κ_pos hk).le

/-- The A.2 floor: `θ/2` is above the residual floor `N^{-84}`. -/
lemma floor_le : (N_prec k)⁻¹ ^ TK.c_r_trial ≤ m.θ k / 2 := floor_le_half_θ hk

lemma gap_le_θ16 : (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ m.θ k / 16 := by
  rw [gGap_eq]; unfold gGap θ
  have h1 : ypow k 19000 ≤ ypow k 84 := ypow_anti hk (by norm_num)
  have h2 := ypow_succ_le hk 83
  have := ypow_pos hk 83
  linarith

lemma gap_le_ω : (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ m.ω k := by
  rw [gGap_eq]; exact ypow_anti hk (by norm_num)

lemma t₀_nonneg : 0 ≤ m.t₀ k := by
  unfold t₀; have := m.κ_pos hk; have := m.θ_pos hk; linarith

lemma t₀_le : m.t₀ k ≤ ypow k 82 := by
  unfold t₀ θ
  have h1 : m.κ k ≤ ypow k 83 := m.κ_le_θ hk
  have h2 := ypow_succ_le hk 82
  have := ypow_pos hk 83
  linarith

/-- The room of the failed-calibration exit: `t₀ + 2 K_tax⁻¹ + ω ≤ N^{-22}`. -/
lemma room_le : m.t₀ k + 2 * m.κ k + m.ω k ≤ ypow k 22 := by
  have h1 := m.t₀_le hk
  have h2 : m.κ k ≤ ypow k 82 := (m.κ_le hk).trans (ypow_anti hk (by norm_num))
  have h3 : m.ω k ≤ ypow k 82 := ypow_anti hk (by norm_num)
  have h4 := ypow_succ_le hk 81
  have h5 : ypow k 81 ≤ ypow k 22 := ypow_anti hk (by norm_num)
  have := ypow_pos hk 81
  linarith

/-- The two-crop account: `K_tax⁻¹ ≤ N^{-22} θ / 4` and `e₀ ≤ N^{-22} θ / 16`. -/
lemma a2_κ_le : m.κ k ≤ ypow k 22 * (m.θ k / 2) / 2 := by
  unfold θ
  rw [show ypow k 22 * (ypow k 83 / 2) / 2 = ypow k 105 / 4 by
    rw [ypow_add' k (show 22 + 83 = 105 by norm_num)]; ring]
  have h1 : m.κ k ≤ ypow k 106 := (m.κ_le hk).trans (ypow_anti hk (by norm_num))
  have h2 := ypow_succ_le hk 105
  have := ypow_pos hk 105
  linarith

lemma a2_e0_le : 4 * m.e0_bound k ≤ ypow k 22 * (m.θ k / 2) / 2 := by
  unfold θ
  rw [show ypow k 22 * (ypow k 83 / 2) / 2 = ypow k 105 / 4 by
    rw [ypow_add' k (show 22 + 83 = 105 by norm_num)]; ring]
  have h1 : m.e0_bound k ≤ ypow k 106 := (m.e0_le hk).trans (ypow_anti hk (by norm_num))
  have h2 := ypow_succ_le hk 105
  have := ypow_pos hk 105
  linarith

lemma gS_le_one : m.gS k ≤ 1 := by
  unfold gS; have := y_le_one hk (m.kExp + 83); unfold t_trig; linarith

/-- Host errors fit the signed exchange: `16 k² (8 e₀) ≤ g`. -/
lemma e0_small : 16 * (k : ℝ) ^ 2 * (8 * m.e0_bound k) ≤ m.gS k := by
  unfold gS
  rw [m.e0_eq k, θ]
  have h2 : ypow k 83 ≤ ypow k (81 + 2) := le_refl _
  have h3 := k2_mul_y hk 81
  have h81 := y_le_one hk 81
  have ht := m.t_pos hk
  have hk2 : (k : ℝ) ^ 2 * ypow k 83 ≤ 1 / 1000000 := by
    rw [show (83 : ℕ) = 81 + 2 by rfl, h3]; linarith
  have e : 16 * (k : ℝ) ^ 2 * (8 * (m.t_trig k * ypow k 83)) =
      128 * m.t_trig k * ((k : ℝ) ^ 2 * ypow k 83) := by ring
  rw [e]
  have : 128 * m.t_trig k * ((k : ℝ) ^ 2 * ypow k 83) ≤ 128 * m.t_trig k * (1 / 1000000) :=
    mul_le_mul_of_nonneg_left hk2 (by positivity)
  linarith

lemma k2_le_y (a : ℕ) (ha : 2 ≤ a) : (k : ℝ) ^ 2 * ypow k a ≤ 1 / 1000000 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  rw [k2_mul_y hk b]
  have := y_le_one hk b
  linarith

lemma afford_exch :
    (k : ℝ) ^ 2 * (m.t₀ k + 2 * m.κ k + 2 * (8 * m.e0_bound k) + m.gS k / (10 * k) / k) ≤
      1 / 4 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (m.t₀ k + 2 * m.κ k + 2 * (8 * m.e0_bound k) + m.gS k / (10 * k) / k) =
      3 * ((k : ℝ) ^ 2 * m.κ k) + 12 * ((k : ℝ) ^ 2 * m.θ k) +
        16 * ((k : ℝ) ^ 2 * m.e0_bound k) + m.gS k / 10 := by
    unfold t₀; field_simp; ring
  rw [e]
  have h1 : (k : ℝ) ^ 2 * m.κ k ≤ 1 / 1000000 := k2_le_y hk _ (by have := m.kExp_ge; omega)
  have h2 : (k : ℝ) ^ 2 * m.θ k ≤ 1 / 1000000 := k2_le_y hk _ (by norm_num)
  have h3 : (k : ℝ) ^ 2 * m.e0_bound k ≤ 1 / 1000000 := k2_le_y hk _ (by omega)
  have h4 := m.gS_le_one hk
  linarith

lemma afford_graph :
    (k : ℝ) ^ 2 * (m.t₀ k + m.gS k / (100 * (k : ℝ) ^ 2) / k) ≤ 1 / 4 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (m.t₀ k + m.gS k / (100 * (k : ℝ) ^ 2) / k) =
      (k : ℝ) ^ 2 * m.κ k + 12 * ((k : ℝ) ^ 2 * m.θ k) + m.gS k / (100 * k) := by
    unfold t₀; field_simp
  rw [e]
  have h1 : (k : ℝ) ^ 2 * m.κ k ≤ 1 / 1000000 := k2_le_y hk _ (by have := m.kExp_ge; omega)
  have h2 : (k : ℝ) ^ 2 * m.θ k ≤ 1 / 1000000 := k2_le_y hk _ (by norm_num)
  have h4 : m.gS k ≤ 1 / 400 := by
    unfold gS; have := y_le_one hk (m.kExp + 83); unfold t_trig; linarith
  have h5 : m.gS k / (100 * k) ≤ m.gS k := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [m.gS_pos hk]
  nlinarith

lemma ζ_div_ge : ypow k 1400 ≤ m.gS k / (100 * (k : ℝ) ^ 2) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_div, le_div_iff₀ (by positivity)]
  unfold gS
  have ht := m.t_ge hk
  have e : ypow k 1400 = ypow k 1328 * ypow k 72 := ypow_add' k (by norm_num)
  have h72 : ypow k 72 ≤ ypow k 3 := ypow_anti hk (by norm_num)
  have hk3 : (k : ℝ) ^ 3 * ypow k 3 = 1 / 1000000000 := by
    rw [← ypow_def, ← mul_pow, k_mul_y hk]; norm_num
  rw [e]
  have h1 : ypow k 1328 * ypow k 72 * (100 * (k : ℝ) ^ 2 * k) ≤
      ypow k 1328 * (100 * ((k : ℝ) ^ 3 * ypow k 3)) := by
    have : ypow k 72 * (100 * (k : ℝ) ^ 2 * k) ≤ ypow k 3 * (100 * (k : ℝ) ^ 2 * k) :=
      mul_le_mul_of_nonneg_right h72 (by positivity)
    have h0 := (ypow_pos hk 1328).le
    nlinarith
  rw [hk3] at h1
  have := ypow_pos hk 1328
  nlinarith

lemma ζ_le_hEx :
    m.gS k / (100 * (k : ℝ) ^ 2) / k ≤ m.gS k / (10 * k) / k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply div_le_div_of_nonneg_left (m.gS_pos hk).le (by positivity)
  nlinarith

end EncAuditMode

/-- The reading tolerance of a payment is above the measured gap. -/
lemma readTol_ge' {τ h r B : ℝ} (hτ : ypow k 36 ≤ τ) (hτ1 : τ ≤ 1)
    (hh : ypow k 1400 ≤ h) (hrB : B ≤ 2 * r) (hB : 0 < B) :
    (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ paymentReadTol τ (paymentRefTailFrac h r B) := by
  have hb : ypow k 1400 / 40 ≤ paymentRefTailFrac h r B := by
    unfold paymentRefTailFrac
    have h1 : ypow k 1400 ≤ 1 := y_le_one hk 1400
    have h0 := ypow_pos hk 1400
    refine le_min (le_min (by linarith) (by linarith)) ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hB]
    nlinarith
  unfold paymentReadTol
  rw [min_eq_left hτ1, gGap_eq]
  unfold gGap
  have e : ypow k 19000 ≤ ypow k 1437 := ypow_anti hk (by norm_num)
  have e2 : ypow k 1437 = ypow k 36 * ypow k 1400 * ypow k 1 := by
    rw [← ypow_add' k (rfl : 36 + 1400 = 1436), ← ypow_add' k (rfl : 1436 + 1 = 1437)]
  have h1 := ypow_one_le hk
  have h36 := ypow_pos hk 36
  have h1400 := ypow_pos hk 1400
  calc ypow k 19000 ≤ ypow k 36 * ypow k 1400 * ypow k 1 := e.trans e2.le
    _ ≤ ypow k 36 * ypow k 1400 * (1 / 400) := by
        apply mul_le_mul_of_nonneg_left (by linarith); positivity
    _ = ypow k 36 * (ypow k 1400 / 40) / 10 := by ring
    _ ≤ τ * paymentRefTailFrac h r B / 10 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hτ hb (by positivity) (h36.le.trans hτ)

end Numeric

lemma xp_pow_eq (k m : ℕ) : xp k ^ m = ypow k m := OracleDenseAuditF5.ypow_def k m

/-! ## Part 2: The two layouts -/

/-- The other layout. -/
def oth (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩

lemma oth_oth (a : Fin 2) : oth (oth a) = a := by
  apply Fin.ext; simp only [oth]; omega

/-- A signed witness `(X, Y)` (Section F.5), extracted for one demanding row, together with the
destination layout `dst` that keeps its two hosts whole at the depot. The list `core` is the rest of
that layout: every piece other than the home backups `homeBk t 0`, the two hosts, the shell grants
of `T dst`, the anchor host and the reserve. -/
structure EncWitness (k : ℕ) where
  dst : Fin 2
  core : List (CakeSlot × Fin k)
  hostX : CakeSlot
  X : CakeSlot
  hostY : CakeSlot
  Y : CakeSlot

/-- **The two completed layouts of an enclosed last-scale call** (Section F.2 at `E = ∅`).

Layout `a` cuts its shell slot `T a` into the consecutive grants `shG a` (in the order `ord a`, depot
first), keeps the anchor host whole at the depot, and keeps the other layout's shell slot
`T (oth a)` whole at the depot. Every title `t` holds two home backups `homeBk t 0` and
`homeBk t 1`. Layout `a` is described twice: as a source (`srcCore a`, used on a failed boundary
shift of the other layout) and as a destination (the `core` of a witness with `dst = a`). Both
descriptions have the exact open-edge table `A_open a`. -/
structure EncTwoLayouts (n K k : ℕ) where
  mode : EncAuditMode
  C_opt : Option CakeSlot
  cVal : Fin k → ℝ
  ord : Fin 2 → Fin k ≃ Fin k
  T : Fin 2 → CakeSlot
  shG : Fin 2 → Fin k → CakeSlot
  anchorHost : CakeSlot
  homeBk : Fin k → Fin 2 → CakeSlot
  srcCore : Fin 2 → List (CakeSlot × Fin k)
  A_open : Fin 2 → Fin k → Fin k → ℝ
  M_open : Fin 2 → Fin k ≃ Fin k
  /-- Demand of the layouts' open shortfalls and their errors. -/
  D_err : Fin k → ℝ
  /-- The witness extracted for each demanding row. -/
  wit : Fin k → EncWitness k
  /-- The destination view used when no signed witness is needed. -/
  wit0 : EncWitness k
  /-- Lemma C.3 calibration: the prefix `Z` and the calibrating row. -/
  cal_opt : Option (CakeSlot × Fin k)
  zVal : Fin k → ℝ
  calPassed : Bool
  /-- Reference share of the anchor host (`F`) and of each shell grant (`F / k`). -/
  Fsh : ℝ
  /-- The calibrated exit (paid by the stock placements). -/
  runCalibrated : RWTree n (EnclosedLevelOutcome k)

/-- An outcome that no valid run returns. -/
def dummyOut {k : ℕ} : EnclosedLevelOutcome k := .completed (fun _ => []) (Equiv.refl _)

namespace EncTwoLayouts

variable {n K k : ℕ} (L : EncTwoLayouts n K k)

/-- The reserve as a slot list. -/
def cSlots : List CakeSlot :=
  match L.C_opt with
  | some C => [C]
  | none => []

/-- The reserve, held with statistic `s`. -/
def cHeld (s : ℝ) : Lay k :=
  match L.C_opt with
  | some C => [(C, Sum.inr s)]
  | none => []

/-- Owned pieces. -/
def ownedLay (core : List (CakeSlot × Fin k)) : Lay k :=
  core.map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))

/-- The home backups, owned by `o0` and `o1`. -/
def bk2Lay (o0 o1 : Fin k → Fin k) : Lay k :=
  shLay (fun t => L.homeBk t 0) o0 ++ shLay (fun t => L.homeBk t 1) o1

/-- Layout `a` as a source: `T (oth a)` and the anchor host whole at the depot `d`. -/
def srcLay (d : Fin k) (a : Fin 2) : Lay k :=
  ownedLay (L.srcCore a) ++ L.bk2Lay id id ++
    [(L.T (oth a), (Sum.inl d : Fin k ⊕ ℝ)), (L.anchorHost, (Sum.inl d : Fin k ⊕ ℝ))] ++ L.cHeld 0

/-- The decision-table input of `OracleEncBotStep2` on the destination view of a witness, with
the anchor `R`, its attainer `u` and recorded readings. -/
def passIn (d : Fin k) (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) : EncFineDecisionInput n K k where
  core := w.core
  ord := L.ord w.dst
  d := d
  shell := L.T w.dst
  sh := L.shG w.dst
  anchorHost := L.anchorHost
  R := R
  bk := fun t => L.homeBk t 0
  rest₁ := SlotCut.minus w.hostX w.X
  X := w.X
  rest₂ := SlotCut.minus w.hostY w.Y
  Y := w.Y
  C_opt := L.C_opt
  M₁ := L.M_open w.dst
  u := u
  A₁ := L.A_open w.dst
  shVal := shVal
  bkVal := bkVal
  r₁Val := r₁
  xVal := x
  r₂Val := r₂
  yVal := y
  cVal := L.cVal
  RVal := RVal

/-- The destination view of a witness: its hosts, the backups `homeBk t 0`, the shell grants of
`T dst`, the anchor host and the reserve. -/
def witLay (d : Fin k) (w : EncWitness k) : Lay k :=
  (L.passIn d w L.anchorHost d (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 0).layout₀

/-- The witnesses of the input. -/
def IsWit (w : EncWitness k) : Prop := w = L.wit0 ∨ ∃ a, w = L.wit a

/-- Signed arm difference `z_i = σ_i(Y) - σ_i(X)` of a witness. -/
noncomputable def zOf (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (w : EncWitness k) (i : Fin k) : ℝ :=
  inp.mval V i w.Y.toSet - inp.mval V i w.X.toSet

/-- Auxiliary demand `p_i = |σ_i(Z) - c_i|` of a failed calibration (Lemma C.3), zero otherwise. -/
noncomputable def p (i : Fin k) : ℝ :=
  match L.calPassed, L.cal_opt with
  | false, some _ => |L.zVal i - L.cVal i|
  | _, _ => 0

/-- Targets of the first anchor marks: `K_tax max(D_i, p_i)`. -/
noncomputable def τ1 (i : Fin k) : ℝ := L.mode.Ktax k * max (L.D_err i) (L.p i)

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
  /-- The demand covers the open shortfall of both layouts. -/
  D_ge : ∀ a i, inp.G.rowShortfall (L.A_open a) (L.M_open a) i ≤ L.D_err i
  c_eq : ∀ i, L.cVal i = inp.mval V i (slotListSet L.cSlots)
  c_ref : ∀ C, L.C_opt = some C → 0 < L.cVal inp.r_ref
  /-- The shares of the anchor host and of the shell grants. -/
  Fsh_ge : ypow k 16000 ≤ L.Fsh
  anchor_share : L.Fsh * inp.mval V inp.r_ref inp.W_slot.toSet ≤
    inp.mval V inp.r_ref L.anchorHost.toSet
  shell_share : ∀ a (s : Fin k), 1 ≤ s.val →
    L.Fsh / k * inp.mval V inp.r_ref inp.W_slot.toSet ≤ inp.mval V inp.r_ref (L.shG a s).toSet
  /-- The demands passed the excessive-discrepancy test (Section F.5, "Funding the discrepancy"). -/
  dem_fit : ∀ i, L.mode.Ktax k * max (L.D_err i) (L.p i) ≤
    L.Fsh / (200 * k) * inp.mval V i inp.W_slot.toSet
  /-- Whole slots are interchangeable with the home backups (Section C.2). -/
  anchor_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i L.anchorHost.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
      L.mode.e0_bound k * L.cVal i
  T_bk : ∀ a i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i (L.T a).toSet - inp.mval V i (L.homeBk t 1).toSet| ≤
      L.mode.e0_bound k * L.cVal i
  /-- The witness of a funded shortfall demand retains a fixed fraction of it. -/
  wit_cover : ∀ a, L.p a < L.D_err a → L.mode.t_trig k * L.cVal a ≤ L.D_err a →
    L.D_err a ≤ 200 * |zOf V inp (L.wit a) a|
  /-- A nontrivial witness has hosts interchangeable with the home backups. -/
  wit_bk : ∀ a, L.p a < L.D_err a → (∀ i, zOf V inp (L.wit a) i = 0) ∨
    ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
      |inp.mval V i (L.wit a).hostX.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e0_bound k * L.cVal i ∧
        |inp.mval V i (L.wit a).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e0_bound k * L.cVal i
  zVal_eq : ∀ Z a, L.cal_opt = some (Z, a) → ∀ i, L.zVal i = inp.mval V i Z.toSet
  /-- A failed calibration (Lemma C.3) on a prefix `Z` whole at the depot of `wit0`. -/
  cal_fail : L.calPassed = false → ∃ Z a C, L.cal_opt = some (Z, a) ∧ L.C_opt = some C ∧
    (Z, inp.depot) ∈ L.wit0.core ∧ inp.mval V a Z.toSet = L.cVal a ∧ (∀ i, 0 < L.cVal i) ∧
    ∃ w, 2 * L.cVal w < inp.mval V w Z.toSet
  /-- The calibrated exit pays within a quarter of the budget. -/
  calibrated : ∀ C, L.C_opt = some C → (∀ i, 0 < L.cVal i) → L.calPassed = true →
    (∀ i, L.D_err i ≤ 100 * L.mode.t_trig k * L.cVal i) →
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) L.runCalibrated

end EncTwoLayouts

end LeanCubic.UpperBound.OracleEncBotAudit

/-! ## Part 3: The exchange stage with a general signal range

These are the definitions of `OracleEncBotStep2` (`exchPay`, `graphPay`, `exchBranch`,
`graphBranch`, `exchStage`) with the signal range `g` as a parameter instead of `gE k`. -/

namespace LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (I : EncFineDecisionInput n K k)

/-- Pay for the low readers `S` of `j` after installing the exchange with owners `own`. -/
noncomputable def exchPayAud (g : ℝ) (hk : 0 < k) (G' : Fin k → CakeSlot) (j : Fin k)
    (S : Finset (Fin k)) (own : Fin k ⊕ Fin 4 → Fin k) (Aabs : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (p : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (payClosedComparisonsSlot hk inp.reader (I.payPool).1 (I.payPool).2 I.B
      (max (I.RVal I.u) (I.cVal I.u)) inp.G p I.u (Equiv.refl _)
      (g / (10 * (k : ℝ)) / k) (u_cont_tol TK.T_trial K k inp.j)).map fun out =>
    match out with
    | .verified grs tail ogv _ =>
        EnclosedLevelOutcome.continued (I.npLay own G' ++ payLay grs tail).grantsOf tail
          (inp.G.filterEdges fun e => ¬ (e.2 = j ∧ e.1 ∈ S)) M (fun a b => Aabs a b + ogv a b)
    | .discrepant piece _ i₁ i₂ =>
        EnclosedLevelOutcome.earlyDivision (I.savedAcct inp G' (I.pieceHeld piece))
          (.measured i₁ i₂)

/-- The signed exchange at `j, l` in orientation `y'`, paying for the low readers `S`. -/
noncomputable def exchBranchAud (g : ℝ) (hk : 0 < k) (hMne : inp.G.perfectMatchings.Nonempty)
    (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) (j l : Fin k) (y' : Fin k → ℝ)
    (S : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  I.exchPayAud inp g hk G' j S (I.exchOwn j l y') (I.exchAbs shNew (I.exchOwn j l y'))
    (optM inp.G hMne (I.normTbl (I.exchAbs shNew (I.exchOwn j l y'))))
    (inp.G.minSubsidy (raisedTable (I.normTbl (I.exchAbs shNew (I.exchOwn j l y')))
      (S.image fun s => (s, j)) (g / (10 * (k : ℝ))))
      (optM inp.G hMne (I.normTbl (I.exchAbs shNew (I.exchOwn j l y')))))

open Classical in
/-- Pay for the pruned edges of baseline forcing loss at least `ζ = g/(100k²)` and divide. -/
noncomputable def graphBranchAud (g : ℝ) (hk : 0 < k) (hMne : inp.G.perfectMatchings.Nonempty)
    (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  I.graphPay inp hk G'
    (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew)) (g / (100 * (k : ℝ) ^ 2)))
    (optM inp.G hMne (I.normTbl (I.A₂ shNew)))
    (inp.G.minSubsidy (raisedTable (I.normTbl (I.A₂ shNew))
      (inp.G.edges.filter fun e => inp.G.HasForcingLossAtLeast hMne (I.normTbl (I.A₂ shNew))
        (g / (100 * (k : ℝ) ^ 2)) e.1 e.2) (g / (100 * (k : ℝ) ^ 2)))
      (optM inp.G hMne (I.normTbl (I.A₂ shNew))))
    (g / (100 * (k : ℝ) ^ 2) / k)

open Classical in
/-- **The exchange stage** with signal range `g` (as `OracleEncBotStep2.exchStage`). -/
noncomputable def exchStageAud (g : ℝ) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    if hMne : inp.G.perfectMatchings.Nonempty then
      if (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew))
          (g / (100 * (k : ℝ) ^ 2))).toSimpleGraph.Connected then
        if hex : ∃ (jl : Fin k × Fin k) (y' : Fin k → ℝ) (S : Finset (Fin k)),
            ExchChoiceP inp.G hMne (I.normTbl (I.A₂ shNew)) g I.ySig jl.1 jl.2 y' S then
          I.exchBranchAud inp g hk hMne G' shNew (Classical.choose hex).1
            (Classical.choose hex).2 (Classical.choose (Classical.choose_spec hex))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))
        else .pure (.completed (I.npLay I.hosts.own₀ G').grantsOf I.M₁)
      else I.graphBranchAud inp g hk hMne G' shNew
    else .pure (.completed (I.npLay I.hosts.own₀ G').grantsOf I.M₁)
  else .pure (.completed I.layout₀.grantsOf I.M₁)

end LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

namespace LeanCubic.UpperBound.OracleEncBotAudit

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 4: The protocol -/

section Protocol

variable {n K k : ℕ}

/-- Read the slots `S s` in buyer `b`'s measure, one query each. -/
noncomputable def readRow (b : Fin n) (S : Fin k → CakeSlot) : RWTree n (Fin k → ℝ) :=
  runFin k fun s => .eval b (S s).leftEnd (S s).rightEnd .pure

/-- A cut point of a prefix of `S` of value `τ` in buyer `b`'s measure (no query if `τ ≤ 0`). -/
noncomputable def cutPt (b : Fin n) (S : CakeSlot) (τ : ℝ) : RWTree n ℝ :=
  if τ ≤ 0 then .pure S.leftEnd else .cut b S.leftEnd τ .pure

/-- One mark per row on the slot `S`, with targets `τ` in the rows' measures. -/
noncomputable def cutMarks (inp : EnclosedLevelInput n K k) (S : CakeSlot) (τ : Fin k → ℝ) :
    RWTree n (Fin k → ℝ) :=
  runFin k fun i => cutPt (inp.reader i) S (τ i)

/-- A row with the latest mark. -/
noncomputable def argmaxFin (hk : 1 ≤ k) (x : Fin k → ℝ) : Fin k :=
  Classical.choose (Finset.exists_max_image Finset.univ x ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

lemma le_argmaxFin (hk : 1 ≤ k) (x : Fin k → ℝ) (i : Fin k) : x i ≤ x (argmaxFin hk x) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ x ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2
    i (Finset.mem_univ _)

/-- A discrepancy on whichever arm separates row `i` from the reference buyer more. -/
noncomputable def zDisc (inp : EnclosedLevelInput n K k) (w : EncWitness k) (wf xf yf : Fin n → ℝ)
    (i : Fin k) : EnclosedLevelOutcome k :=
  if |yf (inp.reader i) / wf (inp.reader i) - yf (inp.reader inp.r_ref) / wf (inp.reader inp.r_ref)|
      ≤ |xf (inp.reader i) / wf (inp.reader i) -
          xf (inp.reader inp.r_ref) / wf (inp.reader inp.r_ref)| then
    .discrepancy w.X i inp.r_ref
  else .discrepancy w.Y i inp.r_ref

/-- Turn a placement outcome into an enclosed outcome. -/
def plOut : OracleDenseProp334.PlOutcome k → EnclosedLevelOutcome k
  | .done o => o
  | .declined => dummyOut

/-- Owner of a home backup that leaves title `t` for the depot `d`. -/
def swapTo (d t : Fin k) : Fin k → Fin k := fun t' => if t' = t then d else t'

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k) (inp : EnclosedLevelInput n K k)

/-- The two-crop layout on the source view `s` (Lemma A.2): the anchor host moves to `tR` (its
backup `homeBk tR 0` to the depot), the whole shell slot `T (oth s)` moves to `tQ` (its backup
`homeBk tQ 1` to the depot), and the crops `R` and `Q` are held with the reserve. -/
def a2LayS (d : Fin k) (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) : Lay k :=
  ownedLay (L.srcCore s) ++ L.bk2Lay (swapTo d tR) (swapTo d tQ) ++
    ((SlotCut.minus (L.T (oth s)) Q).map fun S => (S, (Sum.inl tQ : Fin k ⊕ ℝ))) ++
    ((SlotCut.minus L.anchorHost R).map fun S => (S, (Sum.inl tR : Fin k ⊕ ℝ))) ++
    [(R, (Sum.inr sR : Fin k ⊕ ℝ)), (Q, (Sum.inr sQ : Fin k ⊕ ℝ))] ++ L.cHeld 0

/-- The two-crop account with statistics `sR, sQ`. -/
def a2Acct (s : Fin 2) (R Q : CakeSlot) (res : TwoCropsRefundResult (Fin k)) (sR sQ : ℝ) :
    EnclosedAccount k :=
  ⟨(L.a2LayS inp.depot s R Q res.titleR res.titleQ sR sQ).grantsOf,
    (L.a2LayS inp.depot s R Q res.titleR res.titleQ sR sQ).heldOf res.refundRate, inp.G, L.M_open s⟩

open Classical in
/-- **After a failed boundary shift (Lemma A.2)**: on the intact source layout `s`, refund the two
crops on `C ⊔ R ⊔ Q` and return the null or measured division. -/
noncomputable def a2Outcome (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) :
    EnclosedLevelOutcome k :=
  if hres : ∃ res, EncFineDecisionInput.A2Good inp.G (L.M_open s) Rv Qv L.cVal (L.mode.θ k) res then
    if ∃ a, L.cVal a + Rv a + Qv a = 0 then
      .earlyDivision (L.a2Acct inp s R Q (Classical.choose hres) 0 0) .null
    else if hR : ∃ a b, L.mode.θ k / 16 ≤ |Rv a / (L.cVal a + Rv a + Qv a) -
        Rv b / (L.cVal b + Rv b + Qv b)| then
      .earlyDivision (L.a2Acct inp s R Q (Classical.choose hres) 1 0)
        (.measured (Classical.choose hR) (Classical.choose (Classical.choose_spec hR)))
    else if hQ : ∃ a b, L.mode.θ k / 16 ≤ |Qv a / (L.cVal a + Rv a + Qv a) -
        Qv b / (L.cVal b + Rv b + Qv b)| then
      .earlyDivision (L.a2Acct inp s R Q (Classical.choose hres) 0 1)
        (.measured (Classical.choose hQ) (Classical.choose (Classical.choose_spec hQ)))
    else dummyOut
  else dummyOut

/-- The failed-calibration exit (Lemma C.3) on the saved account of the destination view. -/
noncomputable def c3Stage (I : EncFineDecisionInput n K k) (G' : Fin k → CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  match L.cal_opt, L.C_opt with
  | some Za, some C0 =>
      (OracleDenseProp334.runPropC3Failed inp (I.savedAcct inp G' (I.poolHeld 0 0)) I.poolSlots
        [C0] inp.depot Za.1 Za.2 I.u).map plOut
  | _, _ => .pure dummyOut

open Classical in
/-- The funded signed exchange: read the home backups and the two hosts, and run the exchange
stage with signal range `g = t / 400`. -/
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
      (fun a => hyf (inp.reader a) - yf (inp.reader a)) (fun a => yf (inp.reader a))).exchStageAud
    inp (L.mode.gS k) G' shNew

open Classical in
/-- **After a successful boundary shift**: read the old and the shifted shell grants, resolve null
rows, test the reserve share, and pay a funded signal or call the calibrated exit. -/
noncomputable def passStage (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (signed : Bool) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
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
    if signed then
      L.exchRead inp w R u RVal (fun a s => of s (inp.reader a)) (fun a s => nf s (inp.reader a))
        xf yf G'
    else L.c3Stage inp (L.passIn inp.depot w R u RVal (fun a s => of s (inp.reader a))
      (fun _ _ => 0) 0 0 0 0) G'
  else L.runCalibrated

open Classical in
/-- **The anchor is marked**: read it, check the shell room in the attaining row, and shift the
shell boundaries of the destination layout (Lemma C.4). -/
noncomputable def afterMark (hk : 1 ≤ k) (w : EncWitness k) (xR : ℝ) (u : Fin k) (signed : Bool)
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
          L.passStage inp w (L.anchorHost.prefixAt xR) u (fun i => rf (inp.reader i)) signed xf yf G'
  else .pure dummyOut

/-- **Marking the anchor (Section F.5, (F.2))**, after reading the working slot (`wf`) and the
anchor host (`af`) in every row. -/
noncomputable def markStage (hk : 1 ≤ k) (wf af : Fin n → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  if h1 : ∃ i, af (inp.reader i) < L.τ1 i then
    .pure (.discrepancy L.anchorHost (Classical.choose h1) inp.r_ref)
  else (cutMarks inp L.anchorHost L.τ1).bind fun x =>
    if L.p (argmaxFin hk x) < L.D_err (argmaxFin hk x) then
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
          L.afterMark inp hk (L.wit (argmaxFin hk x)) (x (argmaxFin hk x)) (argmaxFin hk x) true
            xf yf
        else
          L.afterMark inp hk (L.wit (argmaxFin hk x)) (y (argmaxFin hk y)) (argmaxFin hk y) true
            xf yf
    else L.afterMark inp hk L.wit0 (x (argmaxFin hk x)) (argmaxFin hk x) false wf wf

open Classical in
/-- Nothing is owed: complete layout `0`, or divide on the reserve, or call the calibrated
exit. -/
noncomputable def zeroBranch : RWTree n (EnclosedLevelOutcome k) :=
  match L.C_opt with
  | none => .pure (.completed (L.srcLay inp.depot 0).grantsOf (L.M_open 0))
  | some _ =>
      if ∃ i, L.cVal i = 0 then
        .pure (.earlyDivision (acctOf (L.srcLay inp.depot 0) inp.G (L.M_open 0)) .null)
      else L.runCalibrated

end EncTwoLayouts

open Classical in
/-- **The `E = ∅` decision table of an enclosed last-scale call (Lemma C.5, Section F.5), on two
layouts.** -/
noncomputable def runEncBotAudit (inp : EnclosedLevelInput n K k) (L : EncTwoLayouts n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if ∀ i, L.D_err i = 0 ∧ L.p i = 0 then L.zeroBranch inp
  else if hk : 1 ≤ k then
    (readAll inp inp.W_slot).bind fun wf =>
    (readAll inp L.anchorHost).bind fun af =>
    L.markStage inp hk wf af
  else .pure dummyOut

end Protocol

end LeanCubic.UpperBound.OracleEncBotAudit

/-! ## Part 5: The stage after a successful withdrawal, on a validity predicate without `sh_sh`

The lemmas of `OracleEncBotStep2` about the post-withdrawal stage and the exchange stage, proved
from the parts of `EncFineDecisionInput.Valid` that they use (`PassValidAud`, `ArmValidAud`), with
the constants of a precision mode. -/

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

/-- The parts of `Valid` used after a successful withdrawal. -/
structure PassValidAud (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (κ : ℝ) :
    Prop where
  phys : Lay.Phys inp.W_slot.toSet I.layout₀
  ord_zero : ∀ hk : 1 ≤ k, I.ord ⟨0, hk⟩ = I.d
  shell_part : ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk I.shell I.sh
  R_sub : I.R.toSet ⊆ I.anchorHost.toSet
  A₁_eq : ∀ a t, (a, t) ∈ inp.G.edges → I.A₁ a t = inp.score V I.layout₀.grantsOf a t
  shVal_eq : ∀ a s, (a, I.ord s) ∈ inp.G.edges → I.shVal a s = inp.mval V a (I.sh s).toSet
  c_eq : ∀ a, I.cVal a = inp.mval V a (slotListSet I.cSlots)
  R_eq : ∀ a, I.RVal a = inp.mval V a I.R.toSet
  M₁_perfect : inp.G.IsPerfectMatching I.M₁
  cover_short : ∀ a, I.D inp a ≤ κ * I.RVal a

/-- The parts of `Valid` used by the funded exchange. -/
structure ArmValidAud (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (κ e0 : ℝ) :
    Prop where
  bkVal_eq : ∀ a t, ((a, t) ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges) →
    I.bkVal a t = inp.mval V a (I.bk t).toSet
  r₁_eq : ∀ a, I.r₁Val a = inp.mval V a (slotListSet I.rest₁)
  x_eq : ∀ a, I.xVal a = inp.mval V a I.X.toSet
  r₂_eq : ∀ a, I.r₂Val a = inp.mval V a (slotListSet I.rest₂)
  y_eq : ∀ a, I.yVal a = inp.mval V a I.Y.toSet
  cover_arm : ∀ a, |I.z a| ≤ κ * I.RVal a
  host_bk : ∀ a t, ((a, t) ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges) →
    |I.r₁Val a + I.xVal a - I.bkVal a t| ≤ e0 * I.cVal a ∧
      |I.r₂Val a + I.yVal a - I.bkVal a t| ≤ e0 * I.cVal a
  ref_arms : I.z inp.r_ref = 0

lemma cVal_nonnegAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {κ : ℝ}
    (hP : I.PassValidAud V inp κ) (a : Fin k) : 0 ≤ I.cVal a := by
  rw [hP.c_eq]; exact (V _).val_nonneg _

lemma RVal_nonnegAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {κ : ℝ}
    (hP : I.PassValidAud V inp κ) (a : Fin k) : 0 ≤ I.RVal a := by
  rw [hP.R_eq]; exact (V _).val_nonneg _

/-- Scores after the withdrawal with the hosts at the depot. -/
lemma score_post₀Aud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {κ : ℝ}
    (hP : I.PassValidAud V inp κ) {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (H : Lay k) (hL : Lay.Phys inp.W_slot.toSet (I.npLay I.hosts.own₀ G' ++ H))
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    inp.score V (I.npLay I.hosts.own₀ G' ++ H).grantsOf a t =
      I.A₂ shNew a t + segVal (V (inp.reader a)) H t := by
  rw [score_eq_segVal V inp hL, segVal_append, segVal_npLay _ _ hP.R_sub]
  have h₀ := hP.A₁_eq a t hat
  rw [score_eq_segVal V inp hP.phys, segVal_layout₀] at h₀
  have hot : (a, I.ord (I.ord.symm t)) ∈ inp.G.edges := by simpa using hat
  have hsh := hP.shVal_eq a _ hot
  have hnew := hshNew a _ hot
  have hRv := hP.R_eq a
  unfold A₂
  rw [hsh, hnew, hRv]
  unfold EnclosedLevelInput.mval at *
  by_cases hdt : I.d = t
  · subst hdt; simp only [ite_true] at h₀ ⊢; linarith
  · have htd : ¬ t = I.d := fun h => hdt h.symm
    simp only [hdt, htd, ite_false] at h₀ ⊢; linarith

lemma hostTbl_eq_trueAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {κ e0 : ℝ} (hA : I.ArmValidAud V inp κ e0) (hpw : PW I.rest₁ ∧ PW I.rest₂) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) {a t : Fin k}
    (hat : (a, t) ∈ inp.G.edges) :
    I.hostTbl own a t = ∑ i, if own i = t then I.truePV (V (inp.reader a)) i else 0 := by
  unfold hostTbl
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rcases i with t' | i
    · change I.bkVal a t' = (V (inp.reader a)).val (I.bk t').toSet
      have hor : (a, t') ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges := by
        rcases hown t' with h' | h'
        · left; rw [← h', h]; exact hat
        · right; rw [← h', h]; exact hat
      exact hA.bkVal_eq a t' hor
    · fin_cases i
      · change I.r₁Val a = _
        rw [hA.r₁_eq]; exact val_slotListSet_of_pw _ hpw.1
      · change I.xVal a = _; rw [hA.x_eq]; rfl
      · change I.r₂Val a = _
        rw [hA.r₂_eq]; exact val_slotListSet_of_pw _ hpw.2
      · change I.yVal a = _; rw [hA.y_eq]; rfl
  · rfl



/-- **Scores after the withdrawal.** In a layout with the shifted shell, the anchor withdrawn, the
hosts owned by `own`, and a pool part `H` that is worth `extra t` to title `t`, the score of an
open edge is the recorded post-withdrawal table plus the recorded host move plus `extra`. -/
lemma score_postAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {κ e0 : ℝ}
    (hP : I.PassValidAud V inp κ) (hA : I.ArmValidAud V inp κ e0)
    {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (own : Fin k ⊕ Fin 4 → Fin k) (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d)
    (H : Lay k) (hL : Lay.Phys inp.W_slot.toSet (I.npLay own G' ++ H))
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    inp.score V (I.npLay own G' ++ H).grantsOf a t =
      I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) +
        segVal (V (inp.reader a)) H t := by
  have hpw := I.rest_pw hP.phys
  rw [score_eq_segVal V inp hL, segVal_append, segVal_npLay _ _ hP.R_sub,
    I.hostTbl_eq_trueAud hA hpw own hown hat, I.hostTbl_eq_trueAud hA hpw _ (I.own₀_home) hat,
    ← I.segVal_hostLay, ← I.segVal_hostLay]
  have h₀ := hP.A₁_eq a t hat
  rw [score_eq_segVal V inp hP.phys, segVal_layout₀] at h₀
  have hot : (a, I.ord (I.ord.symm t)) ∈ inp.G.edges := by simpa using hat
  have hsh := hP.shVal_eq a _ hot
  have hnew := hshNew a _ hot
  have hRv := hP.R_eq a
  unfold A₂
  rw [hsh, hnew, hRv]
  unfold EnclosedLevelInput.mval at *
  by_cases hdt : I.d = t
  · subst hdt; simp only [ite_true] at h₀ ⊢; linarith
  · have htd : ¬ t = I.d := fun h => hdt h.symm
    simp only [hdt, htd, ite_false] at h₀ ⊢; linarith


/-- **The withdrawal costs little in every comparison (Lemma C.4).** After a successful shift, the
post-withdrawal table has entrance shortfall at most `t₀ B_a`. -/
lemma post_shortfallAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {m : EncAuditMode} (hP : I.PassValidAud V inp (m.κ k)) (hk : 1 ≤ k) {G' : Fin k → CakeSlot}
    {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hC4 : ∀ (A : Fin k → Fin k → ℝ) (i : Fin k) (l₁ l₂ : Fin k),
      (i, l₁) ∈ inp.G.edges → (i, l₂) ∈ inp.G.edges →
      |((A i l₁ - anchorShiftNetLoss (bankOf inp) V I.ord hk I.R.toSet I.sh G' i l₁) -
          (A i l₂ - anchorShiftNetLoss (bankOf inp) V I.ord hk I.R.toSet I.sh G' i l₂)) -
        (A i l₁ - A i l₂)| ≤ 12 * m.θ k * (I.cVal i + (bankOf inp).normVal V i I.R.toSet))
    (a : Fin k) :
    inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ m.t₀ k * I.B a := by
  have hloss : ∀ l, (a, l) ∈ inp.G.edges →
      anchorShiftNetLoss (bankOf inp) V I.ord hk I.R.toSet I.sh G' a l = I.A₁ a l - I.A₂ shNew a l := by
    intro l hl
    have hot : (a, I.ord (I.ord.symm l)) ∈ inp.G.edges := by simpa using hl
    unfold anchorShiftNetLoss A₂
    rw [bankOf_normVal, bankOf_normVal, bankOf_normVal, hP.ord_zero hk,
      hP.shVal_eq a _ hot, hshNew a _ hot, hP.R_eq a]
    ring
  have hMa := hP.M₁_perfect a
  have hc : 0 ≤ I.cVal a := by rw [hP.c_eq]; exact (V _).val_nonneg _
  have hR : 0 ≤ I.RVal a := by rw [hP.R_eq]; exact (V _).val_nonneg _
  have hD := hP.cover_short a
  have hθ := m.θ_pos (show 1 ≤ k from hk)
  refine OracleLastStep2.rowShortfall_le_of_forall _ _ a
    (mul_nonneg (m.t₀_nonneg hk) (add_nonneg hR hc)) fun l hl => ?_
  have h := hC4 I.A₁ a l (I.M₁ a) hl hMa
  rw [hloss l hl, hloss _ hMa, bankOf_normVal, ← hP.R_eq] at h
  have h1 := (abs_le.mp h).2
  have h2 := inp.G.sub_le_rowShortfall I.A₁ I.M₁ hl
  unfold D at hD
  unfold EncAuditMode.t₀ B
  have h4 : m.κ k * I.RVal a ≤ m.κ k * (I.RVal a + I.cVal a) :=
    mul_le_mul_of_nonneg_left (by linarith) (m.κ_pos hk).le
  have h5 : (m.κ k + 12 * m.θ k) * (I.RVal a + I.cVal a) =
      m.κ k * (I.RVal a + I.cVal a) + 12 * m.θ k * (I.cVal a + I.RVal a) := by ring
  linarith


lemma B_eqAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {κ : ℝ}
    (hP : I.PassValidAud V inp κ)
    (a : Fin k) : I.B a = inp.mval V a (slotListSet ((I.payPool).1 :: (I.payPool).2)) := by
  rw [payPool_set, poolSlots, slotListSet_cons]
  unfold B
  rw [hP.R_eq, hP.c_eq]
  unfold EnclosedLevelInput.mval
  have hpw := I.poolSlots_pw hP.phys hP.R_sub
  unfold poolSlots at hpw
  have hd : Disjoint I.R.toSet (slotListSet I.cSlots) :=
    disjoint_slotListSet_of_forall (List.pairwise_cons.mp hpw).1
  rw [(V (inp.reader a)).val_union_disjoint hd (measurableSet_slotListSet _)]

lemma runRef_eqAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {κ : ℝ}
    (hP : I.PassValidAud V inp κ) :
    max (I.RVal I.u) (I.cVal I.u) = inp.mval V I.u (I.payPool).1.toSet := by
  unfold payPool
  have hc := hP.c_eq I.u
  unfold cSlots at hc
  cases hC : I.C_opt with
  | none =>
      rw [hC] at hc
      simp only [slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty] at hc
      rw [hc, hP.R_eq]
      exact max_eq_left ((V _).val_nonneg _)
  | some C =>
      rw [hC] at hc
      simp only [slotListSet_singleton] at hc
      simp only
      split_ifs with h
      · rw [max_eq_left h, hP.R_eq]
      · rw [max_eq_right (le_of_not_ge h), hc]

/-- **The saved account after the withdrawal.** Any partition of the pool held with statistics in
`[0, 1]`, with the post-withdrawal layout granted, is a valid account whose effective value is the
pool value. -/
theorem savedAcct_validAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {m : EncAuditMode}
    (hP : I.PassValidAud V inp (m.κ k))
    (hk : 1 ≤ k) {G' : Fin k → CakeSlot} (hG' : IsConsecutiveShellPartition hk I.shell G')
    {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ m.t₀ k * I.B a)
    (H : Lay k) (hheld : ∀ p ∈ H, Lay.isHeld p = true)
    (hstat : ∀ p ∈ H, 0 ≤ Lay.statOf p ∧ Lay.statOf p ≤ 1) (hpw : PW H.slots)
    (hU : slotListSet H.slots = slotListSet I.poolSlots) :
    (I.savedAcct inp G' H).Valid V inp ∧
      ∀ a, (I.savedAcct inp G' H).effVal V inp a = I.B a := by
  have hPart := hP.shell_part hk
  have hL := I.phys_post hP.phys hk hPart hP.R_sub hG' I.hosts.own₀ H hpw hU
  have hheldS : (I.npLay I.hosts.own₀ G' ++ H).heldSlots = H.slots := by
    rw [heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _), heldSlots_of_held _ hheld,
      List.nil_append]
  have hBv : ∀ a, inp.mval V a (slotListSet (I.npLay I.hosts.own₀ G' ++ H).heldSlots) = I.B a := by
    intro a; rw [hheldS, hU, ← payPool_set, ← I.B_eqAud hP]
  have hBnn : ∀ a, 0 ≤ I.B a := fun a => by rw [I.B_eqAud hP]; exact (V _).val_nonneg _
  refine ⟨acctOf_valid V inp hk hL ?_ (subset_refl _) hP.M₁_perfect ?_ ?_, fun a => ?_⟩
  · intro p hp hph
    rcases List.mem_append.mp hp with hp | hp
    · rw [I.npLay_owned _ _ p hp] at hph; exact absurd hph (by simp)
    · exact hstat p hp
  · intro a b hab hnot; exact absurd hab hnot
  · intro a
    rw [hBv]
    have hcongr : inp.G.rowShortfall (inp.score V (I.npLay I.hosts.own₀ G' ++ H).grantsOf) I.M₁ a =
        inp.G.rowShortfall (I.A₂ shNew) I.M₁ a := by
      refine rowShortfall_congr (hP.M₁_perfect a) fun l hl => ?_
      rw [I.score_post₀Aud hP hshNew H hL hl, segVal_of_held hheld]
      ring
    rw [hcongr]
    refine (hshort a).trans (mul_le_mul_of_nonneg_right ?_ (hBnn a))
    have h82 : ypow k 82 ≤ ypow k 22 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
    have h22 : ypow k 22 ≤ a_tol TK.A_trial k inp.j / k := by
      rw [← xp_pow_eq]; exact a_tol_div_ge hinp hj
    exact (m.t₀_le hk).trans (h82.trans h22)
  · change wslotEffVal _ ((I.npLay I.hosts.own₀ G' ++ H).heldOf fun _ => 0) = _
    rw [wslotEffVal_heldOf_zero _ hL.pw]
    exact hBv a

/-- Common hypotheses of the exchange stage. -/
structure ExchHypAud (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (j₀ : ℕ)
    (hk : 1 ≤ k) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) (m : EncAuditMode) :
    Prop where
  hinp : inp.Valid j₀ V
  hj : inp.j = GlobalComplexity.levelsH K + 1
  hP : I.PassValidAud V inp (m.κ k)
  hA : I.ArmValidAud V inp (m.κ k) (m.e0_bound k)
  hG' : IsConsecutiveShellPartition hk I.shell G'
  hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet
  hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ m.t₀ k * I.B a
  hBpos : ∀ a, 0 < I.B a

/-- **Measured division after a failed payment.** A piece of the pool whose pool-normalized
values separate two rows by the reading tolerance gives a measured division on the saved
account. -/
lemma measured_of_pieceAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {C_w : ℝ} {piece : List CakeSlot} (hpw : PW piece)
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

/-- The layout of a verified payment: the post-withdrawal layout with the hosts owned by `own`,
the payment grants and the tail. -/
lemma pay_layoutAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) (own : Fin k ⊕ Fin 4 → Fin k)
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

/-- **The installed exchange.** On an open edge, moving the two hosts to `j` and `l` changes the
pool-normalized table by the signed signal up to `8 e_back`. -/
lemma exch_errAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {j l : Fin k} (hjl : j ≠ l) {a t : Fin k}
    (hat : (a, t) ∈ inp.G.edges) :
    |(I.hostTbl (I.hosts.own₁ j l) a t - I.hostTbl I.hosts.own₀ a t) / I.B a -
      ((if t = j then I.z a / I.B a else 0) - (if t = l then I.z a / I.B a else 0))| ≤
      8 * m.e0_bound k := by
  classical
  set bkC : Fin k → Fin k → ℝ := fun a' t' =>
    if (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges then I.bkVal a' t'
    else I.r₁Val a' + I.xVal a' with hbkC
  have hcB : ∀ a', m.e0_bound k * I.cVal a' ≤ 8 * m.e0_bound k / 4 * I.B a' := by
    intro a'
    have := I.RVal_nonnegAud h.hP a'
    have := I.cVal_nonnegAud h.hP a'
    have := m.e0_pos hk
    unfold B; nlinarith
  have hint₁ : ∀ a' t', |I.r₁Val a' + I.xVal a' - bkC a' t'| ≤ 8 * m.e0_bound k / 4 * I.B a' := by
    intro a' t'
    by_cases hr : (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges
    · simp only [hbkC, hr, ite_true]
      exact (h.hA.host_bk a' t' hr).1.trans (hcB a')
    · simp only [hbkC, hr, ite_false, sub_self, abs_zero]
      have := h.hBpos a'; have := m.e0_pos hk; positivity
  have hint₂ : ∀ a' t', |I.r₂Val a' + I.yVal a' - bkC a' t'| ≤ 8 * m.e0_bound k / 4 * I.B a' := by
    intro a' t'
    by_cases hr : (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges
    · simp only [hbkC, hr, ite_true]
      have := (h.hA.host_bk a' t' hr).2
      have := hcB a'; have := I.cVal_nonnegAud h.hP a'; have := m.e0_pos hk
      linarith
    · simp only [hbkC, hr, ite_false]
      have hM := h.hA.host_bk a' (I.M₁ a') (Or.inl (h.hP.M₁_perfect a'))
      have h1 := abs_le.mp hM.1
      have h2 := abs_le.mp hM.2
      have hc := I.cVal_nonnegAud h.hP a'
      have hR := I.RVal_nonnegAud h.hP a'
      have := m.e0_pos hk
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

lemma hτ_factsAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) :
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

/-- The exits of the payment for the low readers of `j` after installing the exchange. -/
lemma exch_cont_branchAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k) {j : Fin k}
    {S : Finset (Fin k)} {own : Fin k ⊕ Fin 4 → Fin k}
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) (Aabs : Fin k → Fin k → ℝ)
    (hAabs : ∀ a t, (a, t) ∈ inp.G.edges →
      Aabs a t = I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t))
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} (hMperf : inp.G.IsPerfectMatching M)
    (hMD : ∀ i, (i, M i) ∉ S.image fun s => (s, j))
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => Aabs i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4)
    (hslack : ∀ i l, (i, l) ∈ S.image (fun s => (s, j)) →
      m.gS k / (10 * (k : ℝ)) / k ≤ BipOpenGraph.supportSlack (fun i l => Aabs i l / I.B i) M p i l)
    (hSne : S.Nonempty) (hSsub : S ⊆ inp.G.readers j)
    (hdeg : 2 * (inp.G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤
      inp.G.titleDeg j) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.exchPayAud inp (m.gS k) hk0 G' j S own Aabs M p) := by
  classical
  unfold exchPayAud
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨hγ, hrB, hrun_pos⟩ := I.hτ_factsAud h
  obtain ⟨hτc, hτc1⟩ := u_cont_ge h.hinp h.hj
  rw [xp_pow_eq] at hτc
  have hpool_pw := I.payPool_pw h.hP.phys h.hP.R_sub
  have hbankVal : ∀ i, I.B i =
      (V (inp.reader i)).val (slotListSet ((I.payPool).1 :: (I.payPool).2)) :=
    fun i => I.B_eqAud h.hP i
  have hD : (S.image fun s => (s, j)) ⊆ inp.G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact inp.G.mem_readers.mp (hSsub hu)
  have hhpos : 0 < m.gS k / (10 * (k : ℝ)) / k := by
    have := m.gS_pos hk; have : (0 : ℝ) < k := by exact_mod_cast hk0
    positivity
  obtain ⟨-, -, hpay⟩ := payClosedComparisonsSlot_spec V hk0 hcard inp.reader I.u
    (I.payPool).1 (I.payPool).2 hpool_pw I.B (max (I.RVal I.u) (I.cVal I.u)) hbankVal
    h.hBpos (I.runRef_eqAud h.hP) hrun_pos inp.G Aabs M p _ (Equiv.refl _) hMperf hsupp hp_sum hD
    (fun i l hil => hslack i l hil) hhpos (lt_of_lt_of_le (yN_pos hk 36) hτc)
  refine hpay.map fun out hout => ?_
  cases out with
  | verified grs tail ogv tv =>
    obtain ⟨h1, -, h3, h4, h5, -, hogv, htpos, hsh, hld⟩ := hout
    obtain ⟨hL, hheld, hscore⟩ := I.pay_layoutAud h own hown h1 h3 h4 h5
    have hG''sub : (inp.G.filterEdges fun e => ¬ (e.2 = j ∧ e.1 ∈ S)).edges ⊆ inp.G.edges :=
      Finset.filter_subset _ _
    have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
        inp.score V (I.npLay own G' ++ payLay grs tail).grantsOf a b = Aabs a b + ogv a b := by
      intro a b hab
      rw [hscore a b hab, hogv a b hab, hAabs a b hab]
      rfl
    refine ⟨?_, fun a => htpos a, hG''sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := Lay.slotCover hL
      rwa [hheld] at this
    · obtain ⟨s, hs⟩ := hSne
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset hG''sub).mpr ⟨(s, j), ?_, ?_⟩
      · exact inp.G.mem_readers.mp (hSsub hs)
      · simp [BipOpenGraph.filterEdges, hs]
    · intro i
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
      refine ⟨hMperf i, fun ⟨hi1, hi2⟩ => hMD i ?_⟩
      exact Finset.mem_image.mpr ⟨i, hi2, by rw [hi1]⟩
    · intro a b hab
      exact (hscoreA a b (hG''sub hab)).symm
    · intro a
      refine OracleLastStep2.rowShortfall_le_of_forall _ M a
        (mul_nonneg (le_trans (yN_pos hk 36).le hτc) (htpos a).le) fun l hl => ?_
      have := hsh a l (hG''sub hl)
      rw [← hogv a l (hG''sub hl), ← hogv a (M a) (hMperf a)] at this
      unfold EnclosedLevelInput.mval
      linarith
    · intro a b hab hnot
      have hDab : (a, b) ∈ S.image fun s => (s, j) := by
        have hb : b = j ∧ a ∈ S := by
          by_contra hc
          exact hnot (by simp only [BipOpenGraph.filterEdges, Finset.mem_filter]; exact ⟨hab, hc⟩)
        obtain ⟨rfl, haS⟩ := hb
        exact Finset.mem_image.mpr ⟨a, haS, rfl⟩
      have hlead := hld a b hDab
      rw [hscoreA a b hab, hscoreA a (M a) (hMperf a)]
      rw [← hogv a b hab, ← hogv a (M a) (hMperf a)] at hlead
      have htp := htpos a
      unfold EnclosedLevelInput.mval
      have : gamma_margin K inp.j * (V (inp.reader a)).val tail.toSet ≤
          30 * (V (inp.reader a)).val tail.toSet := mul_le_mul_of_nonneg_right hγ htp.le
      linarith
    · refine ⟨_, le_refl _, chain_single hG''sub ?_⟩
      rw [h.hj]
      have hS1 : 1 ≤ inp.G.titleDeg j := by
        obtain ⟨s, hs⟩ := hSne
        exact Finset.card_pos.mpr ⟨s, hSsub hs⟩
      refine PhaseLeafEvent.degreeHalving (inp.inPT j) ?_ ?_
      · rw [embedToPhase_titleDeg']; exact hS1
      · rw [embedToPhase_titleDeg', embedToPhase_titleDeg']; exact hdeg
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hpw, hsub, hpv, hgap⟩ := hout
    have hfloor := readTol_ge' hk hτc hτc1 ((m.ζ_div_ge hk).trans (m.ζ_le_hEx hk)) hrB (h.hBpos I.u)
    rw [hpv, hpv] at hgap
    exact I.measured_of_pieceAud h hpw hsub hfloor hgap

/-- The exits of the payment for the pruned edges when the surviving graph is disconnected. -/
lemma graph_branchAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    {Gs : BipOpenGraph (Fin k) (Fin k)} (hGs_sub : Gs.edges ⊆ inp.G.edges)
    (hGs_nc : ¬ Gs.toSimpleGraph.Connected) {D : Finset (Fin k × Fin k)}
    (hDsub : D ⊆ inp.G.edges) (hDout : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ Gs.edges → (a, b) ∈ D)
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} (hMperf : inp.G.IsPerfectMatching M)
    (hMs : Gs.IsPerfectMatching M) {hh : ℝ} (hhpos : 0 < hh) (hhge : ypow k 1400 ≤ hh)
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => I.A₂ shNew i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4)
    (hslack : ∀ i l, (i, l) ∈ D →
      hh ≤ BipOpenGraph.supportSlack (fun i l => I.A₂ shNew i l / I.B i) M p i l) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.graphPay inp hk0 G' Gs M p hh) := by
  classical
  unfold graphPay
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨hγ, hrB, hrun_pos⟩ := I.hτ_factsAud h
  have hτg := a_tol_div_ge h.hinp h.hj
  rw [xp_pow_eq] at hτg
  have hτg1 := a_tol_div_le_one h.hinp
  have hx36 : ypow k 36 ≤ ypow k 22 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
  have hpool_pw := I.payPool_pw h.hP.phys h.hP.R_sub
  have hbankVal : ∀ i, I.B i =
      (V (inp.reader i)).val (slotListSet ((I.payPool).1 :: (I.payPool).2)) :=
    fun i => I.B_eqAud h.hP i
  have hτpos : 0 < a_tol TK.A_trial k inp.j / k := lt_of_lt_of_le (yN_pos hk 22) hτg
  obtain ⟨-, -, hpay⟩ := payClosedComparisonsSlot_spec V hk0 hcard inp.reader I.u
    (I.payPool).1 (I.payPool).2 hpool_pw I.B (max (I.RVal I.u) (I.cVal I.u)) hbankVal
    h.hBpos (I.runRef_eqAud h.hP) hrun_pos inp.G (I.A₂ shNew) M p D (Equiv.refl _) hMperf hsupp
    hp_sum hDsub (fun i l hil => hslack i l hil) hhpos hτpos
  refine hpay.map fun out hout => ?_
  cases out with
  | verified grs tail ogv tv =>
    obtain ⟨h1, -, h3, h4, h5, -, hogv, htpos, hsh, hld⟩ := hout
    obtain ⟨hL, hheld, hscore⟩ := I.pay_layoutAud h I.hosts.own₀ (I.own₀_home) h1 h3 h4 h5
    have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
        inp.score V (I.npLay I.hosts.own₀ G' ++ payLay grs tail).grantsOf a b =
          I.A₂ shNew a b + (V (inp.reader a)).val (slotListSet (grs b)) := by
      intro a b hab; rw [hscore a b hab]; unfold EnclosedLevelInput.mval; ring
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
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hpw, hsub, hpv, hgap⟩ := hout
    have hfloor := readTol_ge' hk (hx36.trans hτg) hτg1 hhge hrB (h.hBpos I.u)
    rw [hpv, hpv] at hgap
    exact I.measured_of_pieceAud h hpw hsub hfloor hgap

/-- **The signed exchange branch.** -/
theorem exchBranch_specAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    (hMne : inp.G.perfectMatchings.Nonempty) {j l : Fin k} {y' : Fin k → ℝ} {S : Finset (Fin k)}
    (hch : ExchChoiceP inp.G hMne (I.normTbl (I.A₂ shNew)) (m.gS k) I.ySig j l y' S)
    (hzmax : ∀ a, |I.ySig a| ≤ m.κ k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.exchBranchAud inp (m.gS k) hk0 hMne G' shNew j l y' S) := by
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
  unfold exchBranchAud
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
  have hE : ∀ a t, (a, t) ∈ inp.G.edges → |E a t| ≤ 8 * m.e0_bound k := by
    intro a t hat
    have hBa := h.hBpos a
    have hdiff : A' a t - I.normTbl (I.A₂ shNew) a t =
        (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) / I.B a := by
      rw [← hA'_def]; unfold normTbl exchAbs; field_simp; ring
    by_cases hyy : y' = I.ySig
    · have hown : own = I.hosts.own₁ j l := by
        rw [← hown_def]; unfold exchOwn; exact ite_eq_left_iff.mpr (fun h' => absurd hyy h')
      have herr := I.exch_errAud h hjl_ne hat
      simp only [hE_def]
      rw [hdiff, hown, one_mul, hyy]
      exact herr
    · have hyneg : y' = -I.ySig := hy'.resolve_left hyy
      have hown : own = I.hosts.own₁ l j := by
        rw [← hown_def]; unfold exchOwn; exact ite_eq_right_iff.mpr (fun h' => absurd h' hyy)
      have herr := I.exch_errAud h hlj hat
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
        2 * (k : ℝ) * (8 * m.e0_bound k) := by
    intro M₁ hM₁ M₂ hM₂
    have h1 := abs_matchingScore_le_edges E hE hM₁
    have h2 := abs_matchingScore_le_edges E hE hM₂
    calc _ ≤ |BipOpenGraph.matchingScore E M₁| + |BipOpenGraph.matchingScore E M₂| :=
          abs_sub _ _
      _ ≤ k * (8 * m.e0_bound k) + k * (8 * m.e0_bound k) := add_le_add h1 h2
      _ = 2 * (k : ℝ) * (8 * m.e0_bound k) := by ring
  have hε : 2 * (k : ℝ) * (8 * m.e0_bound k) ≤ m.gS k / (8 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have := m.e0_small hk
    nlinarith
  have hloss : ∀ u ∈ S, inp.G.HasForcingLossAtLeast hMne A' (m.gS k / (10 * k)) u j := by
    intro u hu
    have := hforce 1 (2 * (k : ℝ) * (8 * m.e0_bound k)) E (by norm_num) hε herrM u hu
    rwa [hexch] at this
  have hD : (S.image fun s => (s, j)) ⊆ inp.G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact inp.G.mem_readers.mp (hSsub hu)
  have hlossD : ∀ i l', (i, l') ∈ S.image (fun s => (s, j)) →
      inp.G.HasForcingLossAtLeast hMne A' (m.gS k / (10 * k)) i l' := by
    intro i l' hil
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hloss u hu
  have hshort' : ∀ a, inp.G.rowShortfall A' I.M₁ a ≤ m.t₀ k + 2 * m.κ k + 2 * (8 * m.e0_bound k) := by
    intro a
    have hEB := m.e0_pos hk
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
  have hEpos : 0 < m.gS k / (10 * (k : ℝ)) := by have := m.gS_pos hk; positivity
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := inp.G.raisedTable_minSubsidy_properties hMne A'
    hM₀mem hMmem hMopt (by have := m.e0_pos hk; have := m.κ_pos hk; positivity) hshort'
    hEpos hD hlossD
  rw [hcard] at hslack hsum
  have hp_sum := hsum.trans (m.afford_exch hk)
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  have e : (fun i l => I.exchAbs shNew own i l / I.B i) = A' := hA'_def
  refine I.exch_cont_branchAud h hk0 hown_home (I.exchAbs shNew own) (fun a t _ => rfl) hMperf hMD
    ?_ hp_sum ?_ hSne hSsub hdeg
  · rw [e]; exact hsupp
  · rw [e]; exact fun i l' hil => hslack i l' hil

/-- **The graph branch.** -/
theorem graphBranch_specAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {C_w : ℝ} (hk0 : 0 < k)
    (hMne : inp.G.perfectMatchings.Nonempty)
    (hnc : ¬ (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew))
      (m.gS k / (100 * (k : ℝ) ^ 2))).toSimpleGraph.Connected) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.graphBranchAud inp (m.gS k) hk0 hMne G' shNew) := by
  classical
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hP.M₁_perfect
  have ht₀ := m.t₀_nonneg hk
  have hbase_short : ∀ a, inp.G.rowShortfall (I.normTbl (I.A₂ shNew)) I.M₁ a ≤ m.t₀ k :=
    fun a => OracleLastStep2.rowShortfall_div_le _ I.B I.M₁ ht₀ a (h.hBpos a) (h.hshort a)
  unfold graphBranchAud
  generalize hT_def : I.normTbl (I.A₂ shNew) = T at hbase_short hnc ⊢
  generalize hζ_def : m.gS k / (100 * (k : ℝ) ^ 2) = ζ at hnc ⊢
  have hζpos : 0 < ζ := by rw [← hζ_def]; have := m.gS_pos hk; positivity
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
    rw [← hζ_def]; exact m.afford_graph hk
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  have hMs : (LastScale.survivingGraph inp.G hMne T ζ).IsPerfectMatching M :=
    BipOpenGraph.mem_perfectMatchings.mp
      (LastScale.max_matching_mem_surviving inp.G hMne T hMmem hMopt hζpos)
  have hhge : ypow k 1400 ≤ ζ / k := by rw [← hζ_def]; exact m.ζ_div_ge hk
  have e : (fun i l => I.A₂ shNew i l / I.B i) = T := hT_def
  refine I.graph_branchAud h hk0 (fun e he => (LastScale.mem_survivingGraph_edges.mp he).1) hnc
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
theorem exchStage_specAud {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ} {m : EncAuditMode}
    (h : I.ExchHypAud V inp j₀ hk G' shNew m) {C_w : ℝ}
    (hsig : ∃ i₁ i₂, m.gS k ≤ I.ySig i₂ - I.ySig i₁)
    (hzmax : ∀ a, |I.ySig a| ≤ m.κ k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.exchStageAud inp (m.gS k) G' shNew) := by
  classical
  have hk0 : 0 < k := hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hP.M₁_perfect
  have hMne : inp.G.perfectMatchings.Nonempty := ⟨I.M₁, hM₀mem⟩
  unfold exchStageAud
  rw [dite_eq_left hk0, dite_eq_left hMne]
  split_ifs with hconn hex
  · exact I.exchBranch_specAud h hk0 hMne
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))) hzmax
  · exfalso
    obtain ⟨-, -, -, -, hrest⟩ := LastScale.funded_exchange_degree_halving inp.G hMne
      (k := k) (le_of_eq hcard) (I.normTbl (I.A₂ shNew)) I.ySig (m.gS_pos hk) hsig
      (ζ := m.gS k / (100 * (k : ℝ) ^ 2)) rfl
    obtain ⟨j, l, y', iHigh, uMin, S, M₀', -, hy', hiHigh, hSsub, hScard, -, -, -, -, -, -,
      hlj, hforce, hdeg, -⟩ := hrest hconn
    have hSne : S.Nonempty := by
      have h1 : 1 ≤ inp.G.titleDeg j := Finset.card_pos.mpr
        ⟨iHigh, LastScale.survivingGraph_readers_subset j hiHigh⟩
      exact Finset.card_pos.mp (by omega)
    exact hex ⟨(j, l), y', S, hy', hlj, hSne, hSsub, hdeg, hforce⟩
  · exact I.graphBranch_specAud h hk0 hMne hconn

end LeanCubic.UpperBound.OracleEncBotStep2.EncFineDecisionInput

namespace LeanCubic.UpperBound.OracleEncBotAudit

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open Set MeasureTheory
open scoped BigOperators

local notation "ypow" => OracleDenseAuditF5.ypow

/-! ## Part 6: The two-crop division on the source layout (Lemma A.2) -/

section TwoCropsSrc

variable {n K k : ℕ}

lemma ownedLay_slots (core : List (CakeSlot × Fin k)) :
    (EncTwoLayouts.ownedLay core).slots = core.map Prod.fst := by
  simp [EncTwoLayouts.ownedLay, Lay.slots, List.map_map, Function.comp_def]

lemma ownedLay_owned (core : List (CakeSlot × Fin k)) :
    ∀ p ∈ EncTwoLayouts.ownedLay core, Lay.isHeld p = false := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  rfl

lemma segVal_ite_swap (v : CakeValuation) (S : Fin k → CakeSlot) (d t l : Fin k) :
    segVal v (shLay S (swapTo d t)) l - segVal v (shLay S id) l =
      (if d = l then v.val (S t).toSet else 0) - (if t = l then v.val (S t).toSet else 0) := by
  unfold shLay
  rw [segVal_finRange, segVal_finRange, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single t]
  · simp [swapTo]
  · intro t' _ ht'
    simp [swapTo, ht']
  · simp

/-- `|[P] x - [Q] x| ≤ e` when `|x| ≤ e` under `P ∨ Q`. -/
lemma abs_ite_sub_ite_le {P Q : Prop} [Decidable P] [Decidable Q] {x e : ℝ} (he : 0 ≤ e)
    (h : P ∨ Q → |x| ≤ e) : |(if P then x else 0) - (if Q then x else 0)| ≤ e := by
  by_cases hP : P <;> by_cases hQ : Q
  · simp [hP, hQ, he]
  · simp only [hP, hQ, ite_true, ite_false, sub_zero]; exact h (Or.inl hP)
  · simp only [hP, hQ, ite_true, ite_false, zero_sub, abs_neg]; exact h (Or.inr hQ)
  · simp [hP, hQ, he]

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

lemma cHeld_slots (s : ℝ) : (L.cHeld s).slots = L.cSlots := by
  unfold cHeld cSlots; cases L.C_opt <;> rfl

lemma cHeld_held (s : ℝ) : ∀ p ∈ L.cHeld s, Lay.isHeld p = true := by
  intro p hp
  unfold cHeld at hp
  cases hC : L.C_opt with
  | none => rw [hC] at hp; simp at hp
  | some C => rw [hC] at hp; simp at hp; rw [hp]; rfl

lemma segVal_cHeldL (v : CakeValuation) (s : ℝ) (t : Fin k) : segVal v (L.cHeld s) t = 0 :=
  segVal_of_held (L.cHeld_held s) t

lemma bk2Lay_slots (o0 o1 o0' o1' : Fin k → Fin k) :
    (L.bk2Lay o0 o1).slots = (L.bk2Lay o0' o1').slots := by
  simp [bk2Lay, shLay, Lay.slots, List.map_map, Function.comp_def]

lemma bk2Lay_owned (o0 o1 : Fin k → Fin k) : ∀ p ∈ L.bk2Lay o0 o1, Lay.isHeld p = false := by
  intro p hp
  simp only [bk2Lay, shLay, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ <;> rfl

lemma segVal_bk2Lay (v : CakeValuation) (d tR tQ l : Fin k) :
    segVal v (L.bk2Lay (swapTo d tR) (swapTo d tQ)) l - segVal v (L.bk2Lay id id) l =
      ((if d = l then v.val (L.homeBk tR 0).toSet else 0) -
        (if tR = l then v.val (L.homeBk tR 0).toSet else 0)) +
      ((if d = l then v.val (L.homeBk tQ 1).toSet else 0) -
        (if tQ = l then v.val (L.homeBk tQ 1).toSet else 0)) := by
  unfold bk2Lay
  rw [segVal_append, segVal_append]
  have h1 := segVal_ite_swap v (fun t => L.homeBk t 0) d tR l
  have h2 := segVal_ite_swap v (fun t => L.homeBk t 1) d tQ l
  linarith

/-- The fixed and the movable part of the source view. -/
lemma srcLay_eq (d : Fin k) (s : Fin 2) :
    L.srcLay d s = (ownedLay (L.srcCore s) ++ L.bk2Lay id id) ++
      ([(L.T (oth s), (Sum.inl d : Fin k ⊕ ℝ)), (L.anchorHost, (Sum.inl d : Fin k ⊕ ℝ))] ++
        L.cHeld 0) := by
  simp [srcLay, List.append_assoc]

lemma srcTail_slots (d : Fin k) (s : Fin 2) :
    Lay.slots ([(L.T (oth s), (Sum.inl d : Fin k ⊕ ℝ)), (L.anchorHost, (Sum.inl d : Fin k ⊕ ℝ))] ++
        L.cHeld 0) = [L.T (oth s), L.anchorHost] ++ L.cSlots := by
  rw [Lay.slots_append, cHeld_slots]; rfl

/-- The pieces of the movable part of the source view are disjoint. -/
lemma src_facts {W : Set ℝ} {d : Fin k} {s : Fin 2} (h₀ : Lay.Phys W (L.srcLay d s)) :
    Disjoint (L.T (oth s)).toSet L.anchorHost.toSet ∧
    Disjoint (L.T (oth s)).toSet (slotListSet L.cSlots) ∧
    Disjoint L.anchorHost.toSet (slotListSet L.cSlots) ∧ PW L.cSlots := by
  have h0 := h₀.pw
  rw [srcLay_eq, Lay.slots_append, srcTail_slots] at h0
  obtain ⟨-, htail, -⟩ := pw_append_iff.mp h0
  obtain ⟨h12, hC, hd⟩ := pw_append_iff.mp htail
  have hTA : Disjoint (L.T (oth s)).toSet L.anchorHost.toSet :=
    (List.pairwise_cons.mp h12).1 L.anchorHost (List.mem_singleton_self _)
  rw [slotListSet_cons, slotListSet_singleton] at hd
  exact ⟨hTA, (Set.disjoint_union_left.mp hd).1, (Set.disjoint_union_left.mp hd).2, hC⟩

/-- The movable part of the two-crop layout. -/
def a2Tail (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) : Lay k :=
  ((SlotCut.minus (L.T (oth s)) Q).map fun S => (S, (Sum.inl tQ : Fin k ⊕ ℝ))) ++
    ((SlotCut.minus L.anchorHost R).map fun S => (S, (Sum.inl tR : Fin k ⊕ ℝ))) ++
    [(R, (Sum.inr sR : Fin k ⊕ ℝ)), (Q, (Sum.inr sQ : Fin k ⊕ ℝ))] ++ L.cHeld 0

lemma a2LayS_eq (d : Fin k) (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    L.a2LayS d s R Q tR tQ sR sQ =
      (ownedLay (L.srcCore s) ++ L.bk2Lay (swapTo d tR) (swapTo d tQ)) ++
        L.a2Tail s R Q tR tQ sR sQ := by
  simp [a2LayS, a2Tail, List.append_assoc]

lemma a2Tail_slots (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    (L.a2Tail s R Q tR tQ sR sQ).slots =
      SlotCut.minus (L.T (oth s)) Q ++ SlotCut.minus L.anchorHost R ++ [R, Q] ++ L.cSlots := by
  simp only [a2Tail, Lay.slots_append, cHeld_slots]
  simp [Lay.slots, List.map_map, Function.comp_def]

/-- **Physical validity of the two-crop layout.** -/
lemma phys_a2S {W : Set ℝ} {d : Fin k} {s : Fin 2} (h₀ : Lay.Phys W (L.srcLay d s))
    {R Q : CakeSlot} (hR : R.toSet ⊆ L.anchorHost.toSet) (hQ : Q.toSet ⊆ (L.T (oth s)).toSet)
    (hRQ : Disjoint R.toSet Q.toSet) (tR tQ : Fin k) (sR sQ : ℝ) :
    Lay.Phys W (L.a2LayS d s R Q tR tQ sR sQ) := by
  obtain ⟨hTA, hTC, hAC, hC⟩ := L.src_facts h₀
  have h0 := h₀.pw
  have hc := h₀.cover
  rw [srcLay_eq, Lay.slots_append, srcTail_slots] at h0 hc
  have hfix : (ownedLay (L.srcCore s) ++ L.bk2Lay (swapTo d tR) (swapTo d tQ)).slots =
      (ownedLay (L.srcCore s) ++ L.bk2Lay id id).slots := by
    rw [Lay.slots_append, Lay.slots_append, L.bk2Lay_slots _ _ id id]
  have hpwT : PW (L.a2Tail s R Q tR tQ sR sQ).slots := by
    rw [a2Tail_slots]
    refine pw_append_iff.mpr ⟨pw_append_iff.mpr ⟨pw_append_iff.mpr ⟨SlotCut.minus_pw _ _,
      SlotCut.minus_pw _ _, ?_⟩, List.pairwise_pair.mpr hRQ, ?_⟩, hC, ?_⟩
    · rw [SlotCut.minus_set, SlotCut.minus_set]
      exact hTA.mono Set.sdiff_subset Set.sdiff_subset
    · rw [slotListSet_append, SlotCut.minus_set, SlotCut.minus_set, slotListSet_cons,
        slotListSet_singleton]
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩,
        Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · exact hTA.mono Set.sdiff_subset hR
      · exact Set.disjoint_sdiff_left
      · exact Set.disjoint_sdiff_left
      · exact hTA.symm.mono Set.sdiff_subset hQ
    · rw [slotListSet_append, slotListSet_append, SlotCut.minus_set, SlotCut.minus_set,
        slotListSet_cons, slotListSet_singleton]
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩,
        Set.disjoint_union_left.mpr ⟨?_, ?_⟩⟩
      · exact hTC.mono_left Set.sdiff_subset
      · exact hAC.mono_left Set.sdiff_subset
      · exact hAC.mono_left hR
      · exact hTC.mono_left hQ
  have hU : slotListSet (L.a2Tail s R Q tR tQ sR sQ).slots =
      slotListSet ([L.T (oth s), L.anchorHost] ++ L.cSlots) := by
    rw [a2Tail_slots, slotListSet_append, slotListSet_append, slotListSet_append, SlotCut.minus_set,
      SlotCut.minus_set, slotListSet_cons, slotListSet_singleton, slotListSet_append,
      slotListSet_cons, slotListSet_singleton]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (((⟨h, -⟩ | ⟨h, -⟩) | (h | h)) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inr (hR h))
      · exact Or.inl (Or.inl (hQ h))
      · exact Or.inr h
    · rintro ((h | h) | h)
      · by_cases hxQ : x ∈ Q.toSet
        · exact Or.inl (Or.inr (Or.inr hxQ))
        · exact Or.inl (Or.inl (Or.inl ⟨h, hxQ⟩))
      · by_cases hxR : x ∈ R.toSet
        · exact Or.inl (Or.inr (Or.inl hxR))
        · exact Or.inl (Or.inl (Or.inr ⟨h, hxR⟩))
      · exact Or.inr h
  rw [a2LayS_eq]
  refine ⟨?_, ?_⟩
  · rw [Lay.slots_append]
    exact pw_replace_tail h0 hfix hpwT hU
  · rw [Lay.slots_append, slotListSet_append_eq hfix hU]
    exact hc

lemma a2Tail_heldSlots (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    (L.a2Tail s R Q tR tQ sR sQ).heldSlots = [R, Q] ++ L.cSlots := by
  unfold a2Tail
  rw [heldSlots_append, heldSlots_append, heldSlots_append, heldSlots_of_owned _ (by
      intro p hp; obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; rfl),
    heldSlots_of_owned _ (by intro p hp; obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; rfl),
    heldSlots_of_held _ (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl),
    heldSlots_of_held _ (L.cHeld_held 0), cHeld_slots]
  rfl

lemma a2LayS_heldSlots (d : Fin k) (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    (L.a2LayS d s R Q tR tQ sR sQ).heldSlots = [R, Q] ++ L.cSlots := by
  rw [a2LayS_eq, heldSlots_append, heldSlots_of_owned _ (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ownedLay_owned _ p hp
    · exact L.bk2Lay_owned _ _ p hp), List.nil_append, a2Tail_heldSlots]

lemma a2Tail_filter (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    (L.a2Tail s R Q tR tQ sR sQ).filter Lay.isHeld =
      [(R, (Sum.inr sR : Fin k ⊕ ℝ)), (Q, (Sum.inr sQ : Fin k ⊕ ℝ))] ++ L.cHeld 0 := by
  unfold a2Tail
  rw [List.filter_append, List.filter_append, List.filter_append,
    List.filter_eq_nil_iff.mpr (fun p hp => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; simp [Lay.isHeld]),
    List.filter_eq_nil_iff.mpr (fun p hp => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; simp [Lay.isHeld]),
    List.filter_eq_self.mpr (fun p hp => by
      rw [List.mem_cons, List.mem_singleton] at hp; rcases hp with rfl | rfl <;> rfl),
    List.filter_eq_self.mpr (L.cHeld_held 0)]
  rfl

lemma a2LayS_statSum (v : CakeValuation) (d : Fin k) (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k)
    (sR sQ : ℝ) :
    (((L.a2LayS d s R Q tR tQ sR sQ).filter Lay.isHeld).map
      fun p => Lay.statOf p * v.val p.1.toSet).sum = sR * v.val R.toSet + sQ * v.val Q.toSet := by
  have hfix : (ownedLay (L.srcCore s) ++ L.bk2Lay (swapTo d tR) (swapTo d tQ)).filter
      Lay.isHeld = [] := by
    refine List.filter_eq_nil_iff.mpr (fun p hp => ?_)
    rcases List.mem_append.mp hp with hp | hp
    · simp [ownedLay_owned _ p hp]
    · simp [L.bk2Lay_owned _ _ p hp]
  rw [a2LayS_eq, List.filter_append, hfix, List.nil_append, a2Tail_filter]
  unfold cHeld
  cases L.C_opt with
  | none => simp [Lay.statOf]
  | some C => simp [Lay.statOf]

/-- Values of the source view. -/
lemma segVal_srcLay (v : CakeValuation) (d : Fin k) (s : Fin 2) (l : Fin k) :
    segVal v (L.srcLay d s) l = segVal v (ownedLay (L.srcCore s)) l +
      segVal v (L.bk2Lay id id) l +
        (if d = l then v.val (L.T (oth s)).toSet + v.val L.anchorHost.toSet else 0) := by
  unfold srcLay
  rw [segVal_append, segVal_append, segVal_append, L.segVal_cHeldL, segVal_cons, segVal_cons,
    segVal_nil, owns_inl, owns_inl]
  by_cases h : d = l <;> simp [h]

/-- The moved table of the two-crop layout before the crops are withdrawn. -/
noncomputable def AmvS (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (s : Fin 2)
    (tR tQ : Fin k) (a l : Fin k) : ℝ :=
  inp.A_mod a l + segVal (V (inp.reader a)) (ownedLay (L.srcCore s)) l +
    segVal (V (inp.reader a)) (L.bk2Lay (swapTo inp.depot tR) (swapTo inp.depot tQ)) l +
    (if tQ = l then (V (inp.reader a)).val (L.T (oth s)).toSet else 0) +
    (if tR = l then (V (inp.reader a)).val L.anchorHost.toSet else 0)

lemma val_minus_sub (v : CakeValuation) {T P : CakeSlot} (h : P.toSet ⊆ T.toSet) :
    ((SlotCut.minus T P).map fun S => v.val S.toSet).sum = v.val T.toSet - v.val P.toSet := by
  rw [← val_slotListSet_of_pw v (SlotCut.minus_pw _ _), SlotCut.minus_set]
  have hd : Disjoint (T.toSet \ P.toSet) P.toSet := Set.disjoint_sdiff_left
  have hu := v.val_union_disjoint hd P.measurableSet
  rw [Set.sdiff_union_self, Set.union_eq_left.mpr h] at hu
  linarith

lemma score_a2S (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {W : Set ℝ}
    {s : Fin 2} {R Q : CakeSlot} {tR tQ : Fin k} {sR sQ : ℝ}
    (hL : Lay.Phys W (L.a2LayS inp.depot s R Q tR tQ sR sQ))
    (hR : R.toSet ⊆ L.anchorHost.toSet) (hQ : Q.toSet ⊆ (L.T (oth s)).toSet) (a l : Fin k) :
    inp.score V (L.a2LayS inp.depot s R Q tR tQ sR sQ).grantsOf a l =
      L.AmvS V inp s tR tQ a l - (if tR = l then (V (inp.reader a)).val R.toSet else 0) -
        (if tQ = l then (V (inp.reader a)).val Q.toSet else 0) := by
  rw [score_eq_segVal V inp hL]
  unfold a2LayS AmvS
  rw [segVal_append, segVal_append, segVal_append, segVal_append, segVal_append, segVal_owned,
    segVal_owned, L.segVal_cHeldL, segVal_cons, segVal_cons, segVal_nil, owns_inr, owns_inr,
    val_minus_sub _ hQ, val_minus_sub _ hR]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  split_ifs <;> ring

end EncTwoLayouts

end TwoCropsSrc

section TwoCropsSrcAcct

variable {n K k : ℕ}

/-- Hypotheses of the two-crop division on the source view `s`. -/
structure SrcHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (L : EncTwoLayouts n K k) (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) : Prop where
  phys : Lay.Phys inp.W_slot.toSet (L.srcLay inp.depot s)
  score : ∀ a t, (a, t) ∈ inp.G.edges →
    L.A_open s a t = inp.score V (L.srcLay inp.depot s).grantsOf a t
  M_perfect : inp.G.IsPerfectMatching (L.M_open s)
  short : ∀ a, inp.G.rowShortfall (L.A_open s) (L.M_open s) a ≤ L.mode.κ k * Rv a
  anchor_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i L.anchorHost.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
      L.mode.e0_bound k * L.cVal i
  T_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i (L.T (oth s)).toSet - inp.mval V i (L.homeBk t 1).toSet| ≤
      L.mode.e0_bound k * L.cVal i
  R_sub : R.toSet ⊆ L.anchorHost.toSet
  Q_sub : Q.toSet ⊆ (L.T (oth s)).toSet
  RQ : Disjoint R.toSet Q.toSet
  R_eq : ∀ a, Rv a = inp.mval V a R.toSet
  Q_eq : ∀ a, Qv a = inp.mval V a Q.toSet
  c_eq : ∀ a, L.cVal a = inp.mval V a (slotListSet L.cSlots)

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

lemma cVal_nonneg {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hc : ∀ a, L.cVal a = inp.mval V a (slotListSet L.cSlots)) (a : Fin k) : 0 ≤ L.cVal a := by
  rw [hc]; exact (V _).val_nonneg _

lemma AmvS_close {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {s : Fin 2}
    {R Q : CakeSlot} {Rv Qv : Fin k → ℝ} (hS : SrcHyp V inp L s R Q Rv Qv) (hk : 1 ≤ k)
    (tR tQ : Fin k) {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    |L.AmvS V inp s tR tQ a l - L.A_open s a l| ≤ 2 * L.mode.e0_bound k * L.cVal a := by
  have h₀ := hS.score a l hal
  rw [score_eq_segVal V inp hS.phys, L.segVal_srcLay] at h₀
  have hbk := L.segVal_bk2Lay (V (inp.reader a)) inp.depot tR tQ l
  have hc := L.cVal_nonneg hS.c_eq a
  have he := L.mode.e0_pos hk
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
      L.mode.e0_bound k * L.cVal a :=
    abs_ite_sub_ite_le (by positivity) fun h => by
      have := hS.anchor_bk a tR (hrow tR h)
      unfold EnclosedLevelInput.mval at this; exact this
  have h2 : |(if tQ = l then TT - b1 else 0) - (if inp.depot = l then TT - b1 else 0)| ≤
      L.mode.e0_bound k * L.cVal a :=
    abs_ite_sub_ite_le (by positivity) fun h => by
      have := hS.T_bk a tQ (hrow tQ h)
      unfold EnclosedLevelInput.mval at this; exact this
  calc _ ≤ |(if tR = l then AH - b0 else 0) - (if inp.depot = l then AH - b0 else 0)| +
        |(if tQ = l then TT - b1 else 0) - (if inp.depot = l then TT - b1 else 0)| := abs_add_le _ _
    _ ≤ L.mode.e0_bound k * L.cVal a + L.mode.e0_bound k * L.cVal a := add_le_add h1 h2
    _ = 2 * L.mode.e0_bound k * L.cVal a := by ring

/-- **The two-crop account on the source view (Lemma A.2) is valid.** -/
theorem a2_acctS {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {s : Fin 2}
    {R Q : CakeSlot} {Rv Qv : Fin k → ℝ} (hS : SrcHyp V inp L s R Q Rv Qv) (hk : 1 ≤ k)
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
      L.mode.κ k * Rv a + 4 * L.mode.e0_bound k * L.cVal a := by
    intro a
    have hc := hcn a
    have hR := hRn a
    have hD := hS.short a
    refine OracleLastStep2.rowShortfall_le_of_forall _ (L.M_open s) a
      (by have := L.mode.κ_pos hk; have := L.mode.e0_pos hk; positivity) fun l hl => ?_
    have h1 := L.AmvS_close hS hk res.titleR res.titleQ hl
    have h2 := L.AmvS_close hS hk res.titleR res.titleQ (hS.M_perfect a)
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
    have he := L.mode.a2_e0_le hk
    have hy0 : 0 ≤ ypow k 22 * (L.mode.θ k / 2) := by have := yN_pos hk 22; positivity
    have hDs : 0 ≤ L.cVal a + Rv a + Qv a := by linarith
    calc L.mode.κ k * Rv a + 4 * L.mode.e0_bound k * L.cVal a
        ≤ ypow k 22 * (L.mode.θ k / 2) / 2 * Rv a + ypow k 22 * (L.mode.θ k / 2) / 2 * L.cVal a :=
          add_le_add (mul_le_mul_of_nonneg_right hκ hR) (mul_le_mul_of_nonneg_right he hc)
      _ ≤ ypow k 22 * (L.mode.θ k / 2) * (L.cVal a + Rv a + Qv a) := by nlinarith
      _ ≤ a_tol TK.A_trial k inp.j / k * res.Delta * (L.cVal a + Rv a + Qv a) :=
          mul_le_mul_of_nonneg_right hβ hDs
      _ = a_tol TK.A_trial k inp.j / k * (res.Delta * (L.cVal a + Rv a + Qv a)) := by ring

end EncTwoLayouts

end TwoCropsSrcAcct

section TwoCropsSrcOutcome

variable {n K k : ℕ}

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

/-- **A failed boundary shift gives a division on the source layout (Lemma A.2).** -/
theorem a2Outcome_sem {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {s : Fin 2}
    {R Q : CakeSlot} {Rv Qv : Fin k → ℝ} (hS : SrcHyp V inp L s R Q Rv Qv) (hk : 1 ≤ k)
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
  · obtain ⟨hv, heff, -⟩ := L.a2_acctS hinp hj hS hk hres hDu 0 0
      ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
    refine ⟨hv, ?_, ⟨u, ?_⟩⟩
    · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff, ha, mul_zero]⟩
    · rw [heff]; exact mul_pos hΔpos hDu
  · push Not at hnull
    have hDpos : ∀ a, 0 < L.cVal a + Rv a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    obtain ⟨hv, heff, hstat⟩ := L.a2_acctS hinp hj hS hk hres hDu 1 0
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
    obtain ⟨hv, heff, hstat⟩ := L.a2_acctS hinp hj hS hk hres hDu 0 1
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

end TwoCropsSrcOutcome

/-! ## Part 7: Readings, marks and outcomes with a query bound -/

section Readings

variable {n K k : ℕ}

lemma readRow_spec (V : Fin n → CakeValuation) (b : Fin n) (S : Fin k → CakeSlot) :
    RWTree.Spec V (fun v => ∀ s, v s = (V b).val (S s).toSet) k (readRow b S) := by
  have h := spec_runFin (V := V) k (fun s v => v = (V b).val (S s).toSet) (fun _ => 1)
    (fun s => .eval b (S s).leftEnd (S s).rightEnd .pure)
    (fun s => .eval (S s).hLeft (S s).hLe (S s).hRight
      (.pure (LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (S s).hLe).symm))
  unfold readRow
  simpa using h

lemma prefixAt_left_empty (S : CakeSlot) : (S.prefixAt S.leftEnd).toSet = ∅ := by
  have hc : S.clamp S.leftEnd = S.leftEnd := S.clamp_eq_of_mem le_rfl S.hLe
  simp [CakeSlot.prefixAt, CakeSlot.toSet, hc]

lemma cutPt_spec (V : Fin n → CakeValuation) (b : Fin n) (S : CakeSlot) {τ : ℝ}
    (ht0 : 0 ≤ τ) (ht : τ ≤ (V b).val S.toSet) :
    RWTree.Spec V (fun x => S.leftEnd ≤ x ∧ (τ ≤ 0 → x = S.leftEnd) ∧
      (V b).val (S.prefixAt x).toSet = τ) 1 (cutPt b S τ) := by
  unfold cutPt
  split_ifs with hle
  · refine .pure ⟨le_rfl, fun _ => rfl, ?_⟩
    have ht' : τ = 0 := le_antisymm hle ht0
    rw [prefixAt_left_empty, CakeValuation.val_empty, ht']
  · have hW1 : S.toSet ⊆ Set.Icc S.leftEnd 1 := fun x hx => ⟨hx.1.le, hx.2.trans S.hRight⟩
    refine .cut S.hLeft (S.hLe.trans S.hRight) ht0 (ht.trans ((V b).val_mono hW1)) ?_
    intro x hax _ hx
    refine .pure ⟨hax, fun h => absurd h hle, ?_⟩
    simp only [CakeSlot.prefixAt, CakeSlot.toSet, CakeSlot.clamp, max_eq_right
      (le_min hax S.hLe)]
    rcases le_total x S.rightEnd with hxr | hxr
    · rw [min_eq_left hxr, LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ hax, hx]
    · rw [min_eq_right hxr]
      have h1 : (V b).val S.toSet ≤ τ := by
        rw [← hx, CakeSlot.toSet, LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ S.hLe]
        exact (V b).val_mono (Set.Icc_subset_Icc_right hxr)
      exact le_antisymm h1 ht

lemma cutMarks_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (S : CakeSlot)
    (τ : Fin k → ℝ) (h : ∀ i, 0 ≤ τ i ∧ τ i ≤ inp.mval V i S.toSet) :
    RWTree.Spec V (fun x => ∀ i, S.leftEnd ≤ x i ∧ (τ i ≤ 0 → x i = S.leftEnd) ∧
      inp.mval V i (S.prefixAt (x i)).toSet = τ i) k (cutMarks inp S τ) := by
  have hs := spec_runFin (V := V) k
    (fun i x => S.leftEnd ≤ x ∧ (τ i ≤ 0 → x = S.leftEnd) ∧
      (V (inp.reader i)).val (S.prefixAt x).toSet = τ i) (fun _ => 1)
    (fun i => cutPt (inp.reader i) S (τ i))
    (fun i => cutPt_spec V (inp.reader i) S (h i).1 (h i).2)
  unfold cutMarks
  simpa [EnclosedLevelInput.mval] using hs

/-- A later mark gives a larger prefix. -/
lemma mval_prefix_mono (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (S : CakeSlot) {x y : ℝ} (hxy : x ≤ y) (i : Fin k) :
    inp.mval V i (S.prefixAt x).toSet ≤ inp.mval V i (S.prefixAt y).toSet :=
  (V (inp.reader i)).val_mono (S.prefixAt_mono hxy)

/-- The latest mark belongs to a row with a positive target, if any target is positive. -/
lemma argmax_pos {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {S : CakeSlot}
    {τ x : Fin k → ℝ} (hk : 1 ≤ k)
    (hx : ∀ i, S.leftEnd ≤ x i ∧ (τ i ≤ 0 → x i = S.leftEnd) ∧
      inp.mval V i (S.prefixAt (x i)).toSet = τ i)
    (hpos : ∃ i, 0 < τ i) : 0 < τ (argmaxFin hk x) := by
  by_contra hle
  push Not at hle
  have hu := (hx (argmaxFin hk x)).2.1 hle
  obtain ⟨i, hi⟩ := hpos
  have h1 : x i ≤ S.leftEnd := (le_argmaxFin hk x i).trans hu.le
  have h2 : x i = S.leftEnd := le_antisymm h1 (hx i).1
  have h3 := (hx i).2.2
  rw [h2, prefixAt_left_empty, EnclosedLevelInput.mval, CakeValuation.val_empty] at h3
  linarith

end Readings

section Good

variable {n K k : ℕ} (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)

/-- Every run returns an outcome satisfying `Sem` within `B` queries. -/
def Good (B : ℝ) (t : RWTree n (EnclosedLevelOutcome k)) : Prop :=
  SpecDep V (fun out q => (q : ℝ) ≤ B ∧ out.Sem C_w V inp) t

variable {C_w V inp}

lemma Good.mono {B B' : ℝ} {t : RWTree n (EnclosedLevelOutcome k)} (h : Good C_w V inp B t)
    (hB : B ≤ B') : Good C_w V inp B' t :=
  SpecDep.mono h fun _ _ ⟨h1, h2⟩ => ⟨h1.trans hB, h2⟩

lemma good_of_spec {q : ℕ} {B : ℝ} {t : RWTree n (EnclosedLevelOutcome k)}
    (h : RWTree.Spec V (fun out => out.Sem C_w V inp) q t) (hq : (q : ℝ) ≤ B) :
    Good C_w V inp B t :=
  (SpecDep.of_spec h).mono fun _ _ ⟨h1, h2⟩ => ⟨(Nat.cast_le.mpr h2).trans hq, h1⟩

lemma good_pure {B : ℝ} {out : EnclosedLevelOutcome k} (h : out.Sem C_w V inp) (hB : 0 ≤ B) :
    Good C_w V inp B (.pure out) :=
  .pure ⟨by simpa using hB, h⟩

lemma good_bind {α : Type} {P : α → Prop} {q₁ : ℕ} {B : ℝ} {t₁ : RWTree n α}
    {t₂ : α → RWTree n (EnclosedLevelOutcome k)} (h₁ : RWTree.Spec V P q₁ t₁)
    (h₂ : ∀ x, P x → Good C_w V inp B (t₂ x)) : Good C_w V inp (q₁ + B) (t₁.bind t₂) := by
  refine (SpecDep.of_spec h₁).bind fun x m₁ ⟨hx, hm⟩ => ?_
  refine SpecDep.mono (h₂ x hx) fun y m₂ ⟨h1, h2⟩ => ⟨?_, h2⟩
  have : (m₁ : ℝ) ≤ q₁ := by exact_mod_cast hm
  push_cast
  linarith

lemma good_map {α : Type} {P : α → Prop} {q : ℕ} {B : ℝ} {t : RWTree n α}
    {f : α → EnclosedLevelOutcome k} (h : RWTree.Spec V P q t)
    (hf : ∀ x, P x → (f x).Sem C_w V inp) (hq : (q : ℝ) ≤ B) :
    Good C_w V inp B (t.map f) :=
  good_of_spec (h.map fun x hx => hf x hx) hq

end Good

/-! ## Part 8: The destination view is valid -/

section PassFacts

variable {n K k : ℕ}

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

lemma passIn_cSlots (d : Fin k) (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) :
    (L.passIn d w R u RVal shVal bkVal r₁ x r₂ y : EncFineDecisionInput n K k).cSlots =
      L.cSlots := by
  unfold EncFineDecisionInput.cSlots cSlots; rfl

/-- **The destination view of a witness is valid after marking the anchor.** -/
theorem passValid {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.Valid C_w V inp) {w : EncWitness k} (hw : L.IsWit w) {xR : ℝ} {u : Fin k}
    {RVal : Fin k → ℝ} {shVal bkVal : Fin k → Fin k → ℝ} {r₁ x r₂ y : Fin k → ℝ}
    (hR : ∀ a, RVal a = inp.mval V a (L.anchorHost.prefixAt xR).toSet)
    (hsh : ∀ a s, (a, L.ord w.dst s) ∈ inp.G.edges →
      shVal a s = inp.mval V a (L.shG w.dst s).toSet)
    (hcov : ∀ a, L.mode.Ktax k * L.D_err a ≤ RVal a) :
    (L.passIn inp.depot w (L.anchorHost.prefixAt xR) u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).PassValidAud V inp (L.mode.κ k) where
  phys := hL.wit_phys w hw
  ord_zero := fun hk => hL.ord_zero w.dst hk
  shell_part := hL.shell_part w.dst
  R_sub := L.anchorHost.prefixAt_subset xR
  A₁_eq := hL.wit_score w hw
  shVal_eq := hsh
  c_eq := fun a => by rw [passIn_cSlots]; exact hL.c_eq a
  R_eq := hR
  M₁_perfect := hL.M_perfect w.dst
  cover_short := fun a => by
    have h1 := hL.D_ge w.dst a
    have h2 := hcov a
    have hκ := L.mode.κ_pos (k := k)
    have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := by
      unfold EncAuditMode.Ktax; exact mul_inv_cancel₀ (by
        unfold EncAuditMode.κ; exact (OracleDenseAuditF5.ypow_pos (by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact absurd (Fin.elim0 (h ▸ a)) id
          · exact h) _).ne')
    change inp.G.rowShortfall (L.A_open w.dst) (L.M_open w.dst) a ≤ L.mode.κ k * RVal a
    have hκ0 : 0 ≤ L.mode.κ k := by
      unfold EncAuditMode.κ; exact (OracleDenseAuditF5.ypow_pos (by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact absurd (Fin.elim0 (h ▸ a)) id
          · exact h) _).le
    calc inp.G.rowShortfall (L.A_open w.dst) (L.M_open w.dst) a ≤ L.D_err a := h1
      _ = L.mode.κ k * (L.mode.Ktax k * L.D_err a) := by rw [← mul_assoc, hKκ, one_mul]
      _ ≤ L.mode.κ k * RVal a := mul_le_mul_of_nonneg_left h2 hκ0

open Classical in
/-- **The funded exchange's readings are valid.** -/
theorem armValid {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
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
          L.mode.e0_bound k * L.cVal i ∧
        |inp.mval V i (L.wit a0).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e0_bound k * L.cVal i) (hk : 1 ≤ k) :
    (L.passIn inp.depot (L.wit a0) R u RVal shVal
      (fun a t => if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))
      (fun a => hxf (inp.reader a) - xf (inp.reader a)) (fun a => xf (inp.reader a))
      (fun a => hyf (inp.reader a) - yf (inp.reader a)) (fun a => yf (inp.reader a)) :
      EncFineDecisionInput n K k).ArmValidAud V inp (L.mode.κ k) (L.mode.e0_bound k) := by
  have hsub := hL.wit_sub (L.wit a0) (Or.inr ⟨a0, rfl⟩)
  have hminus : ∀ (T P : CakeSlot), P.toSet ⊆ T.toSet → ∀ a,
      inp.mval V a (slotListSet (SlotCut.minus T P)) = inp.mval V a T.toSet - inp.mval V a P.toSet := by
    intro T P hTP a
    unfold EnclosedLevelInput.mval
    rw [val_slotListSet_of_pw _ (SlotCut.minus_pw _ _)]
    exact val_minus_sub _ hTP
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

end EncTwoLayouts

/-- The saved account after a successful withdrawal has shortfall at most `t₀ B`. -/
lemma savedAcct_short {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (I : EncFineDecisionInput n K k) {m : EncAuditMode} (hP : I.PassValidAud V inp (m.κ k))
    (hk : 1 ≤ k) {G' : Fin k → CakeSlot} (hG' : IsConsecutiveShellPartition hk I.shell G')
    {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ m.t₀ k * I.B a)
    (H : Lay k) (hheld : ∀ p ∈ H, Lay.isHeld p = true) (hpw : PW H.slots)
    (hU : slotListSet H.slots = slotListSet I.poolSlots) (a : Fin k) :
    (I.savedAcct inp G' H).G_div.rowShortfall ((I.savedAcct inp G' H).effScore V inp)
      (I.savedAcct inp G' H).M_acct a ≤ m.t₀ k * I.B a := by
  have hL := I.phys_post hP.phys hk (hP.shell_part hk) hP.R_sub hG' I.hosts.own₀ H hpw hU
  have hscore : (I.savedAcct inp G' H).effScore V inp =
      inp.score V (I.npLay I.hosts.own₀ G' ++ H).grantsOf := by
    funext a' l
    change inp.score V (I.npLay I.hosts.own₀ G' ++ H).grantsOf a' l +
      wslotRefundVal _ ((I.npLay I.hosts.own₀ G' ++ H).heldOf fun _ => 0) l = _
    rw [wslotRefundVal_heldOf_zero, add_zero]
  change inp.G.rowShortfall ((I.savedAcct inp G' H).effScore V inp) I.M₁ a ≤ _
  rw [hscore]
  have hcongr : inp.G.rowShortfall (inp.score V (I.npLay I.hosts.own₀ G' ++ H).grantsOf) I.M₁ a =
      inp.G.rowShortfall (I.A₂ shNew) I.M₁ a := by
    refine rowShortfall_congr (hP.M₁_perfect a) fun l hl => ?_
    rw [I.score_post₀Aud hP hshNew H hL hl, segVal_of_held hheld]
    ring
  rw [hcongr]
  exact hshort a

end PassFacts

/-! ## Part 9: The failed-calibration exit (Lemma C.3) -/

section C3

variable {n K k : ℕ}

lemma c3_gap {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode) :
    OracleDenseAuditF5.gGap k * (10 * m.Ktax k) ≤ ypow k 84 := by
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
  calc ypow k 17755 * ypow k 1245 * (10 * m.Ktax k)
      = 10 * ypow k 17755 * (ypow k 1245 * m.Ktax k) := by ring
    _ ≤ 10 * ypow k 17755 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ypow k 84 := by linarith

lemma Ktax_inv (m : EncAuditMode) (k : ℕ) : (m.Ktax k)⁻¹ = m.κ k := by
  unfold EncAuditMode.Ktax; rw [inv_inv]

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

lemma p_nonneg (i : Fin k) : 0 ≤ L.p i := by
  unfold p
  rcases L.calPassed <;> rcases L.cal_opt with _ | _ <;> simp

lemma p_of_passed (h : L.calPassed = true) (i : Fin k) : L.p i = 0 := by
  unfold p; rw [h]

lemma p_of_failed {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.Valid C_w V inp) {Z : CakeSlot} {a : Fin k} (hcal : L.calPassed = false)
    (hZ : L.cal_opt = some (Z, a)) (i : Fin k) :
    L.p i = |inp.mval V i Z.toSet - L.cVal i| := by
  unfold p; rw [hcal, hZ]; simp only; rw [hL.zVal_eq Z a hZ i]

/-- **The failed-calibration exit returns a measured division.** -/
theorem c3Stage_spec {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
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
    (hcal : L.calPassed = false) (hcov : ∀ i, L.mode.Ktax k * L.p i ≤ RVal i)
    (hatt : RVal u = L.mode.Ktax k * L.p u) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (4 * k)
      (L.c3Stage inp (L.passIn inp.depot L.wit0 R u RVal shVal (fun _ _ => 0) 0 0 0 0) G') := by
  classical
  set I : EncFineDecisionInput n K k := L.passIn inp.depot L.wit0 R u RVal shVal (fun _ _ => 0)
    0 0 0 0 with hI_def
  obtain ⟨Z, a, C, hcalZ, hC, hZd, haZ, hcpos, w, hw⟩ := hL.cal_fail hcal
  have hp := L.p_of_failed hL hcal hcalZ
  have hcS : I.cSlots = [C] := by
    rw [hI_def, passIn_cSlots]; unfold cSlots; rw [hC]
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
    calc L.p i = L.mode.κ k * (L.mode.Ktax k * L.p i) := by rw [← mul_assoc, hKκ, one_mul]
      _ ≤ L.mode.κ k * RVal i := mul_le_mul_of_nonneg_left (hcov i) hκ.le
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
      inp.depot Z a u (fun _ => 0) RVal (L.mode.Ktax k) 0 (L.mode.ω k) := by
    refine ⟨hvalid, fun i => by rw [heff]; exact hBpos i, hPpw, ?_, ?_, List.pairwise_singleton _ _,
      ?_, subset_refl _, ?_, ?_, fun _ => le_rfl, hRn, ?_, ?_, L.mode.Ktax_pos hk, ?_, ?_, ?_, ?_,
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
    · rw [Ktax_inv]
      have h1 : L.mode.κ k ≤ 1 / 4 := (L.mode.κ_le hk).trans ((OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 332 by norm_num)).trans ((OracleDenseAuditF5.ypow_one_le hk).trans (by norm_num)))
      have h2 : L.mode.ω k ≤ 1 / 4 := (OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 3652 by norm_num)).trans ((OracleDenseAuditF5.ypow_one_le hk).trans (by norm_num))
      linarith
    · rw [div_eq_mul_inv, Ktax_inv]
      have h1 : L.mode.κ k ≤ 1 / 1000 := (L.mode.κ_le hk).trans ((OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 332 by norm_num)).trans (OracleDenseAuditF5.ypow_one_le hk))
      have h2 : L.mode.ω k ≤ 1 / 1000 := (OracleDenseAuditF5.ypow_anti hk
        (show 1 ≤ 3652 by norm_num)).trans (OracleDenseAuditF5.ypow_one_le hk)
      linarith
    · rw [hcv, ← hp]; exact hatt
    · exact c3_gap hk L.mode
  unfold c3Stage
  rw [hcalZ, hC]
  refine ((OracleDenseProp334.runPropC3Failed_spec C_w hk h3).map fun o ho => ?_).mono_budget ?_
  · obtain ⟨hsem, hdone⟩ := ho
    obtain ⟨out, rfl⟩ := hdone ⟨w, by rw [hcv]; exact hw⟩
    exact hsem
  · rw [hpoolS]; simp only [List.length_cons, List.length_nil]; omega

end EncTwoLayouts

end C3

/-! ## Part 10: After a successful withdrawal -/

section PassStage

variable {n K k : ℕ}

/-- A funded signed attainer has signal range `g` in pool units. -/
lemma signal_of_funded {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode) {R c z : ℝ} (hR : 0 ≤ R)
    (hf : m.Ktax k * m.t_trig k * c ≤ R) (hz : R ≤ 200 * m.Ktax k * |z|) :
    m.gS k * (R + c) ≤ |z| := by
  have hκ := m.κ_pos hk
  have hKκ : m.κ k * m.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
  have htc : m.t_trig k * c ≤ m.κ k * R := by
    have h1 := mul_le_mul_of_nonneg_left hf hκ.le
    calc m.t_trig k * c = m.κ k * m.Ktax k * m.t_trig k * c := by rw [hKκ, one_mul]
      _ = m.κ k * (m.Ktax k * m.t_trig k * c) := by ring
      _ ≤ m.κ k * R := h1
  have htκ := m.t_le_κ hk
  have hzR : m.κ k * R ≤ 200 * |z| := by
    have h1 := mul_le_mul_of_nonneg_left hz hκ.le
    calc m.κ k * R ≤ m.κ k * (200 * m.Ktax k * |z|) := h1
      _ = 200 * |z| * (m.κ k * m.Ktax k) := by ring
      _ = 200 * |z| := by rw [hKκ, mul_one]
  unfold EncAuditMode.gS
  have : m.t_trig k * R ≤ m.κ k * R := mul_le_mul_of_nonneg_right htκ hR
  nlinarith

/-- An unfunded attainer: the reserve dominates the pool in every row. -/
lemma unfunded_facts {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode) {R c : Fin k → ℝ} {u : Fin k}
    (hRn : ∀ i, 0 ≤ R i) (hB : ∀ i, 0 < R i + c i)
    (hsh : ∀ a b, |c a / (R a + c a) - c b / (R b + c b)| < m.ω k)
    (hun : ¬ (m.Ktax k * m.t_trig k * c u ≤ R u)) (i : Fin k) :
    0 < c i ∧ R i ≤ 2 * (m.θ k + m.ω k) * c i := by
  rw [m.Ktax_mul_t hk] at hun
  push Not at hun
  have hθ := m.θ_pos hk
  have hθ3 := m.θ_le_third hk
  have hω : m.ω k ≤ 1 / 1000 := (OracleDenseAuditF5.ypow_anti hk
    (show 1 ≤ 3652 by norm_num)).trans (OracleDenseAuditF5.ypow_one_le hk)
  have hω0 := m.ω_pos hk
  have hu1 : 1 - m.θ k ≤ c u / (R u + c u) := by
    rw [le_div_iff₀ (hB u)]
    have := hRn u
    nlinarith
  have hi1 : 1 - m.θ k - m.ω k < c i / (R i + c i) := by
    have := (abs_lt.mp (hsh u i)).2
    linarith
  rw [lt_div_iff₀ (hB i)] at hi1
  have hBi := hB i
  have hRi := hRn i
  constructor
  · nlinarith
  · nlinarith

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

/-- What the marks guarantee about the anchor `R = anchorHost.prefixAt xR` and its attaining
row `u`. -/
structure MarkFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (w : EncWitness k) (xR : ℝ) (u : Fin k) (signed : Bool) (xf yf : Fin n → ℝ) : Prop where
  wit : L.IsWit w
  cov1 : ∀ i, L.τ1 i ≤ inp.mval V i (L.anchorHost.prefixAt xR).toSet
  pos : 0 < inp.mval V u (L.anchorHost.prefixAt xR).toSet
  fit : inp.mval V u (L.anchorHost.prefixAt xR).toSet ≤
    L.Fsh / (200 * k) * inp.mval V u inp.W_slot.toSet
  signedF : signed = true → ∃ a0, w = L.wit a0 ∧ L.p a0 < L.D_err a0 ∧
    (∀ i, xf (inp.reader i) = inp.mval V i (L.wit a0).X.toSet) ∧
    (∀ i, yf (inp.reader i) = inp.mval V i (L.wit a0).Y.toSet) ∧
    (∀ i, L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤
      inp.mval V i (L.anchorHost.prefixAt xR).toSet) ∧
    (L.mode.Ktax k * L.mode.t_trig k * L.cVal u ≤ inp.mval V u (L.anchorHost.prefixAt xR).toSet →
      inp.mval V u (L.anchorHost.prefixAt xR).toSet ≤
        200 * L.mode.Ktax k * |yf (inp.reader u) - xf (inp.reader u)|)
  unsignedF : signed = false → w = L.wit0 ∧
    inp.mval V u (L.anchorHost.prefixAt xR).toSet = L.mode.Ktax k * L.p u

lemma Ktax_D_le_τ1 (i : Fin k) : L.mode.Ktax k * L.D_err i ≤ L.τ1 i := by
  unfold τ1
  rcases Nat.eq_zero_or_pos k with h | h
  · exact absurd (Fin.elim0 (h ▸ i)) id
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (L.mode.Ktax_pos h).le

lemma Ktax_p_le_τ1 (i : Fin k) : L.mode.Ktax k * L.p i ≤ L.τ1 i := by
  unfold τ1
  rcases Nat.eq_zero_or_pos k with h | h
  · exact absurd (Fin.elim0 (h ▸ i)) id
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (L.mode.Ktax_pos h).le

/-- The depot is a private title of an enclosed call. -/
lemma depot_private {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) : inp.IsPrivateTitle inp.depot := by
  intro a b ha hb
  have h := (hinp.depot_private hj₀).1
  rw [h a ha, h b hb]

lemma sum_audCard_const_le {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) :
    ∑ _s : Fin k, audCard inp inp.depot ≤ k := by
  have h := audCard_le_one_of_private inp (depot_private hinp hj₀)
  calc ∑ _s : Fin k, audCard inp inp.depot ≤ ∑ _s : Fin k, 1 := Finset.sum_le_sum fun _ _ => h
    _ = k := by simp

/-- **The funded signed exchange.** -/
theorem exchRead_spec {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp) (hk : 1 ≤ k) {a0 : Fin k} {xR : ℝ}
    {u : Fin k} {RVal : Fin k → ℝ} {shVal shNew : Fin k → Fin k → ℝ} {xf yf : Fin n → ℝ}
    {G' : Fin k → CakeSlot}
    (hR : ∀ a, RVal a = inp.mval V a (L.anchorHost.prefixAt xR).toSet)
    (hcov : ∀ a, L.mode.Ktax k * L.D_err a ≤ RVal a)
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
          L.mode.e0_bound k * L.cVal i ∧
        |inp.mval V i (L.wit a0).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
          L.mode.e0_bound k * L.cVal i)
    (hsig : L.mode.gS k * (RVal u + L.cVal u) ≤ |yf (inp.reader u) - xf (inp.reader u)|) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (12 * k + 2 * inp.activeEdges.card + 3)
      (L.exchRead inp (L.wit a0) (L.anchorHost.prefixAt xR) u RVal shVal shNew xf yf G') := by
  classical
  unfold exchRead
  have hb1s := readAud_spec V inp (fun t => L.homeBk t 0) id
  have hb2s := readAud_spec V inp (fun t => L.homeBk t 0) (fun _ => inp.depot)
  have hc1 : ∑ s : Fin k, audCard inp (id s) ≤ k + inp.activeEdges.card := sum_audCard_le inp
  have hc2 := sum_audCard_const_le hinp hj₀
  refine (hb1s.bind fun b1 hb1 => hb2s.bind fun b2 hb2 =>
    (readAll_spec V inp (L.wit a0).hostX).bind fun hxf hhx =>
    (readAll_spec V inp (L.wit a0).hostY).bind
      (q₂ := 8 * k + inp.activeEdges.card + 3) fun hyf hhy => ?_).mono_budget ?_
  · set I' : EncFineDecisionInput n K k := L.passIn inp.depot (L.wit a0)
      (L.anchorHost.prefixAt xR) u RVal shVal
      (fun a t => if (a, t) ∈ inp.G.edges then b1 t (inp.reader a) else b2 t (inp.reader a))
      (fun a => hxf (inp.reader a) - xf (inp.reader a)) (fun a => xf (inp.reader a))
      (fun a => hyf (inp.reader a) - yf (inp.reader a)) (fun a => yf (inp.reader a)) with hI'
    have hP : I'.PassValidAud V inp (L.mode.κ k) :=
      L.passValid hL (Or.inr ⟨a0, rfl⟩) hR hsh hcov
    have hA : I'.ArmValidAud V inp (L.mode.κ k) (L.mode.e0_bound k) :=
      L.armValid hL (fun s a h => hb1 s a h) (fun s a h => hb2 s a h) hhx hhy hx hy hRz hbk hk
    have hB : ∀ a, I'.B a = RVal a + L.cVal a := fun _ => rfl
    have hh : I'.ExchHypAud V inp j₀ hk G' shNew L.mode :=
      ⟨hinp, hj, hP, hA, hG', hshNew, hshort, fun a => hBpos a⟩
    have hz : ∀ a, I'.z a = yf (inp.reader a) - xf (inp.reader a) := fun _ => rfl
    have hrange : ∃ i₁ i₂, L.mode.gS k ≤ I'.ySig i₂ - I'.ySig i₁ := by
      have hr : I'.ySig inp.r_ref = 0 := by
        unfold EncFineDecisionInput.ySig; rw [hA.ref_arms, zero_div]
      have hyu : L.mode.gS k ≤ |I'.ySig u| := by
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
    refine (I'.exchStage_specAud hh hrange hzmax).mono_budget ?_
    have hlen : (I'.payPool).2.length ≤ 1 := I'.payPool_other_len
    have haud := sum_image_readers_le inp
    have h2 : 2 * k * ((I'.payPool).2.length + 1) ≤ 4 * k := by
      have := Nat.mul_le_mul_left (2 * k) (show (I'.payPool).2.length + 1 ≤ 2 by omega)
      omega
    generalize 2 * k * ((I'.payPool).2.length + 1) = X at h2 ⊢
    omega
  · simp only [id] at hc1 ⊢
    omega

end EncTwoLayouts

end PassStage

section PassStageMain

variable {n K k : ℕ}

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

/-- **The stage after a successful withdrawal is correct.** -/
theorem passStage_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) {w : EncWitness k} {xR : ℝ} {u : Fin k} {signed : Bool} {xf yf : Fin n → ℝ}
    (hM : L.MarkFacts V inp w xR u signed xf yf) {RVal : Fin k → ℝ}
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
    Good C_w V inp (((14 * k + 4 * inp.activeEdges.card + 3 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j)
      (L.passStage inp w (L.anchorHost.prefixAt xR) u RVal signed xf yf G') := by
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
    (B := ((12 * k + 2 * inp.activeEdges.card + 3 : ℕ) : ℝ) + Q4) fun nf hnf => ?_) ?_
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
  have hcov : ∀ a, L.mode.Ktax k * L.D_err a ≤ RVal a := fun a =>
    (L.Ktax_D_le_τ1 a).trans ((hM.cov1 a).trans (hR a).ge)
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal
    (fun a s => of s (inp.reader a)) (fun _ _ => 0) 0 0 0 0 with hI_def
  have hP : I.PassValidAud V inp (L.mode.κ k) := L.passValid hL hM.wit hR hsh hcov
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
  split_ifs with hnull hshr hfund hsg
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
  · -- a funded signed signal: the exchange
    push Not at hnull hshr
    have hBpos : ∀ a, 0 < RVal a + L.cVal a := fun a =>
      lt_of_le_of_ne (by linarith [hRn a, hcn a]) (Ne.symm (hnull a))
    obtain ⟨a0, hw0, hpa, hx, hy, hRz, hsig⟩ := hM.signedF hsg
    subst hw0
    have hsig' := hsig (by rw [← hR]; exact hfund)
    rw [← hR] at hsig'
    have hbk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
        |inp.mval V i (L.wit a0).hostX.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
            L.mode.e0_bound k * L.cVal i ∧
          |inp.mval V i (L.wit a0).hostY.toSet - inp.mval V i (L.homeBk t 0).toSet| ≤
            L.mode.e0_bound k * L.cVal i := by
      rcases hL.wit_bk a0 hpa with h0 | h0
      · exfalso
        have hz := h0 u
        unfold zOf at hz
        rw [← hx u, ← hy u] at hz
        rw [hz, abs_zero, mul_zero] at hsig'
        linarith
      · exact h0
    have hsignal := signal_of_funded hk L.mode (hRn u) hfund hsig'
    have hRz' : ∀ i, L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤ RVal i :=
      fun i => (hRz i).trans (hR i).ge
    have hspec := L.exchRead_spec hinp hj hj₀ hL hk hR hcov hsh hG' hshN hshort hBpos hx hy
      hRz' hbk hsignal
    refine good_of_spec hspec ?_
    linarith
  · -- a funded calibration attainer: the failed-calibration exit
    push Not at hnull hshr
    have hBpos : ∀ a, 0 < RVal a + L.cVal a := fun a =>
      lt_of_le_of_ne (by linarith [hRn a, hcn a]) (Ne.symm (hnull a))
    obtain ⟨hw0, hatt⟩ := hM.unsignedF (by simpa using hsg)
    subst hw0
    have hcal : L.calPassed = false := by
      by_contra hc'
      have hpass : L.calPassed = true := by simpa using hc'
      rw [L.p_of_passed hpass, mul_zero] at hatt
      linarith [hM.pos]
    have hcovp : ∀ i, L.mode.Ktax k * L.p i ≤ RVal i := fun i =>
      (L.Ktax_p_le_τ1 i).trans ((hM.cov1 i).trans (hR i).ge)
    have hspec := L.c3Stage_spec hinp hj hL hk hP hG' hshN hshort hBpos hshr hcal hcovp
      (by rw [hR]; exact hatt)
    refine good_of_spec hspec ?_
    have h4 : ((4 * k : ℕ) : ℝ) ≤ ((12 * k + 2 * inp.activeEdges.card + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    linarith
  · -- an unfunded signal: the calibrated exit
    push Not at hnull hshr
    have hBpos : ∀ a, 0 < RVal a + L.cVal a := fun a =>
      lt_of_le_of_ne (by linarith [hRn a, hcn a]) (Ne.symm (hnull a))
    have huf := unfunded_facts hk L.mode hRn hBpos hshr hfund
    have hcpos : ∀ i, 0 < L.cVal i := fun i => (huf i).1
    have hκ := L.mode.κ_pos hk
    have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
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
    have hle : ∀ i, L.mode.Ktax k * L.p i ≤ RVal i → L.p i ≤ 4 * L.mode.t_trig k * L.cVal i := by
      intro i h
      have : L.p i ≤ L.mode.κ k * RVal i := by
        calc L.p i = L.mode.κ k * (L.mode.Ktax k * L.p i) := by rw [← mul_assoc, hKκ, one_mul]
          _ ≤ L.mode.κ k * RVal i := mul_le_mul_of_nonneg_left h hκ.le
      exact this.trans (hsmall i)
    have hCsome : ∃ C, L.C_opt = some C := by
      cases hC : L.C_opt with
      | none =>
          exfalso
          have h1 := hL.c_eq u
          unfold cSlots at h1; rw [hC] at h1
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
      have hp := L.p_of_failed hL hcal hZ w'
      have h1 := hle w' ((L.Ktax_p_le_τ1 w').trans ((hM.cov1 w').trans (hR w').ge))
      have h2 : L.cVal w' < L.p w' := by
        rw [hp]
        have : inp.mval V w' Z.toSet - L.cVal w' ≤ |inp.mval V w' Z.toSet - L.cVal w'| :=
          le_abs_self _
        linarith
      have h3 := hcpos w'
      nlinarith
    have hD : ∀ i, L.D_err i ≤ 100 * L.mode.t_trig k * L.cVal i := by
      intro i
      have h1 : L.D_err i ≤ L.mode.κ k * RVal i := by
        calc L.D_err i = L.mode.κ k * (L.mode.Ktax k * L.D_err i) := by
              rw [← mul_assoc, hKκ, one_mul]
          _ ≤ L.mode.κ k * RVal i := mul_le_mul_of_nonneg_left (hcov i) hκ.le
      have h2 := hsmall i
      have h3 : 0 ≤ L.mode.t_trig k * L.cVal i := mul_nonneg (L.mode.t_pos hk).le (hcn i)
      nlinarith
    have hcal := hL.calibrated C hC hcpos hpass hD
    refine Good.mono hcal ?_
    have : (0 : ℝ) ≤ ((12 * k + 2 * inp.activeEdges.card + 3 : ℕ) : ℝ) := by positivity
    linarith

end EncTwoLayouts

end PassStageMain

/-! ## Part 11: Withdrawing the anchor -/

section AfterMark

variable {n K k : ℕ}

/-- A discrepancy from a share gap against the reference buyer. -/
lemma disc_of_shares {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {S : CakeSlot} {i : Fin k}
    (hS : S.toSet ⊆ inp.W_slot.toSet) {α β : ℝ}
    (hr : α * inp.mval V inp.r_ref inp.W_slot.toSet ≤ inp.mval V inp.r_ref S.toSet)
    (hi : inp.mval V i S.toSet ≤ β * inp.mval V i inp.W_slot.toSet)
    (hgap : ypow k 18000 ≤ α - β) :
    (EnclosedLevelOutcome.discrepancy S i inp.r_ref).Sem C_w V inp := by
  refine ⟨hS, ?_⟩
  rw [OracleDenseAuditF5.disc_eq]
  have hWr := hinp.mval_pos inp.r_ref
  have hWi := hinp.mval_pos i
  have h1 : α ≤ inp.mval V inp.r_ref S.toSet / inp.mval V inp.r_ref inp.W_slot.toSet := by
    rw [le_div_iff₀ hWr]; exact hr
  have h2 : inp.mval V i S.toSet / inp.mval V i inp.W_slot.toSet ≤ β := by
    rw [div_le_iff₀ hWi]; exact hi
  rw [abs_sub_comm]
  refine hgap.trans (le_trans ?_ (le_abs_self _))
  linarith

lemma gap_anchor {k : ℕ} (hk : 1 ≤ k) {F : ℝ} (hF : ypow k 16000 ≤ F) :
    ypow k 18000 ≤ F - F / (200 * k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : F / (200 * k) ≤ F / 2 := by
    have hF0 : 0 ≤ F := (yN_pos hk 16000).le.trans hF
    apply div_le_div_of_nonneg_left hF0 (by norm_num) (by linarith)
  have h2 : ypow k 18000 ≤ ypow k 16000 / 2 := by
    have := OracleDenseAuditF5.ypow_anti hk (show 16001 ≤ 18000 by norm_num)
    have := OracleDenseAuditF5.ypow_succ_le hk 16000
    have := yN_pos hk 16000
    linarith
  linarith

lemma gap_shell {k : ℕ} (hk : 1 ≤ k) {F : ℝ} (hF : ypow k 16000 ≤ F) :
    ypow k 18000 ≤ F / k - 25 * (F / (200 * k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : F / k - 25 * (F / (200 * k)) = 7 / 8 * (F * (1 / k)) := by field_simp; ring
  rw [e, one_div_k_eq hk]
  have h1 : ypow k 18000 ≤ ypow k 16001 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
  have h2 : ypow k 16001 = ypow k 16000 * ypow k 1 := OracleDenseAuditF5.ypow_add' k rfl
  have h3 := yN_pos hk 1
  have h4 := yN_pos hk 16000
  have h5 : ypow k 16000 * ypow k 1 ≤ F * ypow k 1 := mul_le_mul_of_nonneg_right hF h3.le
  nlinarith

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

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
  rw [srcLay_eq, Lay.slots_append, srcTail_slots]
  exact List.mem_append_right _ (List.mem_append_left _ (by simp))

/-- **Withdrawing the marked anchor is correct.** -/
theorem afterMark_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) {w : EncWitness k} {xR : ℝ} {u : Fin k} {signed : Bool} {xf yf : Fin n → ℝ}
    (hM : L.MarkFacts V inp w xR u signed xf yf) :
    Good C_w V inp (((20 * k + 6 * inp.activeEdges.card + 3 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.afterMark inp hk w xR u signed xf yf) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  set Q4 := (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j with hQ4_def
  set R := L.anchorHost.prefixAt xR with hR_def
  unfold afterMark
  refine Good.mono (good_bind (readAll_spec V inp R) fun rf hrf =>
    good_bind (readRow_spec V (inp.reader u) (L.shG w.dst))
      (B := ((18 * k + 6 * inp.activeEdges.card + 3 : ℕ) : ℝ) + Q4) fun sf hsf => ?_) ?_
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
    refine Good.mono (good_bind hC4 (B := ((14 * k + 4 * inp.activeEdges.card + 3 : ℕ) : ℝ) + Q4)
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
        have hS : SrcHyp V inp L (oth w.dst) R Q (fun i => rf (inp.reader i))
            (fun i => qf (inp.reader i)) := by
          refine ⟨hL.src_phys _, hL.src_score _, hL.M_perfect _, fun a => ?_, hL.anchor_bk,
            hL.T_bk _, L.anchorHost.prefixAt_subset xR, ?_, hRQ, hR, hQv, hL.c_eq⟩
          · have h1 := hL.D_ge (oth w.dst) a
            have h2 := (L.Ktax_D_le_τ1 a).trans (hM.cov1 a)
            have hκ := L.mode.κ_pos hk
            have hKκ : L.mode.κ k * L.mode.Ktax k = 1 := mul_inv_cancel₀ hκ.ne'
            rw [hrf a]
            calc _ ≤ L.D_err a := h1
              _ = L.mode.κ k * (L.mode.Ktax k * L.D_err a) := by rw [← mul_assoc, hKκ, one_mul]
              _ ≤ L.mode.κ k * inp.mval V a R.toSet := mul_le_mul_of_nonneg_left h2 hκ.le
          · rw [oth_oth]; exact hQsub.trans (hP.subset_shell t)
        refine L.a2Outcome_sem hinp hj hS hk ⟨hw0, hw1⟩ (u := u) (i := i) ?_ ?_ ?_
        · rw [hqf u, hrf u]; exact hu
        · rw [hqf u]; exact hupos
        · rw [hqf i, hrf i]; exact hfail
      · have : (0 : ℝ) ≤ ((14 * k + 4 * inp.activeEdges.card + 3 : ℕ) : ℝ) := by positivity
        have h1 : ((k : ℕ) : ℝ) ≤ ((14 * k + 4 * inp.activeEdges.card + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        linarith
    | passed G' =>
      obtain ⟨hG', -, hcmp⟩ := hres
      exact L.passStage_good hCw0 hinp hj hj₀ hL hk hM hR hG' hcmp
  · exact absurd (hL.shell_part w.dst hk) hP

end EncTwoLayouts

end AfterMark

/-! ## Part 12: Marking the anchor -/

section MarkStage

variable {n K k : ℕ}

lemma gap_z {k : ℕ} (hk : 1 ≤ k) (m : EncAuditMode) {F : ℝ} (hF : ypow k 16000 ≤ F) :
    ypow k 18000 ≤ F * m.κ k / (400 * k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : F * m.κ k / (400 * k) = 5 / 2 * (F * m.κ k * ypow k 1) := by
    have h := one_div_k_eq hk
    calc F * m.κ k / (400 * k) = F * m.κ k * (1 / k) / 400 := by field_simp
      _ = F * m.κ k * (1000 * ypow k 1) / 400 := by rw [h]
      _ = 5 / 2 * (F * m.κ k * ypow k 1) := by ring
  rw [e]
  have h1 : ypow k 18000 ≤ ypow k 17246 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
  have h2 : ypow k 17246 = ypow k 16000 * ypow k 1245 * ypow k 1 := by
    rw [← OracleDenseAuditF5.ypow_add' k (rfl : 16000 + 1245 = 17245),
      ← OracleDenseAuditF5.ypow_add' k (rfl : 17245 + 1 = 17246)]
  have h3 := m.κ_ge hk
  have h4 := yN_pos hk 1
  have h5 := yN_pos hk 1245
  have h6 := yN_pos hk 16000
  have h7 : ypow k 16000 * ypow k 1245 ≤ F * m.κ k := mul_le_mul hF h3 h5.le (h6.le.trans hF)
  have h8 : ypow k 16000 * ypow k 1245 * ypow k 1 ≤ F * m.κ k * ypow k 1 :=
    mul_le_mul_of_nonneg_right h7 h4.le
  have h9 : 0 ≤ ypow k 16000 * ypow k 1245 * ypow k 1 := by positivity
  linarith

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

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
    simp [I0, EncFineDecisionInput.layout₀, EncFineDecisionInput.hostLay, Lay.slots, passIn]
  · rw [← h0.cover]
    refine subset_slotListSet_of_mem ?_
    simp [I0, EncFineDecisionInput.layout₀, EncFineDecisionInput.hostLay, Lay.slots, passIn]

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

lemma D_err_nonneg {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.Valid C_w V inp) (i : Fin k) : 0 ≤ L.D_err i :=
  (inp.G.rowShortfall_nonneg_of_mem _ (hL.M_perfect 0 i)).trans (hL.D_ge 0 i)

lemma τ1_nonneg (hk : 1 ≤ k) (i : Fin k) : 0 ≤ L.τ1 i := by
  unfold τ1
  exact mul_nonneg (L.mode.Ktax_pos hk).le ((L.p_nonneg i).trans (le_max_right _ _))

/-- **Marking the anchor is correct.** -/
theorem markStage_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) {wf af : Fin n → ℝ}
    (hwf : ∀ a, wf (inp.reader a) = inp.mval V a inp.W_slot.toSet)
    (haf : ∀ a, af (inp.reader a) = inp.mval V a L.anchorHost.toSet)
    (hdem : ¬ ∀ i, L.D_err i = 0 ∧ L.p i = 0) :
    Good C_w V inp (((24 * k + 6 * inp.activeEdges.card + 3 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.markStage inp hk wf af) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  set Q4 := (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j with hQ4_def
  have hKpos := L.mode.Ktax_pos hk
  have hFk : ∀ i, L.τ1 i ≤ L.Fsh / (200 * k) * inp.mval V i inp.W_slot.toSet := fun i => hL.dem_fit i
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
    have hτ : ∀ i, 0 ≤ L.τ1 i ∧ L.τ1 i ≤ inp.mval V i L.anchorHost.toSet :=
      fun i => ⟨L.τ1_nonneg hk i, by rw [← haf]; exact h1 i⟩
    refine Good.mono (good_bind (cutMarks_spec V inp L.anchorHost L.τ1 hτ)
      (B := ((23 * k + 6 * inp.activeEdges.card + 3 : ℕ) : ℝ) + Q4) fun x hx => ?_) ?_
    rotate_left
    · push_cast; linarith
    have hpos : ∃ i, 0 < L.τ1 i := by
      push Not at hdem
      obtain ⟨i, hi⟩ := hdem
      refine ⟨i, ?_⟩
      unfold τ1
      have hD0 := L.D_err_nonneg hL i
      have hp0 := L.p_nonneg i
      have : 0 < max (L.D_err i) (L.p i) := by
        by_cases hD : L.D_err i = 0
        · exact lt_of_lt_of_le (lt_of_le_of_ne hp0 (Ne.symm (hi hD))) (le_max_right _ _)
        · exact lt_of_lt_of_le (lt_of_le_of_ne hD0 (Ne.symm hD)) (le_max_left _ _)
      exact mul_pos hKpos this
    have hu0pos : 0 < L.τ1 (argmaxFin hk x) := argmax_pos hk hx hpos
    have hxle : ∀ i, x i ≤ x (argmaxFin hk x) := fun i => le_argmaxFin hk x i
    have hcov1x : ∀ i, L.τ1 i ≤
        inp.mval V i (L.anchorHost.prefixAt (x (argmaxFin hk x))).toSet := fun i => by
      rw [← (hx i).2.2]; exact mval_prefix_mono V inp _ (hxle i) i
    have hRu0 : inp.mval V (argmaxFin hk x)
        (L.anchorHost.prefixAt (x (argmaxFin hk x))).toSet = L.τ1 (argmaxFin hk x) :=
      (hx (argmaxFin hk x)).2.2
    split_ifs with hD
    · -- a shortfall attainer: read its witness
      refine Good.mono (good_bind (readAll_spec V inp (L.wit (argmaxFin hk x)).X) fun xf hxf =>
        good_bind (readAll_spec V inp (L.wit (argmaxFin hk x)).Y)
          (B := ((21 * k + 6 * inp.activeEdges.card + 3 : ℕ) : ℝ) + Q4) fun yf hyf => ?_) ?_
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
          (B := ((20 * k + 6 * inp.activeEdges.card + 3 : ℕ) : ℝ) + Q4) fun y hy => ?_) ?_
        rotate_left
        · push_cast; linarith
        have hyle : ∀ i, y i ≤ y (argmaxFin hk y) := fun i => le_argmaxFin hk y i
        have hzcov : ∀ xR, y (argmaxFin hk y) ≤ xR → ∀ i,
            L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)| ≤
              inp.mval V i (L.anchorHost.prefixAt xR).toSet := by
          intro xR hxR i
          rw [← (hy i).2.2]
          exact mval_prefix_mono V inp _ ((hyle i).trans hxR) i
        have hzw : ∀ i, zOf V inp (L.wit (argmaxFin hk x)) i =
            yf (inp.reader i) - xf (inp.reader i) := by
          intro i; unfold zOf; rw [hxf, hyf]
        split_ifs with hyx
        · -- the first marks attain
          refine L.afterMark_good hCw0 hinp hj hj₀ hL hk
            ⟨Or.inr ⟨argmaxFin hk x, rfl⟩, hcov1x, by rw [hRu0]; exact hu0pos,
              by rw [hRu0]; exact hFk _,
              fun _ => ⟨argmaxFin hk x, rfl, hD, hxf, hyf, hzcov _ hyx, ?_⟩,
              fun h => absurd h (by simp)⟩
          intro hfund
          rw [hRu0] at hfund ⊢
          have hmax : max (L.D_err (argmaxFin hk x)) (L.p (argmaxFin hk x)) =
              L.D_err (argmaxFin hk x) := max_eq_left hD.le
          unfold τ1 at hfund ⊢
          rw [hmax] at hfund ⊢
          have htc : L.mode.t_trig k * L.cVal (argmaxFin hk x) ≤ L.D_err (argmaxFin hk x) := by
            have h' : L.mode.Ktax k * (L.mode.t_trig k * L.cVal (argmaxFin hk x)) ≤
                L.mode.Ktax k * L.D_err (argmaxFin hk x) := by linarith
            exact le_of_mul_le_mul_left h' hKpos
          have hcv := hL.wit_cover _ hD htc
          rw [hzw] at hcv
          nlinarith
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
              fun h => absurd h (by simp)⟩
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
      push Not at hD
      refine Good.mono (L.afterMark_good (signed := false) (xf := wf) (yf := wf) hCw0 hinp hj hj₀
        hL hk ⟨Or.inl rfl, hcov1x, by rw [hRu0]; exact hu0pos, by rw [hRu0]; exact hFk _,
          fun h => absurd h (by simp), fun _ => ⟨rfl, ?_⟩⟩) ?_
      · rw [hRu0]
        unfold τ1
        rw [max_eq_right hD]
      · push_cast; linarith

end EncTwoLayouts

end MarkStage

/-! ## Part 13: Nothing owed, the main theorem and the query budget -/

section Main

variable {n K k : ℕ}

namespace EncTwoLayouts

variable (L : EncTwoLayouts n K k)

lemma srcLay_heldSlots (d : Fin k) (s : Fin 2) : (L.srcLay d s).heldSlots = L.cSlots := by
  rw [srcLay_eq, heldSlots_append, heldSlots_of_owned _ (by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ownedLay_owned _ p hp
      · exact L.bk2Lay_owned _ _ p hp), List.nil_append, heldSlots_append,
    heldSlots_of_owned _ (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl),
    List.nil_append, heldSlots_of_held _ (L.cHeld_held 0), cHeld_slots]

/-- **Nothing is owed.** -/
theorem zeroBranch_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (hL : L.Valid C_w V inp)
    (hk : 1 ≤ k) (hzero : ∀ i, L.D_err i = 0 ∧ L.p i = 0) :
    Good C_w V inp ((1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.zeroBranch inp) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  have hph := hL.src_phys 0
  have hfav : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.score V (L.srcLay inp.depot 0).grantsOf a b ≤
        inp.score V (L.srcLay inp.depot 0).grantsOf a (L.M_open 0 a) := by
    intro a b hab
    have h1 := inp.G.sub_le_rowShortfall (L.A_open 0) (L.M_open 0) hab
    have h2 := hL.D_ge 0 a
    rw [(hzero a).1] at h2
    rw [← hL.src_score 0 a b hab, ← hL.src_score 0 a _ (hL.M_perfect 0 a)]
    linarith
  unfold zeroBranch
  cases hC : L.C_opt with
  | none =>
    refine good_pure ⟨?_, hL.M_perfect 0, hfav⟩ hQ4
    have hcov := Lay.slotCover hph
    rw [srcLay_heldSlots] at hcov
    unfold cSlots at hcov
    rw [hC] at hcov
    exact hcov
  | some C =>
    simp only
    split_ifs with hnull
    · -- a null row on the reserve
      have hheld : ∀ a, inp.mval V a (slotListSet (L.srcLay inp.depot 0).heldSlots) = L.cVal a := by
        intro a; rw [srcLay_heldSlots, hL.c_eq]
      have hv : (acctOf (L.srcLay inp.depot 0) inp.G (L.M_open 0)).Valid V inp := by
        refine acctOf_valid V inp hk hph ?_ (subset_refl _) (hL.M_perfect 0) ?_ ?_
        · intro p hp hph'
          rw [srcLay_eq] at hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · rw [ownedLay_owned _ p hp] at hph'; exact absurd hph' (by simp)
            · rw [L.bk2Lay_owned _ _ p hp] at hph'; exact absurd hph' (by simp)
          · rcases List.mem_append.mp hp with hp | hp
            · simp at hp; rcases hp with rfl | rfl <;> simp [Lay.isHeld] at hph'
            · unfold cHeld at hp; rw [hC] at hp; simp at hp; rw [hp]; simp [Lay.statOf]
        · intro a b hab hnot; exact absurd hab hnot
        · intro a
          rw [hheld]
          have h0 : inp.G.rowShortfall (inp.score V (L.srcLay inp.depot 0).grantsOf) (L.M_open 0) a =
              inp.G.rowShortfall (L.A_open 0) (L.M_open 0) a :=
            rowShortfall_congr (hL.M_perfect 0 a) fun l hl => (hL.src_score 0 a l hl).symm
          rw [h0]
          have h1 := hL.D_ge 0 a
          rw [(hzero a).1] at h1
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
        have hp := L.p_of_failed hL hcal hZ w'
        rw [(hzero w').2] at hp
        have : inp.mval V w' Z.toSet - L.cVal w' ≤ |inp.mval V w' Z.toSet - L.cVal w'| :=
          le_abs_self _
        linarith [hcpos w']
      have hD : ∀ i, L.D_err i ≤ 100 * L.mode.t_trig k * L.cVal i := by
        intro i
        rw [(hzero i).1]
        have := L.mode.t_pos hk
        have := hcpos i
        positivity
      exact hL.calibrated C hC hcpos hpass hD

end EncTwoLayouts

/-- The weight constant of the decision table. -/
noncomputable def C_w_enc_aud : ℝ := 20000

lemma C_w_enc_aud_pos : 0 < C_w_enc_aud := by unfold C_w_enc_aud; norm_num

/-- Explicit count of the queries before the calibrated exit. -/
noncomputable def auditQueries (inp : EnclosedLevelInput n K k) : ℕ :=
  26 * k + 6 * inp.activeEdges.card + 3

/-- **The decision table, with its explicit count.** -/
theorem runEncBotAudit_good {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    {L : EncTwoLayouts n K k} (hL : L.Valid C_w V inp) :
    Good C_w V inp ((auditQueries inp : ℝ) + (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j)
      (runEncBotAudit inp L) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  unfold runEncBotAudit
  split_ifs with hzero
  · refine Good.mono (L.zeroBranch_good hCw0 hL hk hzero) ?_
    have : (0 : ℝ) ≤ (auditQueries inp : ℝ) := by positivity
    linarith
  · refine Good.mono (good_bind (readAll_spec V inp inp.W_slot) fun wf hwf =>
      good_bind (readAll_spec V inp L.anchorHost) fun af haf =>
        L.markStage_good hCw0 hinp hj hj₀ hL hk (fun a => hwf a) (fun a => haf a) hzero) ?_
    unfold auditQueries
    push_cast
    linarith

/-- The count fits a quarter of the level budget at the last scale. -/
lemma auditQueries_le_budget {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {C_w : ℝ}
    (hCw : C_w_enc_aud ≤ C_w) :
    (auditQueries inp : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
  set H := GlobalComplexity.levelsH K with hH
  have hTK := OracleLastEnclosed.scaleT_levelsH_le_of_large hinp.K_cutoff
  rw [← hH] at hTK
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hkK := hinp.k_le
  have haud := hinp.audience
  rw [hj, Nat.add_sub_cancel] at haud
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
  have hA : GlobalComplexity.budgetA K H = (K : ℝ) ^ 2 / T := rfl
  rw [hA] at haud
  unfold C_aud at haud
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans hk hkK
  have hkKr : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hKP : (K : ℝ) ≤ (K : ℝ) ^ 2 / P := by
    rw [le_div_iff₀ hPpos, sq]
    exact mul_le_mul_of_nonneg_left hPK (by linarith)
  have hact : (inp.activeEdges.card : ℝ) ≤ 601 * ((K : ℝ) ^ 2 / P) :=
    haud.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hPpos hPT)
      (by norm_num))
  have hcount : (auditQueries inp : ℝ) = 26 * k + 6 * inp.activeEdges.card + 3 := by
    unfold auditQueries; push_cast; ring
  rw [hcount, hW]
  have hCw' : (20000 : ℝ) ≤ C_w := hCw
  have hX : 0 ≤ (K : ℝ) ^ 2 / P := by positivity
  have h1 : C_w * (K : ℝ) ^ 2 / P = C_w * ((K : ℝ) ^ 2 / P) := by ring
  rw [h1]
  have h2 : 20000 * ((K : ℝ) ^ 2 / P) ≤ C_w * ((K : ℝ) ^ 2 / P) :=
    mul_le_mul_of_nonneg_right hCw' hX
  nlinarith

/-- **The `E = ∅` decision table of an enclosed last-scale call on two layouts (Lemma C.5 with
Section F.5).** On a valid input, every run returns an outcome satisfying
`EnclosedLevelOutcome.Sem` within half of the level-`(H + 1)` budget, including the calibrated
exit's quarter. -/
theorem runEncBotAudit_spec {n K k : ℕ} {C_w : ℝ} (hCw : C_w_enc_aud ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayouts n K k) (hL : L.Valid C_w V inp) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runEncBotAudit inp L) := by
  have hCw0 : 0 ≤ C_w := C_w_enc_aud_pos.le.trans hCw
  have h := runEncBotAudit_good hCw0 hinp hj hj₀ hL
  have hb := auditQueries_le_budget hinp hj hCw
  refine SpecDep.mono h fun out q ⟨hq, hsem⟩ => ⟨?_, hsem⟩
  linarith

end Main

end LeanCubic.UpperBound.OracleEncBotAudit
