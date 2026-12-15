import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The last scale, fine branch: the calibrated exit

This module is the fourth part of the fine last-scale branch of Lemma C.5
(`good_docs/cubic_cake_cutting.tex`, lines 2192–2213, 3101 and 3124). When the Section F.5 audit ends
at the calibrated outcome `D̂_i ≤ C_cal t_F c_i` for every row, the protocol undoes the anchor
withdrawal and the shell shifts, keeps the first layout on `(0, 1] \ C0` with the intact reserve
`C0`, and pays all nominated marks on `C0`.

## Part A: The calibrated numerics

Put `x = (1000 k)^{-83}`, `q = x^6`, `t_F = x^16` (`fineTrig`), `u = q (1000 k)^{-6}` (`calGain`) and
`h = u / (32 (1000 k)^4)` (`markThr`), and let `0 < P ≤ (1000 k)^4` bound the signed-list coefficient
and `C_cal ≤ 1000`.

* `not_lowWindow_fail_of_calibrated`, `not_highWindow_fail_of_calibrated`: at the calibrated outcome
  neither window check can have failed, since a failed check gives a discrepancy of at least
  `(q / 16) b` or `(h / P) b`, both above `C_cal t_F b`.
* `markGap_of_calibrated`: a nominated edge, whose gap passed the high-window check, keeps a gap of
  at least `h - P C_cal t_F ≥ h / 2` in units of `C0`.
* `rowShort_of_calibrated`: every ordinary shortfall is at most `P C_cal t_F ≤ h / (16 k^3)` in units
  of `C0`.
* `fine_cal_numerics` collects these with the exponent identities and `k P t_F ≤ h`, i.e. the
  calibrated gain `q / (32 N^{10})` dominates `k P_list t_F` (line 3124).

## Part B: Open-edge payments that count the slots they record

`LayoutOpenValid` asks for the layout table only on the open incidences of `G`.
`compactExitOpen_valid` and `payOpenOn_spec` re-prove `compactExit_valid` and `payOpen_spec` of
`OracleLastStep2c` under this weaker hypothesis and bound `readLen` of the outcome. The trees are the
ones of `OracleLastStep2c`, so the table is never needed off `G`, and the caller makes no readings
there.

## Part C: The payment on the intact reserve

* `payMarksGoal`, `payMarksGoal_spec`: `payMarksOpen` for a payment goal (`MarkGoal`), i.e. deleting
  the marks, or splitting along the graph without them when it is not elementary.
* `calGoal`: deletion when the graph without the marks is elementary, splitting otherwise.
  `markGoal_calGoal` shows that the Lemma C.2 outcome makes this goal admissible (the marks are
  nonempty when they are deleted), and `lastCharge_of_calGoal` gives the charge
  `min(m, max deg) / 32` of a continuation.
* `runFineCalibratedPay`: read `C0` in every buyer (`k` queries) and pay the marks on `C0` at
  threshold `h / 2` with increment `h / (2k)`.
* `runFineCalibratedPay_spec_of_bounds`, `runFineCalibratedPay_spec`,
  `runFineCalibratedPay_spec_ctx`: the result is a valid outcome on `(0, 1]` with `LastCharge`,
  recording at most five slots (in fact three), within `payOpenBound k |G| 1 + 2k` queries.
-/

namespace LeanCubic.UpperBound.OracleLastFineCalPay

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part A: The calibrated numerics -/

/-- The fine trigger `t_F = x^16`. -/
noncomputable def fineTrig (k : ℕ) : ℝ := xBase k ^ 16

/-- The calibrated gain `u = q / N^6 = x^6 (1000 k)^{-6}`. -/
noncomputable def calGain (k : ℕ) : ℝ := lastQ k * ypow k 6

/-- The mark threshold `h = u / (32 N^4)` of the high-window test. -/
noncomputable def markThr (k : ℕ) : ℝ := calGain k / (32 * (1000 * (k : ℝ)) ^ 4)

/-- The bound `(1000 k)^4 · 1000 · t_F` on the signed-list error `P_list C_cal t_F`. -/
noncomputable def listErr (k : ℕ) : ℝ := (1000 * (k : ℝ)) ^ 4 * (1000 * fineTrig k)

lemma xBase_eq_ypow (k : ℕ) : xBase k = ypow k 83 := by
  unfold xBase; rw [ypow_def]

lemma fineTrig_eq_ypow (k : ℕ) : fineTrig k = ypow k 1328 := by
  unfold fineTrig; rw [xBase_eq_ypow, ypow_def, ypow_def, ← pow_mul]

lemma calGain_eq_ypow (k : ℕ) : calGain k = ypow k 504 := by
  unfold calGain; rw [lastQ_eq_ypow, ← ypow_add]

lemma pow_four_eq_inv_ypow (k : ℕ) : (1000 * (k : ℝ)) ^ 4 = (ypow k 4)⁻¹ := by
  rw [ypow_def, inv_pow, inv_inv]

lemma markThr_eq_ypow {k : ℕ} (hk : 1 ≤ k) : markThr k = ypow k 508 / 32 := by
  have h4 := ypow_pos hk 4
  unfold markThr
  rw [calGain_eq_ypow, pow_four_eq_inv_ypow, show (508 : ℕ) = 504 + 4 by norm_num, ypow_add]
  field_simp

lemma listErr_eq_ypow {k : ℕ} (hk : 1 ≤ k) : listErr k = 1000 * ypow k 1324 := by
  have h4 := ypow_pos hk 4
  unfold listErr
  rw [fineTrig_eq_ypow, pow_four_eq_inv_ypow, show (1328 : ℕ) = 4 + 1324 by norm_num, ypow_add]
  field_simp

section Numeric

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma ypow_two_le : ypow k 2 ≤ 1 / 1000000 := by
  have h1 := yB_le hk
  have h0 := (yB_pos hk).le
  rw [show (2 : ℕ) = 1 + 1 by norm_num, ypow_add]
  calc ypow k 1 * ypow k 1 ≤ (1 / 1000) * (1 / 1000) := mul_le_mul h1 h1 h0 (by norm_num)
    _ = 1 / 1000000 := by norm_num

/-- `ypow k (a + 2) ≤ ypow k a / 10^6`. -/
lemma ypow_add_two_le (a : ℕ) : ypow k (a + 2) ≤ ypow k a / 1000000 := by
  rw [ypow_add]
  have h2 := ypow_two_le hk
  have ha := ypow_pos hk a
  calc ypow k a * ypow k 2 ≤ ypow k a * (1 / 1000000) := mul_le_mul_of_nonneg_left h2 ha.le
    _ = ypow k a / 1000000 := by ring

lemma fineTrig_pos : 0 < fineTrig k := by rw [fineTrig_eq_ypow]; exact ypow_pos hk _

lemma markThr_pos : 0 < markThr k := by
  rw [markThr_eq_ypow hk]; have := ypow_pos hk 508; positivity

lemma listErr_nonneg : 0 ≤ listErr k := by
  rw [listErr_eq_ypow hk]; have := ypow_pos hk 1324; positivity

/-- `1000 t_F < q / 16`. -/
lemma thousand_fineTrig_lt_q : 1000 * fineTrig k < lastQ k / 16 := by
  rw [fineTrig_eq_ypow, lastQ_eq_ypow]
  have h1 : ypow k 1328 ≤ ypow k 500 := ypow_anti hk (by norm_num)
  have h2 := ypow_add_two_le hk 498
  have h3 := ypow_pos hk 498
  norm_num at h2 ⊢
  linarith

/-- `1000 t_F < h / (1000 k)^4`. -/
lemma thousand_fineTrig_lt_mark : 1000 * fineTrig k < markThr k / (1000 * (k : ℝ)) ^ 4 := by
  rw [fineTrig_eq_ypow, markThr_eq_ypow hk, pow_four_eq_inv_ypow, div_inv_eq_mul,
    div_mul_eq_mul_div, ← ypow_add]
  have h1 : ypow k 1328 ≤ ypow k 514 := ypow_anti hk (by norm_num)
  have h2 := ypow_add_two_le hk 512
  have h3 := ypow_pos hk 512
  norm_num at h2 ⊢
  linarith

/-- `(1000 k)^4 · 1000 t_F ≤ h / (16 k^3)`. -/
lemma listErr_le_mark_div : listErr k ≤ markThr k / (16 * (k : ℝ) ^ 3) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkk : (k : ℝ) ^ 3 ≤ (ypow k 3)⁻¹ := by
    rw [ypow_def, inv_pow, inv_inv]
    have : (k : ℝ) ≤ 1000 * k := by linarith
    exact pow_le_pow_left₀ hk0.le this 3
  have h3 := ypow_pos hk 3
  have hm := markThr_pos hk
  have hstep : markThr k * ypow k 3 / 16 ≤ markThr k / (16 * (k : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (k : ℝ) ^ 3 * ypow k 3 ≤ 1 := by
      calc (k : ℝ) ^ 3 * ypow k 3 ≤ (ypow k 3)⁻¹ * ypow k 3 :=
            mul_le_mul_of_nonneg_right hkk h3.le
        _ = 1 := inv_mul_cancel₀ h3.ne'
    nlinarith
  refine le_trans ?_ hstep
  rw [listErr_eq_ypow hk, markThr_eq_ypow hk, div_mul_eq_mul_div, ← ypow_add]
  have h1 : ypow k 1324 ≤ ypow k 513 := ypow_anti hk (by norm_num)
  have h2 := ypow_add_two_le hk 511
  have h4 := ypow_pos hk 511
  norm_num at h2 ⊢
  linarith

/-- `h / (16 k^3) ≤ h / 2`. -/
lemma mark_div_le_half : markThr k / (16 * (k : ℝ) ^ 3) ≤ markThr k / 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm := markThr_pos hk
  apply div_le_div_of_nonneg_left hm.le (by norm_num)
  have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
  linarith

end Numeric

/-! ### At the calibrated outcome -/

section Calibrated

variable {k : ℕ} (hk : 1 ≤ k) {C_cal P : ℝ} (hC : C_cal ≤ 1000)
include hk hC

omit hk hC in
/-- At the calibrated outcome a normalized discrepancy `D ≤ C_cal t_F b` of a row with reserve
share `b > 0` costs at most `P C_cal t_F` in reserve units. -/
lemma listTerm_le_of_calibrated (hP0 : 0 ≤ P) {D b : ℝ} (hb : 0 < b)
    (hcal : D ≤ C_cal * fineTrig k * b) : P * (D / b) ≤ P * C_cal * fineTrig k := by
  have h1 : D / b ≤ C_cal * fineTrig k := by rw [div_le_iff₀ hb]; exact hcal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hP0

/-- `P C_cal t_F ≤ (1000 k)^4 · 1000 t_F` for `0 ≤ P ≤ (1000 k)^4`. -/
lemma listCoef_le_listErr (hP0 : 0 ≤ P) (hP : P ≤ (1000 * (k : ℝ)) ^ 4) :
    P * C_cal * fineTrig k ≤ listErr k := by
  have ht := fineTrig_pos hk
  have h1 : P * C_cal * fineTrig k ≤ P * (1000 * fineTrig k) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC ht.le) hP0
  have h2 : P * (1000 * fineTrig k) ≤ (1000 * (k : ℝ)) ^ 4 * (1000 * fineTrig k) :=
    mul_le_mul_of_nonneg_right hP (by positivity)
  unfold listErr
  linarith

/-- **No failed low-window check at the calibrated outcome.** A failed low-window check gives a
discrepancy `D ≥ (q / 16) b`, while the calibrated outcome bounds it by `C_cal t_F b < (q / 16) b`. -/
theorem not_lowWindow_fail_of_calibrated {D b : ℝ} (hb : 0 < b)
    (hcal : D ≤ C_cal * fineTrig k * b) (hfail : lastQ k / 16 * b ≤ D) : False := by
  have ht := fineTrig_pos hk
  have h1 := thousand_fineTrig_lt_q hk
  have h2 : C_cal * fineTrig k * b ≤ 1000 * fineTrig k * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ht.le) hb.le
  have h3 : 1000 * fineTrig k * b < lastQ k / 16 * b := mul_lt_mul_of_pos_right h1 hb
  linarith

/-- **No failed high-window check at the calibrated outcome.** A failed high-window check gives a
discrepancy `D ≥ (h / P) b` with `P ≤ (1000 k)^4`, while the calibrated outcome bounds it by
`C_cal t_F b < (h / P) b`. -/
theorem not_highWindow_fail_of_calibrated (hP0 : 0 < P) (hP : P ≤ (1000 * (k : ℝ)) ^ 4) {D b : ℝ}
    (hb : 0 < b) (hcal : D ≤ C_cal * fineTrig k * b) (hfail : markThr k / P * b ≤ D) : False := by
  have ht := fineTrig_pos hk
  have hm := markThr_pos hk
  have h1 := thousand_fineTrig_lt_mark hk
  have h4 : markThr k / (1000 * (k : ℝ)) ^ 4 ≤ markThr k / P :=
    div_le_div_of_nonneg_left hm.le hP0 hP
  have h2 : C_cal * fineTrig k * b ≤ 1000 * fineTrig k * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ht.le) hb.le
  have h3 : 1000 * fineTrig k * b < markThr k / P * b := mul_lt_mul_of_pos_right (by linarith) hb
  linarith

/-- **Marked gaps at the calibrated outcome.** A nominated edge passed the high-window check, so
its layout gap in reserve units is at least `h - P (D / b)`, hence at least `h - listErr ≥ h / 2`. -/
theorem markGap_of_calibrated (hP0 : 0 ≤ P) (hP : P ≤ (1000 * (k : ℝ)) ^ 4) {D b g : ℝ}
    (hb : 0 < b) (hcal : D ≤ C_cal * fineTrig k * b) (hgap : markThr k - P * (D / b) ≤ g) :
    markThr k - listErr k ≤ g ∧ markThr k / 2 ≤ g := by
  have h1 := listTerm_le_of_calibrated hP0 hb hcal
  have h2 := listCoef_le_listErr hk hC hP0 hP
  have h3 := listErr_le_mark_div hk
  have h4 := mark_div_le_half hk
  constructor <;> linarith

/-- **Ordinary shortfalls at the calibrated outcome.** A row whose shortfall in reserve units is at
most `P (D / b)` has shortfall at most `P C_cal t_F ≤ h / (16 k^3)`. -/
theorem rowShort_of_calibrated (hP0 : 0 ≤ P) (hP : P ≤ (1000 * (k : ℝ)) ^ 4) {D b s : ℝ}
    (hb : 0 < b) (hcal : D ≤ C_cal * fineTrig k * b) (hs : s ≤ P * (D / b)) :
    s ≤ P * C_cal * fineTrig k ∧ P * C_cal * fineTrig k ≤ markThr k / (16 * (k : ℝ) ^ 3) := by
  have h1 := listTerm_le_of_calibrated hP0 hb hcal
  have h2 := listCoef_le_listErr hk hC hP0 hP
  have h3 := listErr_le_mark_div hk
  constructor <;> linarith

end Calibrated

/-- `k P t_F ≤ h` for `P ≤ (1000 k)^4`: at the last scale the calibrated gain
`h = q / (32 N^{10})` dominates the signed-list error `k P_list t_F`. -/
lemma k_listCoef_le_markThr {k : ℕ} (hk : 1 ≤ k) {P : ℝ}
    (hP : P ≤ (1000 * (k : ℝ)) ^ 4) : (k : ℝ) * P * fineTrig k ≤ markThr k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht := fineTrig_pos hk
  have h1 : (k : ℝ) * P * fineTrig k ≤ (k : ℝ) * ((1000 * (k : ℝ)) ^ 4 * fineTrig k) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP ht.le) hk0
  have h2 : (k : ℝ) * ((1000 * (k : ℝ)) ^ 4 * fineTrig k) = ypow k 1323 / 1000 := by
    rw [fineTrig_eq_ypow, pow_four_eq_inv_ypow, show (1328 : ℕ) = 4 + 1 + 1323 by norm_num,
      ypow_add, ypow_add]
    have h4 := ypow_pos hk 4
    have hkB := k_mul_yB hk
    field_simp
    linear_combination (1000 * ypow k 1323) * hkB
  have h3 : ypow k 1323 ≤ ypow k 510 := ypow_anti hk (by norm_num)
  have h5 := ypow_add_two_le hk 508
  have h6 := ypow_pos hk 508
  rw [markThr_eq_ypow hk]
  norm_num at h5
  linarith

/-- **The calibrated numerics of the fine exit** (`2 ≤ k`, `x = (1000 k)^{-83}`, `q = x^6`,
`t_F = x^16`, `u = q (1000 k)^{-6}`, `h = u / (32 (1000 k)^4)`, `0 < P ≤ (1000 k)^4`,
`C_cal ≤ 1000`). At the calibrated outcome `D_i ≤ C_cal t_F b_i`:
neither window check can have failed, every nominated edge keeps a gap of at least `h / 2` in
reserve units, every ordinary shortfall is at most `P C_cal t_F ≤ h / (16 k^3)` in reserve units,
and `k P t_F ≤ h`. -/
theorem fine_cal_numerics {k : ℕ} (hk : 2 ≤ k) {C_cal P : ℝ} (hC : C_cal ≤ 1000) (hP0 : 0 < P)
    (hP : P ≤ (1000 * (k : ℝ)) ^ 4) :
    xBase k = ypow k 83 ∧ lastQ k = ypow k 498 ∧ fineTrig k = ypow k 1328 ∧
    calGain k = ypow k 504 ∧ markThr k = ypow k 508 / 32 ∧
    (∀ D b : ℝ, 0 < b → D ≤ C_cal * fineTrig k * b → ¬ lastQ k / 16 * b ≤ D) ∧
    (∀ D b : ℝ, 0 < b → D ≤ C_cal * fineTrig k * b → ¬ markThr k / P * b ≤ D) ∧
    (∀ D b g : ℝ, 0 < b → D ≤ C_cal * fineTrig k * b → markThr k - P * (D / b) ≤ g →
      markThr k / 2 ≤ g) ∧
    (∀ D b s : ℝ, 0 < b → D ≤ C_cal * fineTrig k * b → s ≤ P * (D / b) →
      s ≤ P * C_cal * fineTrig k) ∧
    P * C_cal * fineTrig k ≤ markThr k / (16 * (k : ℝ) ^ 3) ∧
    (k : ℝ) * P * fineTrig k ≤ markThr k := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨xBase_eq_ypow k, lastQ_eq_ypow k, fineTrig_eq_ypow k, calGain_eq_ypow k,
    markThr_eq_ypow hk1, fun D b hb hcal hfail =>
      not_lowWindow_fail_of_calibrated hk1 hC hb hcal hfail,
    fun D b hb hcal hfail => not_highWindow_fail_of_calibrated hk1 hC hP0 hP hb hcal hfail,
    fun D b g hb hcal hgap => (markGap_of_calibrated hk1 hC hP0.le hP hb hcal hgap).2,
    fun D b s hb hcal hs => (rowShort_of_calibrated hk1 hC hP0.le hP hb hcal hs).1,
    (listCoef_le_listErr hk1 hC hP0.le hP).trans (listErr_le_mark_div hk1),
    k_listCoef_le_markThr hk1 hP⟩


/-! ## Part B: Open-edge layouts and open-edge payments with read lengths -/

/-- A holding layout covering `outside` whose table is exact on the open incidences of `G`. Off
`G` the table is never read, so the caller needs no readings there. -/
def LayoutOpenValid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (outside : Set ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (L : HoldLayout k) : Prop :=
  (∀ t, SlotsDisjoint (L.hold t)) ∧
  (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (L.hold t₁)) (slotListSet (L.hold t₂))) ∧
  (⋃ t : Fin k, slotListSet (L.hold t)) = outside ∧
  (∀ a t, (a, t) ∈ G.edges → L.tbl a t = (V (rd a)).val (slotListSet (L.hold t)))

lemma LayoutOpenValid.hold_subset {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {outside : Set ℝ} {G : BipOpenGraph (Fin k) (Fin k)} {L : HoldLayout k}
    (hL : LayoutOpenValid V rd outside G L) (t : Fin k) :
    slotListSet (L.hold t) ⊆ outside := by
  rw [← hL.2.2.1]; exact Set.subset_iUnion (fun t' => slotListSet (L.hold t')) t

/-- A fully valid layout is valid on the open incidences. -/
lemma HoldLayout.Valid.openValid {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {outside : Set ℝ} {L : HoldLayout k} (hL : L.Valid V rd outside)
    (G : BipOpenGraph (Fin k) (Fin k)) : LayoutOpenValid V rd outside G L :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun a t _ => hL.2.2.2 a t⟩

/-- **The compact measured exit with an open-edge layout** (`compactExit_valid` reading the saved
table only on `G`): a measured division with `1 + 2 |pool|` unspent slots. -/
theorem compactExitOpen_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (pool : List CakeSlot) (hpool : SlotsDisjoint pool)
    (poolVal : Fin k → ℝ) (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet pool))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (L₀ : HoldLayout k) (G : BipOpenGraph (Fin k) (Fin k)) (hL₀ : LayoutOpenValid V rd outside G L₀)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (piece : List CakeSlot) (hpiece : SlotsDisjoint piece) (hpiece_sub : slotListSet piece ⊆ slotListSet pool)
    (i₁ i₂ : Fin k) {e r_range : ℝ} (he : 0 < e)
    (hgap : e ≤ |(V (rd i₂)).val (slotListSet piece) / poolVal i₂ -
      (V (rd i₁)).val (slotListSet piece) / poolVal i₁|)
    (hr_le : r_range * piece.length ≤ e)
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hlen : 1 + 2 * pool.length ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ IsUnitDivision out ∧
        readLen out = 1 + 2 * pool.length)
      (2 * piece.length + (1 + 2 * pool.length) * k)
      (compactExit rd pool poolVal L₀ scores G M₀ piece i₁ i₂ r_range) := by
  have hnar := singleSlotOfDiscrepantPiece_spec V (rd i₁) (rd i₂) (poolVal i₁) (poolVal i₂) piece
    hpiece he hgap
  unfold compactExit
  refine hnar.bind fun best hb => ?_
  obtain ⟨hmem, hsub, -, -, hbgap⟩ := hb
  set S := best.1
  set rest := poolMinus pool S
  have hSpool : S.toSet ⊆ slotListSet pool := hsub.trans hpiece_sub
  have hrem_set : slotListSet (S :: rest) = slotListSet pool := by
    rw [slotListSet_cons, slotListSet_poolMinus, Set.union_sdiff_cancel hSpool]
  have hrem_disj : SlotsDisjoint (S :: rest) := by
    refine List.pairwise_cons.mpr ⟨fun U hU => ?_, slotsDisjoint_poolMinus hpool S⟩
    have hUsub : U.toSet ⊆ slotListSet pool \ S.toSet := by
      rw [← slotListSet_poolMinus]
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨U, hU, hx⟩
    exact Set.disjoint_left.mpr fun x hxS hxU => (hUsub hxU).2 hxS
  have hrem_len : (S :: rest).length = 1 + 2 * pool.length := by
    simp only [List.length_cons, rest, poolMinus_length]; ring
  have hread := evalValuedSlotList_spec V ((Finset.univ : Finset (Fin k)).image rd) (S :: rest)
  have hbud : (S :: rest).length * ((Finset.univ : Finset (Fin k)).image rd).card ≤
      (1 + 2 * pool.length) * k := by
    rw [hrem_len]; exact Nat.mul_le_mul_left _ (card_image_rd_le rd)
  refine (hread.mono_budget hbud).map fun vs ⟨hmap, hvs⟩ => ?_
  have hrv : ∀ a, (V (rd a)).val (slotListSet (S :: rest)) = poolVal a := by
    intro a; rw [hrem_set, hpoolVal]
  have hS_sum : ∀ a, ∑ r ∈ (Finset.univ.filter fun r : Fin (S :: rest).length => r.val < 1),
      (V (rd a)).val ((S :: rest).get r).toSet = (V (rd a)).val S.toSet := by
    intro a
    rw [Finset.sum_filter]
    have h := sum_ite_lt_get_append (fun s => (V (rd a)).val s.toSet) [S] rest
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton] at h
    exact h
  refine ⟨?_, trivial, by simp only [OracleLastStep2.measuredExit, readLen]; exact hrem_len⟩
  refine measuredExit_valid V rd hk bankSet G scores L₀.hold (S :: rest) _ _ M₀ _ r_range i₂ i₁
    hL₀.1 hrem_disj hL₀.2.1 ?_ ?_ ?_ ?_ hM₀ ?_ ?_ hr_lo ?_ (hrem_len ▸ hlen)
  · intro b
    rw [hrem_set]
    exact hout_disj.mono_left (hL₀.hold_subset b)
  · rw [hrem_set, hL₀.2.2.1]; exact hout_cover
  · intro a
    rw [← hmap, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    exact hvs x hx (rd a) (Finset.mem_image_of_mem rd (Finset.mem_univ a))
  · intro a b hab
    rw [hL₀.2.2.2 a b hab]
  · intro a; rw [hrv]; exact hshort a
  · intro a; rw [hrv]; exact hpool_pos a
  · rw [hS_sum, hS_sum, hrv, hrv]
    have hpos_len : (0 : ℝ) < piece.length := by
      have : piece ≠ [] := List.ne_nil_of_mem hmem
      exact_mod_cast List.length_pos_iff.mpr this
    calc r_range ≤ e / piece.length := by rw [le_div_iff₀ hpos_len]; exact hr_le
      _ ≤ _ := hbgap

section JoinRawOpen

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {bankSet outside : Set ℝ}
  {pool : List CakeSlot} {L : HoldLayout k} {grants : Fin k → List CakeSlot} {tail : CakeSlot}
  {G : BipOpenGraph (Fin k) (Fin k)}

/-- Holdings plus paid grants, with the layout table read only on `G`. -/
lemma joinRawOpen_facts
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (hL : LayoutOpenValid V rd outside G L)
    (hgd : ∀ l, SlotsDisjoint (grants l)) (htsub : tail.toSet ⊆ slotListSet pool)
    (hgc : Pairwise fun l₁ l₂ : Fin k =>
      Disjoint (slotListSet (grants l₁)) (slotListSet (grants l₂)))
    (hgt : ∀ l, Disjoint (slotListSet (grants l)) tail.toSet)
    (hunion : (⋃ l : Fin k, slotListSet (grants l)) ∪ tail.toSet = slotListSet pool) :
    (∀ t, SlotsDisjoint (L.hold t ++ grants t)) ∧
    (Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (L.hold t₁ ++ grants t₁)) (slotListSet (L.hold t₂ ++ grants t₂))) ∧
    (∀ t, Disjoint (slotListSet (L.hold t ++ grants t)) tail.toSet) ∧
    (⋃ t : Fin k, slotListSet (L.hold t ++ grants t)) ∪ tail.toSet = bankSet ∧
    (∀ a t, (a, t) ∈ G.edges → (V (rd a)).val (slotListSet (L.hold t ++ grants t)) =
      L.tbl a t + (V (rd a)).val (slotListSet (grants t))) := by
  have hpool_sub : ∀ t, slotListSet (grants t) ⊆ slotListSet pool := by
    intro t; rw [← hunion]
    exact Set.subset_union_of_subset_left
      (Set.subset_iUnion (fun t' => slotListSet (grants t')) t) _
  have hhp : ∀ t t', Disjoint (slotListSet (L.hold t)) (slotListSet (grants t')) :=
    fun t t' => (hout_disj.mono_left (hL.hold_subset t)).mono_right (hpool_sub t')
  refine ⟨fun t => slotsDisjoint_append (hL.1 t) (hgd t) (hhp t t), ?_, fun t => ?_, ?_,
    fun a t hat => ?_⟩
  · intro t₁ t₂ hne
    rw [slotListSet_append, slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (hL.2.1 hne) (hhp t₁ t₂))
      (Disjoint.union_right (hhp t₂ t₁).symm (hgc hne))
  · rw [slotListSet_append]
    exact Disjoint.union_left ((hout_disj.mono_left (hL.hold_subset t)).mono_right htsub)
      (hgt t)
  · simp only [slotListSet_append, Set.iUnion_union_distrib]
    rw [hL.2.2.1, Set.union_assoc, hunion]; exact hout_cover
  · rw [slotListSet_append, (V (rd a)).val_union_disjoint (hhp t t) (measurableSet_slotListSet _),
      hL.2.2.2 a t hat]

end JoinRawOpen

/-- **An open-edge payment with an open-edge layout** (`payOpen_spec` reading the layout tables only
on `G`). The outcome also records at most `1 + 2 |pool|` slots. -/
theorem payOpenOn_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : LayoutOpenValid V rd outside G L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (L : HoldLayout k) (hL : LayoutOpenValid V rd outside G L) (M : Fin k ≃ Fin k) (hM : G.IsPerfectMatching M)
    (p : Fin k → ℝ)
    (hp_supp : G.IsSupportingSubsidy (fun i l => (scores i l + L.tbl i l) / poolVal i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4) (h : ℝ) (hh : 0 < h) (goal : PayGoal k) (hgoal : goal.Ok G M)
    (hslack : ∀ i l, (i, l) ∈ goal.desig G →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => (scores i' l' + L.tbl i' l') / poolVal i') M p i l)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ goal.Extra G out ∧
        readLen out ≤ 1 + 2 * (otherSlots.length + 1))
      (payOpenBound k G.numEdges (otherSlots.length + 1))
      (payOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ L M p h goal) := by
  classical
  have hk1 : 1 ≤ k := hk
  have hτpos : 0 < tauParam k := tauParam_pos hk
  have hdesig_sub : goal.desig G ⊆ G.edges := by
    cases goal with
    | delete D => exact hgoal.1
    | split Gs => exact Finset.sdiff_subset
  obtain ⟨-, he_pos, hpay⟩ := payClosedComparisonsSlot_spec_len V hk (Fintype.card_fin k) rd r₀
    runSlot otherSlots hpool poolVal runRefVal hpoolVal hpool_pos hrunRef hrun_pos G
    (fun i l => scores i l + L.tbl i l) M p (goal.desig G) (Equiv.refl _) hM hp_supp hp_sum
    hdesig_sub hslack hh hτpos
  have hsum_le : (∑ l : Fin k, ((G.readers l).image rd).card) ≤ G.numEdges := by
    rw [← G.sum_titleDeg]
    exact Finset.sum_le_sum fun j _ => Finset.card_image_le
  unfold payOpen payOpenBound
  refine (hpay.bind (q₂ := 2 * (otherSlots.length + 1 + 1) + (1 + 2 * (otherSlots.length + 1)) * k)
    fun out hout => ?_).mono_budget (by
      have := hsum_le
      simp only [Nat.add_le_add_iff_right] at this ⊢
      omega)
  rcases out with ⟨grants, tail, ogv, tv⟩ | ⟨piece, pv, i₁, i₂⟩
  · obtain ⟨hgd, htsub, hgp, hgt, hcov, htv, hogv, htpos, hsh, hld⟩ := hout
    have htsub' : tail.toSet ⊆ slotListSet (runSlot :: otherSlots) := by
      rw [slotListSet_cons]; exact htsub.trans Set.subset_union_left
    obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinRawOpen_facts hout_disj hout_cover hL hgd htsub' hgp
      hgt hcov
    refine .pure ?_
    cases goal with
    | delete D =>
        obtain ⟨hD, hDne, hMD⟩ := hgoal
        refine ⟨⟨hjd, hjc, hjt, hjcov, htpos, htv, ?_, Finset.sdiff_subset,
          Finset.card_lt_card (Finset.sdiff_ssubset hD hDne), fun i => Finset.mem_sdiff.mpr ⟨hM i, hMD i⟩,
          fun a => ?_, fun a b hab hnot => ?_⟩, rfl,
          by simp only [payVerified, readLen]; omega⟩
        · intro a t hat
          rw [hjval a t (Finset.mem_sdiff.mp hat).1]; dsimp only; rw [hogv a t (Finset.mem_sdiff.mp hat).1]; ring
        · refine OracleLastStep2.rowShortfall_le_of_forall _ M a
            (mul_nonneg hτpos.le ((V (rd a)).val_nonneg _)) fun l hl => ?_
          have hl' := (Finset.mem_sdiff.mp hl).1
          have h1 := hsh a l hl'
          rw [hogv a l hl', hogv a (M a) (hM a)]
          linarith
        · have hbD : (a, b) ∈ D := by
            by_contra hnD
            exact hnot (Finset.mem_sdiff.mpr ⟨hab, hnD⟩)
          have h30 := hld a b hbD
          have hpos := htpos a
          rw [hjval a (M a) (hM a), hjval a b hab]
          linarith
    | split Gs =>
        obtain ⟨hGs, hnelem, hMs⟩ := hgoal
        have hrem1 : SlotsDisjoint [tail] := List.pairwise_singleton _ _
        have hres : ∀ a, slotStepIntegral [tail]
            (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin [tail].length) => (0 : ℝ)) b r)
            (V (rd a)) = (V (rd a)).val tail.toSet := by
          intro a
          rw [slotStepIntegral_zero_refund_residual (V (rd a)) hrem1, slotListSet_singleton]
        refine ⟨⟨hjd, hrem1, hjc, fun t => ?_, ?_, fun a => ?_, ?_, hGs, ?_, fun _ _ => le_rfl,
          inv_pow_84_le_one hk1, fun _ => by simp, by simp, hMs, fun a => ?_, ?_, ?_⟩, trivial,
          by simp only [payVerified, readLen, List.length_singleton]; omega⟩
        · rw [slotListSet_singleton]; exact hjt t
        · rw [slotListSet_singleton]; exact hjcov
        · simp [htv a]
        · intro a t hat
          rw [hjval a t (hGs hat)]; dsimp only; rw [hogv a t (hGs hat)]; ring
        · intro a b hab hnot
          refine ⟨M a, hMs a, ?_⟩
          have h30 := hld a b (Finset.mem_sdiff.mpr ⟨hab, hnot⟩)
          have hpos := htpos a
          rw [slotListSet_singleton, hjval a (M a) (hM a), hjval a b hab]
          linarith
        · have hfun : (fun a' b' => (fun a t => scores a t + L.tbl a t + ogv a t) a' b' +
              slotStepIntegral [tail] ((fun (_ : Fin k) (_ : Fin [tail].length) => (0 : ℝ)) b')
                (V (rd a'))) = (fun a t => scores a t + L.tbl a t + ogv a t) := by
            funext a' b'
            rw [slotStepIntegral_zero, add_zero]
          rw [hfun, hres a]
          refine OracleLastStep2.rowShortfall_le_of_forall _ M a
            (mul_nonneg hτpos.le ((V (rd a)).val_nonneg _)) fun l hl => ?_
          have hl' := hGs hl
          have h1 := hsh a l hl'
          rw [hogv a l hl', hogv a (M a) (hM a)]
          linarith
        · exact ⟨fun a => (hres a).symm ▸ htpos a, hnelem⟩
        · simp only [List.length_singleton]
          exact Nat.one_le_pow _ _ (by omega)
  · obtain ⟨hpd, hpsub, hpv, hgap, hplen⟩ := hout
    set e := paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀))
    have hr_nn : 0 ≤ e / (otherSlots.length + 2 : ℝ) := by positivity
    have hr_le : e / (otherSlots.length + 2 : ℝ) * piece.length ≤ e := by
      have h1 : (piece.length : ℝ) ≤ otherSlots.length + 2 := by exact_mod_cast hplen
      have h2 : (0 : ℝ) < otherSlots.length + 2 := by positivity
      calc e / (otherSlots.length + 2 : ℝ) * piece.length
          ≤ e / (otherSlots.length + 2 : ℝ) * (otherSlots.length + 2) :=
            mul_le_mul_of_nonneg_left h1 hr_nn
        _ = e := div_mul_cancel₀ e h2.ne'
    have hgap' : e ≤ |(V (rd i₂)).val (slotListSet piece) / poolVal i₂ -
        (V (rd i₁)).val (slotListSet piece) / poolVal i₁| := by
      rw [← hpv i₁, ← hpv i₂]; exact hgap
    have hc := compactExitOpen_valid V rd hk1 bankSet outside (runSlot :: otherSlots) hpool poolVal
      hpoolVal hpool_pos hout_disj hout_cover L₀ G hL₀ scores M₀ hM₀ hshort₀ piece hpd hpsub i₁ i₂
      he_pos hgap' hr_le hfloor (by simpa using hlen)
    refine (hc.mono_budget ?_).mono_post fun out ⟨hv, hdiv, hlo⟩ =>
      ⟨hv, ?_, by rw [hlo, List.length_cons]⟩
    · simp only [List.length_cons]
      have := Nat.mul_le_mul_left 2 hplen
      omega
    · cases goal <;> cases out <;> simp_all [PayGoal.Extra, IsUnitDivision]



/-! ## Part C: Paying all nominated marks on the intact reserve -/

/-! ### The mark payment with a goal -/

open Classical in
/-- **Paying for the marks on the reserve, for a payment goal.** As `payMarksOpen`: an optimal
matching of the layout table in pool units is supported with the marks `D` raised by `h / (2k)`,
and `payOpen` pays at slack `h / (2k)`. A verified payment serves `goal`, i.e. deletes the marks or
splits along the graph without them. -/
noncomputable def payMarksGoal {n k : ℕ} (hk : 0 < k) (rd : Fin k → Fin n) (r₀ : Fin k)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot) (poolVal : Fin k → ℝ) (runRefVal : ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ) (L₀ : HoldLayout k)
    (M₀ : Fin k ≃ Fin k) (D : Finset (Fin k × Fin k)) (h : ℝ) (goal : PayGoal k) :
    RWTree n (UnitLastOutcome k) :=
  if hMne : G.perfectMatchings.Nonempty then
    let A : Fin k → Fin k → ℝ := fun i l => (scores i l + L₀.tbl i l) / poolVal i
    let M := Classical.choose (G.exists_max_matching hMne A)
    payOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ L₀ M
      (G.minSubsidy (raisedTable A D (h / 2)) M) (h / (2 * k)) goal
  else .pure (.completion (fun _ => []) (Equiv.refl _))

/-- The payment goals of the calibrated exit for the marks `D`: deleting them, or splitting along
the graph `G.filterEdges (· ∉ D)` when it is not elementary. -/
def MarkGoal {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (D : Finset (Fin k × Fin k))
    (goal : PayGoal k) : Prop :=
  (goal = .delete D ∧ D.Nonempty) ∨
    (goal = .split (G.filterEdges (· ∉ D)) ∧ ¬ (G.filterEdges (· ∉ D)).IsElementary)

theorem payMarksGoal_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : LayoutOpenValid V rd outside G L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (Amodel : Fin k → Fin k → ℝ)
    (hfav : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M₀ i))
    (D : Finset (Fin k × Fin k)) (hD : D ⊆ G.edges) {h ε : ℝ} (hh : 0 < h)
    (hgap : ∀ i l, (i, l) ∈ D → h ≤ Amodel i (M₀ i) - Amodel i l)
    (herr : ∀ i l, |(scores i l + L₀.tbl i l) / poolVal i - Amodel i l| ≤ ε)
    (hεh : ε ≤ h / (8 * (k : ℝ))) (hετ : 2 * ε ≤ tauParam k) (hh4 : 3 * (k : ℝ) * h ≤ 1)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac (h / (2 * k)) runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10)
    (goal : PayGoal k) (hgoal : MarkGoal G D goal) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ goal.Extra G out ∧
        readLen out ≤ 1 + 2 * (otherSlots.length + 1))
      (payOpenBound k G.numEdges (otherSlots.length + 1))
      (payMarksGoal hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ D h goal) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hM₀mem : M₀ ∈ G.perfectMatchings := G.mem_perfectMatchings.mpr hM₀
  have hMne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀mem⟩
  set A : Fin k → Fin k → ℝ := fun i l => (scores i l + L₀.tbl i l) / poolVal i with hA
  obtain ⟨-, -, hrow, -, hloss, -⟩ := LastScale.fine_stock_marks_payable G hMne hcard Amodel A
    hM₀mem hfav hD hh hgap herr hεh
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr ⟨0, hk⟩ ⟨0, hk⟩)
  set M := Classical.choose (G.exists_max_matching hMne A)
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (G.exists_max_matching hMne A)
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := G.raisedTable_minSubsidy_properties hMne A hM₀mem
    hMmem hMopt (by linarith) hrow (by positivity : 0 < h / 2) hD hloss
  rw [hcard] at hslack hsum
  have hp_sum : ∑ l : Fin k, G.minSubsidy (raisedTable A D (h / 2)) M l ≤ 1 / 4 := by
    refine hsum.trans ?_
    have h1 : (k : ℝ) ^ 2 * (2 * ε + h / 2 / k) ≤ (k : ℝ) ^ 2 * (h / (4 * k) + h / (2 * k)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 2 * ε ≤ h / (4 * k) := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hεh
        linarith
      rw [div_div]
      linarith
    have h2 : (k : ℝ) ^ 2 * (h / (4 * k) + h / (2 * k)) = 3 * k * h / 4 := by
      field_simp; ring
    linarith
  have hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a := by
    intro a
    have h1 := rowShortfall_le_mul_of_div (fun a' t => scores a' t + L₀.tbl a' t) poolVal M₀ hM₀
      a (hpool_pos a) ((hrow a).trans hετ)
    linarith [mul_comm (tauParam k) (poolVal a)]
  have hMG : G.IsPerfectMatching M := G.mem_perfectMatchings.mp hMmem
  have hok : goal.Ok G M ∧ ∀ i l, (i, l) ∈ goal.desig G → (i, l) ∈ D := by
    rcases hgoal with ⟨rfl, hDne⟩ | ⟨rfl, hnelem⟩
    · exact ⟨⟨hD, hDne, hMD⟩, fun i l hil => hil⟩
    · refine ⟨⟨Finset.filter_subset _ _, hnelem, fun i => ?_⟩, fun i l hil => ?_⟩
      · exact Finset.mem_filter.mpr ⟨hMG i, hMD i⟩
      · obtain ⟨hG, hnot⟩ := Finset.mem_sdiff.mp hil
        by_contra hnD
        exact hnot (Finset.mem_filter.mpr ⟨hG, hnD⟩)
  unfold payMarksGoal
  rw [dite_eq_left hMne]
  exact payOpenOn_spec V hk rd r₀ bankSet outside runSlot otherSlots hpool poolVal hpoolVal
    hpool_pos runRefVal hrunRef hrun_pos hout_disj hout_cover G scores L₀ hL₀ M₀ hM₀ hshort₀ L₀ hL₀
    M hMG _ hsupp hp_sum (h / (2 * k)) (by positivity) goal hok.1
    (fun i l hil => by rw [← div_div]; exact hslack i l (hok.2 i l hil)) hfloor hlen


/-! ### The goal of the calibrated exit and its charge -/

open Classical in
/-- The payment goal of the calibrated exit: delete the nominated marks `D` when the graph without
them is elementary, and otherwise split along that graph. -/
noncomputable def calGoal {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (D : Finset (Fin k × Fin k)) : PayGoal k :=
  if (G.filterEdges (· ∉ D)).IsElementary then .delete D else .split (G.filterEdges (· ∉ D))

lemma calGoal_of_elementary {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {D : Finset (Fin k × Fin k)} (hel : (G.filterEdges (· ∉ D)).IsElementary) :
    calGoal G D = .delete D := by
  simp [calGoal, hel]

lemma calGoal_of_not_elementary {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {D : Finset (Fin k × Fin k)} (hel : ¬ (G.filterEdges (· ∉ D)).IsElementary) :
    calGoal G D = .split (G.filterEdges (· ∉ D)) := by
  simp [calGoal, hel]

/-- Every buyer has positive degree in a graph with a perfect matching, so the maximum buyer degree
is at least one. -/
lemma one_le_sup_buyerDeg {k : ℕ} (hk : 0 < k) {G : BipOpenGraph (Fin k) (Fin k)}
    {M₀ : Fin k ≃ Fin k} (hM₀ : G.IsPerfectMatching M₀) :
    1 ≤ Finset.univ.sup G.buyerDeg := by
  have h1 : 1 ≤ G.buyerDeg ⟨0, hk⟩ :=
    Finset.card_pos.mpr ⟨M₀ ⟨0, hk⟩, G.mem_neighbors.mpr (hM₀ ⟨0, hk⟩)⟩
  exact h1.trans (Finset.le_sup (f := G.buyerDeg) (Finset.mem_univ _))

/-- **The goal of the calibrated exit is admissible.** By the Lemma C.2 outcome, either the
nominated marks are at least `min(m, max deg) / 32 ≥ 1 / 32` in number, hence nonempty, or the graph
without them is not elementary. -/
lemma markGoal_calGoal {k m : ℕ} (hk : 0 < k) (hm : 1 ≤ m) {G : BipOpenGraph (Fin k) (Fin k)}
    {M₀ : Fin k ≃ Fin k} (hM₀ : G.IsPerfectMatching M₀) {D : Finset (Fin k × Fin k)}
    (hC2 : min m (Finset.univ.sup G.buyerDeg) ≤ 32 * D.card ∨
      ¬ (G.filterEdges (· ∉ D)).IsElementary) :
    MarkGoal G D (calGoal G D) := by
  by_cases hel : (G.filterEdges (· ∉ D)).IsElementary
  · refine Or.inl ⟨calGoal_of_elementary hel, ?_⟩
    have hC := hC2.resolve_right (not_not.mpr hel)
    have h1 := one_le_sup_buyerDeg hk hM₀
    have h2 : 1 ≤ min m (Finset.univ.sup G.buyerDeg) := le_min hm h1
    exact Finset.card_pos.mp (by omega)
  · exact Or.inr ⟨calGoal_of_not_elementary hel, hel⟩

/-- **The charge of the calibrated exit.** A continuation deletes exactly the nominated marks, and
only when the graph without them is elementary; then the Lemma C.2 outcome says that they number at
least `min(m, max deg) / 32`. -/
lemma lastCharge_of_calGoal {k m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {D : Finset (Fin k × Fin k)} (hD : D ⊆ G.edges)
    (hC2 : min m (Finset.univ.sup G.buyerDeg) ≤ 32 * D.card ∨
      ¬ (G.filterEdges (· ∉ D)).IsElementary)
    (out : UnitLastOutcome k) (hext : (calGoal G D).Extra G out) : LastCharge m G out := by
  cases out with
  | completion => trivial
  | division => trivial
  | continuation grants tail tv G' ns M' =>
      by_cases hel : (G.filterEdges (· ∉ D)).IsElementary
      · rw [calGoal_of_elementary hel] at hext
        have hG' : G' = ⟨G.edges \ D⟩ := hext
        have hC := hC2.resolve_right (not_not.mpr hel)
        refine Or.inl ?_
        have hcard := Finset.card_sdiff_add_card_eq_card hD
        have hnum : (G.numEdges : ℝ) - (G'.numEdges : ℝ) = D.card := by
          rw [hG']
          unfold BipOpenGraph.numEdges
          rw [← hcard]
          push_cast
          ring
        rw [hnum]
        have hC' : ((min m (Finset.univ.sup G.buyerDeg) : ℕ) : ℝ) ≤ 32 * (D.card : ℝ) := by
          exact_mod_cast hC
        rw [Nat.cast_min] at hC'
        linarith
      · rw [calGoal_of_not_elementary hel] at hext
        exact hext.elim

/-! ### The calibrated fine exit -/

/-- The layout score of an incidence in units of the reserve `C0`: the entrance score plus the
holding of the first layout, divided by the buyer's value of `C0`. -/
noncomputable def calScore {k : ℕ} (W : Fin k → CakeValuation) (C0 : CakeSlot)
    (table tbl0 : Fin k → Fin k → ℝ) (i l : Fin k) : ℝ :=
  (table i l + tbl0 i l) / (W i).val C0.toSet

/-- **The calibrated fine exit** (Lemma C.5, the unfunded outcome of the Section F.5 audit). Undo the
anchor withdrawal and the shell shifts, i.e. keep the first layout `(hold0, tbl0)` on
`(0, 1] \ C0` with the intact reserve `C0`, read `C0` in every buyer, and pay all nominated marks
`desig0` on `C0` at threshold `h / 2` with increment `h / (2k)`. The payment deletes the marks,
or splits along the graph without them when that graph is not elementary. -/
noncomputable def runFineCalibratedPay {k : ℕ} (hk : 0 < k) (G : BipOpenGraph (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (C0 : CakeSlot) (hold0 : Fin k → List CakeSlot)
    (tbl0 : Fin k → Fin k → ℝ) (M0 : Fin k ≃ Fin k) (desig0 : Finset (Fin k × Fin k)) :
    RWTree k (UnitLastOutcome k) :=
  (readSlots [C0]).bind fun vals =>
    payMarksGoal hk id ⟨0, hk⟩ C0 [] (fun a => (vals a).headD 0) ((vals ⟨0, hk⟩).headD 0) G table
      ⟨hold0, tbl0⟩ M0 desig0 (markThr k) (calGoal G desig0)

lemma slot_subset_unit (S : CakeSlot) : S.toSet ⊆ Set.Ioc 0 1 := by
  intro x hx
  simp only [CakeSlot.toSet, Set.mem_Ioc] at hx ⊢
  exact ⟨lt_of_le_of_lt S.hLeft hx.1, hx.2.trans S.hRight⟩

/-- The payment floor of the calibrated exit: `(1000 k)^{-19000}` is below the reading tolerance of
a payment on one slot at slack `h / (2k)`. -/
lemma calFloor {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 < v) :
    (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac (markThr k / (2 * k)) v v) /
        (([] : List CakeSlot).length + 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := markThr_pos hk
  have hmE := markThr_eq_ypow hk
  have hy1 := yB_pos hk
  have hkB := k_mul_yB hk
  have hτ := tauParam_eq_ypow k
  -- the slack `h / (2k)` is at least `h y / 2`, and at most `1`
  have hs_lo : markThr k * ypow k 1 / 2 ≤ markThr k / (2 * k) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : markThr k * ypow k 1 * (2 * k) = markThr k * 2 * (k * ypow k 1) := by ring
    rw [this, hkB]
    nlinarith
  have hm_le : markThr k ≤ 1 / 1000 := by
    rw [hmE]
    have := ypow_anti hk (show 1 ≤ 508 by norm_num)
    have := yB_le hk
    have := ypow_pos hk 508
    linarith
  have hs_hi : markThr k / (2 * k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hb : paymentRefTailFrac (markThr k / (2 * k)) v v = markThr k / (2 * k) / 40 := by
    unfold paymentRefTailFrac
    rw [div_self hv.ne', min_eq_left (show markThr k / (2 * k) / 40 ≤ 1 / 40 by linarith),
      min_eq_left (show markThr k / (2 * k) / 40 ≤ 1 / 2 by linarith)]
  have hτ1 : tauParam k ≤ 1 := by
    rw [hτ]; have := ypow_anti hk (show 1 ≤ 12 by norm_num); have := yB_le hk; linarith
  have he : paymentReadTol (tauParam k) (paymentRefTailFrac (markThr k / (2 * k)) v v) =
      tauParam k * (markThr k / (2 * k) / 40) / 10 := by
    unfold paymentReadTol
    rw [hb, min_eq_left hτ1]
  have hg : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = ypow k 19000 := by
    have h := gapThr_eq k
    unfold gapThr at h
    exact h
  rw [he, hg, hτ, List.length_nil, hmE]
  -- reduce to `ypow 19000 ≤ ypow 521 / 51200`
  have hlow : ypow k 12 * (ypow k 508 / 32 * ypow k 1 / 2 / 40) / 10 / ((0 : ℕ) + 2 : ℝ) ≤
      ypow k 12 * (ypow k 508 / 32 / (2 * k) / 40) / 10 / ((0 : ℕ) + 2 : ℝ) := by
    have h12 := ypow_pos hk 12
    rw [hmE] at hs_lo
    gcongr
  refine le_trans ?_ hlow
  have hprod : ypow k 12 * (ypow k 508 / 32 * ypow k 1 / 2 / 40) / 10 / ((0 : ℕ) + 2 : ℝ) =
      ypow k 521 / 51200 := by
    rw [show (521 : ℕ) = 12 + 508 + 1 by norm_num, ypow_add, ypow_add]
    push_cast
    ring
  rw [hprod]
  have h1 : ypow k 19000 ≤ ypow k 523 := ypow_anti hk (by norm_num)
  have h2 := ypow_add_two_le hk 521
  have h3 := ypow_pos hk 521
  norm_num at h2 ⊢
  linarith


/-- **The calibrated fine exit from gap and shortfall bounds.** Suppose every nominated mark keeps a
layout gap of at least `h - σ` in units of `C0`, every ordinary shortfall of `M0` is at most `σ` in
units of `C0`, and `σ ≤ h / (16 k^3)`. Then the payment on `C0` returns a valid outcome on
`(0, 1]`: a continuation deleting exactly the marks (at least `min(m, max deg) / 32` of them), a
graph division, or a measured division on the saved account. It reads at most three slots, and
uses at most `payOpenBound k |G| 1 + 2k` queries, reading `tbl0` only on `G`. -/
theorem runFineCalibratedPay_spec_of_bounds {k : ℕ} (W : Fin k → CakeValuation) (hk : 0 < k)
    (m : ℕ) (hm : 1 ≤ m) (G : BipOpenGraph (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ)
    (C0 : CakeSlot) (hC0pos : ∀ i, 0 < (W i).val C0.toSet)
    (hold0 : Fin k → List CakeSlot) (tbl0 : Fin k → Fin k → ℝ)
    (hL0 : LayoutOpenValid W id (Set.Ioc 0 1 \ C0.toSet) G ⟨hold0, tbl0⟩)
    (M0 : Fin k ≃ Fin k) (hM0 : G.IsPerfectMatching M0)
    (desig0 : Finset (Fin k × Fin k)) (hD : desig0 ⊆ G.edges)
    (hC2 : min m (Finset.univ.sup G.buyerDeg) ≤ 32 * desig0.card ∨
      ¬ (G.filterEdges (· ∉ desig0)).IsElementary)
    {σ : ℝ} (hσ : σ ≤ markThr k / (16 * (k : ℝ) ^ 3))
    (hmark : ∀ i l, (i, l) ∈ desig0 →
      markThr k - σ ≤ calScore W C0 table tbl0 i (M0 i) - calScore W C0 table tbl0 i l)
    (hshort : ∀ i, G.rowShortfall (calScore W C0 table tbl0) M0 i ≤ σ) :
    RWTree.Spec W
      (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧
        LastCharge m G out ∧ readLen out ≤ 5)
      (payOpenBound k G.numEdges 1 + 2 * k)
      (runFineCalibratedPay hk G table C0 hold0 tbl0 M0 desig0) := by
  have hk1 : 1 ≤ k := hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set A := calScore W C0 table tbl0 with hAdef
  have hσ0 : 0 ≤ σ := (G.rowShortfall_nonneg_of_mem A (hM0 ⟨0, hk⟩)).trans (hshort ⟨0, hk⟩)
  have hm0 := markThr_pos hk1
  have hσh : σ ≤ markThr k / 2 := hσ.trans (mark_div_le_half hk1)
  -- the model: the matched entry raised by `σ`, an exact favorite with gap `h` at every mark
  set Amodel : Fin k → Fin k → ℝ := fun i l => if l = M0 i then A i l + σ else A i l
    with hAmodel
  have hAM : ∀ i, Amodel i (M0 i) = A i (M0 i) + σ := fun i => by simp [hAmodel]
  have hAl : ∀ i l, l ≠ M0 i → Amodel i l = A i l := fun i l hl => by simp [hAmodel, hl]
  have herr : ∀ i l, |A i l - Amodel i l| ≤ σ := by
    intro i l
    by_cases hl : l = M0 i
    · subst hl
      rw [hAM, sub_add_cancel_left, abs_neg, abs_of_nonneg hσ0]
    · rw [hAl i l hl, sub_self, abs_zero]; exact hσ0
  have hfav : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M0 i) := by
    intro i l hil
    by_cases hl : l = M0 i
    · subst hl; exact le_rfl
    · rw [hAl i l hl, hAM]
      have h1 := G.sub_le_rowShortfall A M0 hil
      have h2 := hshort i
      linarith
  have hgap : ∀ i l, (i, l) ∈ desig0 → markThr k ≤ Amodel i (M0 i) - Amodel i l := by
    intro i l hil
    have h1 := hmark i l hil
    by_cases hl : l = M0 i
    · subst hl
      exfalso
      rw [sub_self] at h1
      linarith
    · rw [hAl i l hl, hAM]
      linarith
  have hεh : σ ≤ markThr k / (8 * (k : ℝ)) := by
    refine hσ.trans (div_le_div_of_nonneg_left hm0.le (by positivity) ?_)
    have : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hkR (by norm_num)
    linarith
  have hm_le : markThr k ≤ ypow k 12 / 32 := by
    rw [markThr_eq_ypow hk1]
    have := ypow_anti hk1 (show 12 ≤ 508 by norm_num)
    linarith
  have hετ : 2 * σ ≤ tauParam k := by
    rw [tauParam_eq_ypow]
    have := ypow_pos hk1 12
    linarith
  have hh4 : 3 * (k : ℝ) * markThr k ≤ 1 := by
    have hkB := k_mul_yB hk1
    have h1 : (k : ℝ) * markThr k = ypow k 507 / 32000 := by
      rw [markThr_eq_ypow hk1, show (508 : ℕ) = 1 + 507 by norm_num, ypow_add]
      linear_combination (ypow k 507 / 32) * hkB
    have h2 := ypow_anti hk1 (show 1 ≤ 507 by norm_num)
    have h3 := yB_le hk1
    nlinarith
  unfold runFineCalibratedPay
  refine ((readSlots_spec W [C0]).bind
    (q₂ := payOpenBound k G.numEdges (([] : List CakeSlot).length + 1)) fun vals hvals => ?_).mono_budget ?_
  · have hc : ∀ a, (vals a).headD 0 = (W a).val C0.toSet := by
      intro a; rw [hvals a]; rfl
    have hv0 : 0 < (vals ⟨0, hk⟩).headD 0 := by rw [hc]; exact hC0pos _
    have hpay := payMarksGoal_spec W hk id ⟨0, hk⟩ (Set.Ioc 0 1) (Set.Ioc 0 1 \ C0.toSet) C0 []
      (slotsDisjoint_singleton C0) (fun a => (vals a).headD 0)
      (fun a => by rw [hc a, slotListSet_singleton]; rfl) (fun a => by rw [hc a]; exact hC0pos a)
      ((vals ⟨0, hk⟩).headD 0) (by rw [hc]; rfl) hv0
      (by rw [slotListSet_singleton]; exact Set.disjoint_sdiff_left)
      (by rw [slotListSet_singleton]; exact Set.sdiff_union_of_subset (slot_subset_unit C0))
      G table ⟨hold0, tbl0⟩ hL0 M0 hM0 Amodel hfav desig0 hD hm0 hgap
      (fun i l => by
        show |(table i l + tbl0 i l) / (vals i).headD 0 - Amodel i l| ≤ σ
        rw [hc i]; exact herr i l)
      hεh hετ hh4 (calFloor hk1 hv0)
      (by
        simp only [List.length_nil]
        exact (show 3 ≤ 1000 * (k + 2) by omega).trans (Nat.le_self_pow (by norm_num) _))
      (calGoal G desig0) (markGoal_calGoal hk hm hM0 hC2)
    refine hpay.mono_post fun out ⟨hv, hext, hlo⟩ =>
      ⟨hv, lastCharge_of_calGoal hD hC2 out hext, ?_⟩
    simp only [List.length_nil] at hlo
    omega
  · simp only [List.length_nil, List.length_singleton, Nat.zero_add]
    omega

/-- **The calibrated fine exit** (`runFineCalibratedPay`, Lemma C.5 at the calibrated outcome of the
Section F.5 audit). Let `b_i > 0` be the reserve shares, `D_i ≤ C_cal t_F b_i` the normalized
discrepancies of the calibrated outcome, `C_cal ≤ 1000`, and `0 ≤ P ≤ (1000 k)^4` the signed-list
coefficient. A nominated mark passed the high-window check, so its layout gap in units of `C0` is at
least `h - P D_i / b_i`, and every ordinary shortfall of `M0` in units of `C0` is at most
`P D_i / b_i`. Then the payment on the intact reserve `C0` returns a valid outcome on `(0, 1]`
with the charge `LastCharge`, reading at most five slots, within `payOpenBound k |G| 1 + 2k`
queries. -/
theorem runFineCalibratedPay_spec {k : ℕ} (W : Fin k → CakeValuation) (hk : 0 < k)
    (m : ℕ) (hm : 1 ≤ m) (G : BipOpenGraph (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ)
    (C0 : CakeSlot) (hC0pos : ∀ i, 0 < (W i).val C0.toSet)
    (hold0 : Fin k → List CakeSlot) (tbl0 : Fin k → Fin k → ℝ)
    (hL0 : LayoutOpenValid W id (Set.Ioc 0 1 \ C0.toSet) G ⟨hold0, tbl0⟩)
    (M0 : Fin k ≃ Fin k) (hM0 : G.IsPerfectMatching M0)
    (desig0 : Finset (Fin k × Fin k)) (hD : desig0 ⊆ G.edges)
    (hC2 : min m (Finset.univ.sup G.buyerDeg) ≤ 32 * desig0.card ∨
      ¬ (G.filterEdges (· ∉ desig0)).IsElementary)
    {C_cal P_list : ℝ} (hCcal : C_cal ≤ 1000) (hP0 : 0 ≤ P_list)
    (hP : P_list ≤ (1000 * (k : ℝ)) ^ 4)
    (bVal Dn : Fin k → ℝ) (hb : ∀ i, 0 < bVal i)
    (hcal : ∀ i, Dn i ≤ C_cal * fineTrig k * bVal i)
    (hmark : ∀ i l, (i, l) ∈ desig0 →
      markThr k - P_list * (Dn i / bVal i) ≤
        calScore W C0 table tbl0 i (M0 i) - calScore W C0 table tbl0 i l)
    (hshort : ∀ i, G.rowShortfall (calScore W C0 table tbl0) M0 i ≤ P_list * (Dn i / bVal i)) :
    RWTree.Spec W
      (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧
        LastCharge m G out ∧ readLen out ≤ 5)
      (payOpenBound k G.numEdges 1 + 2 * k)
      (runFineCalibratedPay hk G table C0 hold0 tbl0 M0 desig0) := by
  have hk1 : 1 ≤ k := hk
  have hlist : ∀ i, P_list * (Dn i / bVal i) ≤ markThr k / (16 * (k : ℝ) ^ 3) := by
    intro i
    obtain ⟨h1, h2⟩ := rowShort_of_calibrated hk1 hCcal hP0 hP (hb i) (hcal i) le_rfl
    exact h1.trans h2
  refine runFineCalibratedPay_spec_of_bounds W hk m hm G table C0 hC0pos hold0 tbl0 hL0 M0 hM0
    desig0 hD hC2 le_rfl (fun i l hil => ?_) (fun i => (hshort i).trans (hlist i))
  have h1 := hmark i l hil
  have h2 := hlist i
  linarith

/-- `runFineCalibratedPay_spec` in the inner setting of the last scale, with the reserve shares
`b_i = B.normVal W i C0` of the entrance bank. -/
theorem runFineCalibratedPay_spec_ctx {k : ℕ} {W : Fin k → CakeValuation}
    {B : EntranceBank k (Fin k)} {G : BipOpenGraph (Fin k) (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B G table M)
    (m : ℕ) (hm : 1 ≤ m) (C0 : CakeSlot) (hC0pos : ∀ i, 0 < (W i).val C0.toSet)
    (hold0 : Fin k → List CakeSlot) (tbl0 : Fin k → Fin k → ℝ)
    (hL0 : LayoutOpenValid W id (Set.Ioc 0 1 \ C0.toSet) G ⟨hold0, tbl0⟩)
    (M0 : Fin k ≃ Fin k) (hM0 : G.IsPerfectMatching M0)
    (desig0 : Finset (Fin k × Fin k)) (hD : desig0 ⊆ G.edges)
    (hC2 : min m (Finset.univ.sup G.buyerDeg) ≤ 32 * desig0.card ∨
      ¬ (G.filterEdges (· ∉ desig0)).IsElementary)
    {C_cal P_list : ℝ} (hCcal : C_cal ≤ 1000) (hP0 : 0 ≤ P_list)
    (hP : P_list ≤ (1000 * (k : ℝ)) ^ 4) (Dn : Fin k → ℝ)
    (hcal : ∀ i, Dn i ≤ C_cal * fineTrig k * B.normVal W i C0.toSet)
    (hmark : ∀ i l, (i, l) ∈ desig0 →
      markThr k - P_list * (Dn i / B.normVal W i C0.toSet) ≤
        calScore W C0 table tbl0 i (M0 i) - calScore W C0 table tbl0 i l)
    (hshort : ∀ i, G.rowShortfall (calScore W C0 table tbl0) M0 i ≤
      P_list * (Dn i / B.normVal W i C0.toSet)) :
    RWTree.Spec W
      (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧
        LastCharge m G out ∧ readLen out ≤ 5)
      (payOpenBound k G.numEdges 1 + 2 * k)
      (runFineCalibratedPay C.hk G table C0 hold0 tbl0 M0 desig0) :=
  runFineCalibratedPay_spec W C.hk m hm G table C0 hC0pos hold0 tbl0 hL0 M0 hM0 desig0 hD hC2
    hCcal hP0 hP (fun i => B.normVal W i C0.toSet) Dn
    (fun i => by rw [C.normVal_eq]; exact div_pos (hC0pos i) (C.hpos i)) hcal hmark hshort


end LeanCubic.UpperBound.OracleLastFineCalPay
