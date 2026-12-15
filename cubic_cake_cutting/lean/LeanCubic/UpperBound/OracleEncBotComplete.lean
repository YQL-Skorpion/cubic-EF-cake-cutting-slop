import LeanCubic.UpperBound.OracleEncBotDebitLay
import LeanCubic.UpperBound.OracleEncBotAuditV2

/-!
# The enclosed last scale: the debit layouts feed the decision table

This module joins the two halves of an enclosed call at the last scale (`inp.j = H + 1`,
`j₀ < inp.j`, Lemma C.5 with Appendix D and Section F.5 of `cubic_cake_cutting.tex`). The debit
layout stage of `OracleEncBotDebitLay` builds two layouts, and the decision table of
`OracleEncBotAuditV2` acts on them. We want the table to accept every hand-off of the stage, so
we remove the one precondition of the table that the stage cannot meet, namely `c_ref`, and we
check that every exit holds a short chart.

The fine calibrated exit and the block-run bound of Appendix H.1 are not built here, so the runner
takes the fine calibrated exit as a parameter. The section "What remains open" explains why.

## What the module proves

1. *The table needs only a positive reserve row* (Part 1). `OracleEncBotAuditV2` asks that the
   reference buyer values a held reserve positively (`c_ref`). The table uses this only for the
   null division in the branch where nothing is owed, and any positive row serves there, since a
   null division needs one null row and one positive row. So we restate the precondition as
   `EncTwoLayoutsV2.ValidP`, with `c_pos` in place of `c_ref`, and re-prove the table under it
   (`runEncBotAuditV2_specP'`). The proofs are those of `OracleEncBotAuditV2`, copied with the
   weaker precondition, and only the null division changes.
2. *Every exit holds a short chart* (Part 2). Along every run, whatever the replies, the debit
   stage returns discrepancies, continuations and completions (`runEncDebitLay_leaves`), and the
   calibrated exits of `OracleEncBotLay` hold at most `9` entries in an early division
   (`calibratedOf_leaves`). A failed reading there measures the reserve against a piece of at
   most two slots, and Lemma F.2 multiplies a chart by at most `3` per slot
   (`length_buildIndicatorUnspent_le`).
3. *The composed runner* (Part 3). A valid hand-off, with any calibrated exit that does what the
   table asks (`CalOK`), is a valid input of the table (`readyV2_validP`). The fits of the two
   modules agree at the last scale (`fitL_b_eq`). So `runEncBotGlue fine` returns a verified
   outcome within the level budget, and every early division holds at most
   `10 ≤ divSlotCap K j` entries (`runEncBotGlue_spec`, `runEncBotGlue_spec'`), as soon as the
   fine calibrated exit `fine` does what the table asks and returns short held charts.

## What remains open

* *The fine calibrated exit.* `OracleEncBotDebitLay` parks both arms of every fine pair at the
  depot, so at its calibrated exit no orientation of the pairs changes the table, and there is no
  batch to pay. The paper places the pairs before the base cut (Section F.4, the packets `I_s` of
  `C_0` at fine neutral sites, or the face-debit marks with the low-window and high-window tests and
  the boosted first layout). Either way the layouts of fine stock change, so the fine case needs
  its own layout stage, not only an exit. A failed calibration needs no exit, since the clause
  `calibrated` of the table assumes `calPassed = true`.
* *The block-run bound `DenseOutFrag2`.* The runs of a block stay `O(1)` per family only if every
  family of pieces is cut in one order in which the blocks are intervals. Here the orders differ.
  The stock cuts the home backups in its order `stockPos`, which is an opaque permutation, while
  the debit stage cuts the bases and the working-slot grants with `cutGrantSlots` in the order of
  `Fin k`, and its shells in the order `shOrd`. The table pays its pools in the order of `Fin k`
  (`Equiv.refl`), and the comparable calibrated exit pays `C_0` in the order of its plan
  (`pl.titleEquiv`), which is not chosen by block. Moreover, neither `OracleEncBotAuditV2` nor
  `OracleEncBotLay` describes how the grants of a returned outcome arise from the layouts. So the
  bound needs a debit stage that cuts in the stock order with the leftover `loV2`, a table and a
  comparable exit that pay in that order (or a transport of `EncTwoLayoutsV2.ValidP` under
  `relabelTitlesInp`), and a description of the grants at the leaves of all three.
* *The suggested way around `c_ref` does not apply.* Parking `C_0` at the depot with
  `C_opt = none` forces `cVal = 0` through `c_eq`, and then `anchor_bk`, `T_bk` and `wit_bk` ask
  that whole slots and home backups have exactly equal values, which the stock does not give.
  Part 1 removes the need for `c_ref` instead.
-/
set_option maxRecDepth 4000

/-! ## Part 1: The decision table with a positive reserve row

`OracleEncBotAuditV2.EncTwoLayoutsV2.Valid` asks that the reference buyer values a held reserve
positively (`c_ref`). The table uses this only once, in the null division of the branch where
nothing is owed, and any positive row serves there. We restate the precondition with `c_pos` and
re-prove the table under it. The proofs are those of `OracleEncBotAuditV2`, applied to the weaker
precondition. -/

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

section ValidPDef

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

/-- **The precondition of the decision table, with a positive row on the reserve.** As
`EncTwoLayoutsV2.Valid`, but a held reserve only needs some row that values it positively
(`c_pos`), not the reference buyer (`c_ref`). -/
structure ValidP (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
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
  /-- A held reserve has a positive row. -/
  c_pos : ∀ C, L.C_opt = some C → ∃ i, 0 < L.cVal i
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

end ValidPDef

section PassFactsP

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

lemma b_err_nonnegP {inp : EnclosedLevelInput n K k} {C_w : ℝ} {V : Fin n → CakeValuation}
    (hL : L.ValidP C_w V inp) (i : Fin k) : 0 ≤ L.b_err inp i := by
  unfold b_err
  rw [hL.sv_eq]
  exact mul_nonneg (OptimalPrivateFit.b_nonneg _) ((V _).val_nonneg _)


/-- **The anchor covers the open shortfall of both layouts**: `D_i + b_i ≤ 2 max(D_i, b_i)`. -/
lemma short_leP {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.ValidP C_w V inp) (hk : 1 ≤ k) {R : Fin k → ℝ} (hcov : ∀ i, L.τ1 inp i ≤ R i)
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
theorem passValidP {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.ValidP C_w V inp) (hk : 1 ≤ k) {w : EncWitness k} (hw : L.IsWit w) {xR : ℝ}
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
    exact L.short_leP hL hk hcov w.dst a

open Classical in
/-- **The funded exchange's readings are valid.** -/
theorem armValid5P {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hL : L.ValidP C_w V inp) {a0 : Fin k} {R : CakeSlot} {u : Fin k} {RVal : Fin k → ℝ}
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

lemma p_of_failedV2P {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.ValidP C_w V inp) {Z : CakeSlot} {a : Fin k} (hcal : L.calPassed = false)
    (hZ : L.cal_opt = some (Z, a)) (i : Fin k) :
    L.p i = |inp.mval V i Z.toSet - L.cVal i| := by
  unfold EncTwoLayouts.p; rw [hcal, hZ]; simp only; rw [hL.zVal_eq Z a hZ i]

/-- **The failed-calibration exit returns a measured division.** -/
theorem c3Stage_specV2P {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hL : L.ValidP C_w V inp) (hk : 1 ≤ k) {R : CakeSlot} {u : Fin k} {RVal : Fin k → ℝ}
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
  have hp := L.p_of_failedV2P hL hcal hcalZ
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

end PassFactsP

section PassStageP

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

/-- **The funded signed exchange.** -/
theorem exchRead_specP {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hL : L.ValidP C_w V inp) (hk : 1 ≤ k) {a0 : Fin k} {xR : ℝ}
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
      L.passValidP hL hk (Or.inr ⟨a0, rfl⟩) hR hsh hcov
    have hA : I'.ArmValidAud V inp (L.mode.κ k) (L.mode.e5 k) :=
      L.armValid5P hL (fun s a h => hb1 s a h) (fun s a h => hb2 s a h) hhx hhy hx hy hRz hbk hk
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
theorem passStage_goodP {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.ValidP C_w V inp)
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
  have hP : I.PassValidAud V inp (L.mode.κ k) := L.passValidP hL hk hM.wit hR hsh hcov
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
      have hspec := L.exchRead_specP hinp hj hj₀ hL hk hR hcov hsh hG' hshN hshort hBpos hx hy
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
      have hspec := L.c3Stage_specV2P hinp hj hL hk hP hG' hshN hshort hBpos hshr hcal hcovp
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
      have hp := L.p_of_failedV2P hL hcal hZ w'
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

end PassStageP

section AfterMarkP

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

lemma shG_sub_WP {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.ValidP C_w V inp) {w : EncWitness k} (hw : L.IsWit w) (s : Fin k) :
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

lemma anchor_sub_WP {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.ValidP C_w V inp) : L.anchorHost.toSet ⊆ inp.W_slot.toSet := by
  have hph := hL.src_phys 0
  rw [← hph.cover]
  refine subset_slotListSet_of_mem ?_
  rw [EncTwoLayouts.srcLay_eq, Lay.slots_append, EncTwoLayouts.srcTail_slots]
  exact List.mem_append_right _ (List.mem_append_left _ (by simp))

/-- **Withdrawing the marked anchor is correct.** -/
theorem afterMark_goodP {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.ValidP C_w V inp)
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
    refine disc_of_shares hinp (L.shG_sub_WP hL hM.wit _)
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
          · exact L.short_leP hL hk (fun i => (hM.cov1 i).trans (hrf i).ge) (oth w.dst) a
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
      exact L.passStage_goodP hCw0 hinp hj hj₀ hL hk hM hR hG' hcmp
  · exact absurd (hL.shell_part w.dst hk) hP

lemma arms_sub_WP {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {C_w : ℝ}
    (hL : L.ValidP C_w V inp) {w : EncWitness k} (hw : L.IsWit w) :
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
lemma zDisc_semP {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (hL : L.ValidP C_w V inp) {a0 : Fin k}
    {wf xf yf : Fin n → ℝ} (hwf : ∀ a, wf (inp.reader a) = inp.mval V a inp.W_slot.toSet)
    (hx : ∀ a, xf (inp.reader a) = inp.mval V a (L.wit a0).X.toSet)
    (hy : ∀ a, yf (inp.reader a) = inp.mval V a (L.wit a0).Y.toSet) {i : Fin k}
    (hi : L.Fsh / (200 * k) * wf (inp.reader i) <
      L.mode.Ktax k * |yf (inp.reader i) - xf (inp.reader i)|) :
    (zDisc inp (L.wit a0) wf xf yf i).Sem C_w V inp := by
  obtain ⟨hXW, hYW⟩ := L.arms_sub_WP hL (Or.inr ⟨a0, rfl⟩)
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
theorem markStage_goodP {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hL : L.ValidP C_w V inp)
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
    refine disc_of_shares hinp (L.anchor_sub_WP hL) (α := L.Fsh) (β := L.Fsh / (200 * k))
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
        exact good_pure (L.zDisc_semP hinp hk hL hwf hxf hyf (Classical.choose_spec h2))
          (by positivity)
      · -- the anchor host is too small for the arm demand
        push Not at h2
        have hi := Classical.choose_spec h3
        refine good_pure ?_ (by positivity)
        refine disc_of_shares hinp (L.anchor_sub_WP hL) (α := L.Fsh) (β := L.Fsh / (200 * k))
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
          refine L.afterMark_goodP hCw0 hinp hj hj₀ hL hk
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
          refine L.afterMark_goodP hCw0 hinp hj hj₀ hL hk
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
      refine Good.mono (L.afterMark_goodP (kind := .calib) (xf := wf) (yf := wf) hCw0 hinp hj hj₀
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
      refine Good.mono (L.afterMark_goodP (kind := .price) (xf := wf) (yf := wf) hCw0 hinp hj hj₀
        hL hk ⟨Or.inl rfl, hcov1x, by rw [hRu0]; exact hu0pos, by rw [hRu0]; exact hFk _,
          fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => ⟨rfl, ?_⟩⟩) ?_
      · rw [hRu0]
        unfold τ1
        rw [hdemb]
      · push_cast; linarith


end EncTwoLayoutsV2

end AfterMarkP

section MainP

variable {n K k : ℕ}

namespace EncTwoLayoutsV2

variable (L : EncTwoLayoutsV2 n K k)

/-- **Nothing is owed.** -/
theorem zeroBranch_goodP {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (hL : L.ValidP C_w V inp)
    (hk : 1 ≤ k) (hzero : ∀ i, L.dem inp i ≤ 0) :
    Good C_w V inp ((1 / 4 : ℝ) * levelWorkBudget C_w K inp.j) (L.zeroBranch inp) := by
  classical
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  have hph := hL.src_phys 0
  have hD0 : ∀ i, L.D_err i ≤ 0 := fun i => (L.D_le_dem inp i).trans (hzero i)
  have hb0 : ∀ i, L.b_err inp i = 0 := fun i =>
    le_antisymm ((L.b_le_dem inp i).trans (hzero i)) (L.b_err_nonnegP hL i)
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
      obtain ⟨r, hr⟩ := hL.c_pos C hC
      refine good_pure ⟨hv, ?_, ⟨r, ?_⟩⟩ hQ4
      · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff]; exact ha⟩
      · rw [heff]; exact hr
    · -- the calibrated exit
      push Not at hnull
      have hcpos : ∀ i, 0 < L.cVal i := fun i =>
        lt_of_le_of_ne (L.cVal_nonneg hL.c_eq i) (Ne.symm (hnull i))
      have hpass : L.calPassed = true := by
        by_contra hc'
        have hcal : L.calPassed = false := by simpa using hc'
        obtain ⟨Z, a, C', hZ, -, -, -, -, w', hw'⟩ := hL.cal_fail hcal
        have hp := L.p_of_failedV2P hL hcal hZ w'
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

/-- **The decision table, with its explicit count.** -/
theorem runEncBotAuditV2_goodP {C_w : ℝ} (hCw0 : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    {L : EncTwoLayoutsV2 n K k} (hL : L.ValidP C_w V inp) :
    Good C_w V inp ((auditQueriesV2 inp : ℝ) + (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j)
      (runEncBotAuditV2 inp L) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hQ4 : 0 ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
    have := levelWorkBudget_nonneg hCw0 K inp.j; positivity
  unfold runEncBotAuditV2
  split_ifs with hzero
  · refine Good.mono (L.zeroBranch_goodP hCw0 hL hk hzero) ?_
    have : (0 : ℝ) ≤ (auditQueriesV2 inp : ℝ) := by positivity
    linarith
  · refine Good.mono (good_bind (readAll_spec V inp inp.W_slot) fun wf hwf =>
      good_bind (readAll_spec V inp L.anchorHost) fun af haf =>
        L.markStage_goodP hCw0 hinp hj hj₀ hL hk (fun a => hwf a) (fun a => haf a) hzero) ?_
    unfold auditQueriesV2
    push_cast
    linarith

/-- **The `E = ∅` decision table of an enclosed last-scale call on two layouts (Lemma C.5 with
Section F.5 and Appendix D).** On a valid input, every run returns an outcome satisfying
`EnclosedLevelOutcome.Sem` within half of the level-`(H + 1)` budget, including the calibrated
exit's quarter. -/
theorem runEncBotAuditV2_specP' {n K k : ℕ} {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.ValidP C_w V inp) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runEncBotAuditV2 inp L) := by
  have hCw0 : 0 ≤ C_w := C_w_enc_aud_v2_pos.le.trans hCw
  have h := runEncBotAuditV2_goodP hCw0 hinp hj hj₀ hL
  have hb := auditQueriesV2_le_budget hinp hj hCw
  refine SpecDep.mono h fun out q ⟨hq, hsem⟩ => ⟨?_, hsem⟩
  linarith


end MainP

end LeanCubic.UpperBound.OracleEncBotAuditV2

/-! ## Part 2: The shape of the exits of the debit layout stage -/

namespace LeanCubic.UpperBound.OracleEncBotComplete

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open LeanCubic.UpperBound.OracleEncBotAuditV2 (EncTwoLayoutsV2 AllLeaves ExitShape
  runEncBotAuditV2 specDep_and_leaves exitShape_div exitShape_completed exitShape_continued
  exitShape_disc)
open LeanCubic.UpperBound.OracleEncBotDebitLay (EncDebitReady runEncDebitLay ExD bindD okD PostD)
open Set MeasureTheory
open scoped BigOperators

section LeafTools

variable {n : ℕ}

/-- Leaves of a bind, when the first tree's leaves satisfy `Q`. -/
lemma allLeaves_bind_of {α β : Type} {P : β → Prop} {Q : α → Prop} {t : RWTree n α}
    {f : α → RWTree n β} (ht : AllLeaves Q t) (hf : ∀ x, Q x → AllLeaves P (f x)) :
    AllLeaves P (t.bind f) := by
  induction ht with
  | pure hx => exact hf _ hx
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

/-- The leaves predicate of `OracleDenseNarrowPay` is the same notion. -/
lemma allLeaves_of_leaves {α : Type} {P : α → Prop} {t : RWTree n α}
    (h : OracleDenseNarrowPay.Leaves P t) : AllLeaves P t := by
  induction h with
  | pure hx => exact .pure hx
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

variable {k : ℕ}

/-- A stage with early outcomes of shape `Q` and continuation values satisfying `PA`, followed by
stages of the same kind. -/
lemma allLeaves_bindD {α β : Type} {Q : EnclosedLevelOutcome k → Prop} {PA : α → Prop}
    {PB : β → Prop} {t : ExD n k α} {f : α → ExD n k β} (ht : AllLeaves (PostD Q PA) t)
    (hf : ∀ a, PA a → AllLeaves (PostD Q PB) (f a)) : AllLeaves (PostD Q PB) (bindD t f) := by
  unfold bindD
  refine allLeaves_bind_of ht fun r hr => ?_
  rcases r with o | a
  · exact .pure hr
  · exact hf a hr

lemma allLeaves_okD {α : Type} {Q : EnclosedLevelOutcome k → Prop} (t : RWTree n α) :
    AllLeaves (PostD Q fun _ => True) (okD (k := k) t) :=
  AllLeaves.map' _ fun _ => trivial

end LeafTools

section Lengths

variable {Title : Type}

lemma length_splitFlaggedBy_le (e : CakeSlot × (Title → ℝ) × Bool) (X : CakeSlot) :
    (TK.splitFlaggedBy e X).length ≤ 3 := by
  unfold TK.splitFlaggedBy
  split_ifs <;> simp

lemma length_flatMap_split_le (acc : List (CakeSlot × (Title → ℝ) × Bool)) (X : CakeSlot) :
    (acc.flatMap fun e => TK.splitFlaggedBy e X).length ≤ 3 * acc.length := by
  induction acc with
  | nil => simp
  | cons e acc ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_splitFlaggedBy_le e X
    omega

lemma length_splitFlaggedByList_le (Xs : List CakeSlot) :
    ∀ acc : List (CakeSlot × (Title → ℝ) × Bool),
      (TK.splitFlaggedByList acc Xs).length ≤ 3 ^ Xs.length * acc.length := by
  induction Xs with
  | nil => intro acc; simp [TK.splitFlaggedByList]
  | cons X Xs ih =>
    intro acc
    simp only [TK.splitFlaggedByList, List.length_cons]
    refine (ih _).trans ?_
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (length_flatMap_split_le acc X)

/-- Lemma F.2 on a piece of `p` slots multiplies the chart by at most `3^p`. -/
lemma length_buildIndicatorUnspent_le [Fintype Title] (E : List (TK.WeightedSlot Title))
    (Xs : List CakeSlot) (w m : ℝ) :
    (TK.buildIndicatorUnspent E Xs w m).length ≤ 3 ^ Xs.length * E.length := by
  unfold TK.buildIndicatorUnspent
  simp only [List.length_map]
  have := length_splitFlaggedByList_le (Title := Title) Xs
    (E.map fun e => (e.slot, e.refund, false))
  simpa using this

end Lengths

section CalLeaves

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (st : OracleEncBotLay.EncLayReady n K k)

lemma savedAcct_E_length : (OracleEncBotLay.savedAcct inp st).E.length = 1 := rfl

/-- **The comparable calibrated exit returns short held charts**: a failed reading measures the
reserve against a piece of at most two slots. -/
lemma compCallback_leaves : AllLeaves ExitShape (OracleEncBotLay.compCallback inp st) := by
  classical
  unfold OracleEncBotLay.compCallback
  split_ifs with h
  · unfold OracleDenseProp334.payLayout
    refine AllLeaves.map (allLeaves_of_leaves
      (OracleDenseNarrowPay.leaves_payClosedComparisonsSlot _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    intro out hout
    cases out with
    | verified grants tail ogv tv =>
      simp only
      split_ifs
      · exact exitShape_continued _ _ _ _ _
      · exact exitShape_div (by simp)
    | discrepant piece pv i₁ i₂ =>
      simp only
      refine exitShape_div ?_
      have hp : piece.length ≤ 0 + 2 := hout
      refine (length_buildIndicatorUnspent_le _ _ _ _).trans ?_
      change 3 ^ piece.length * (OracleEncBotLay.savedAcct inp st).E.length ≤ 10
      rw [savedAcct_E_length, mul_one]
      calc 3 ^ piece.length ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 10 := by norm_num
  · exact .pure (exitShape_completed _ _)

lemma nullCallback_leaves : AllLeaves ExitShape (OracleEncBotLay.nullCallback inp st) := by
  classical
  unfold OracleEncBotLay.nullCallback
  split_ifs
  · exact .pure (exitShape_completed _ _)
  · exact .pure (exitShape_div (by rw [savedAcct_E_length]; norm_num))

/-- **Every calibrated exit of `OracleEncBotLay` returns short held charts.** -/
lemma calibratedOf_leaves : AllLeaves ExitShape (OracleEncBotLay.calibratedOf inp st) := by
  unfold OracleEncBotLay.calibratedOf
  split
  · exact compCallback_leaves inp st
  · exact nullCallback_leaves inp st
  · exact .pure (exitShape_completed _ _)

end CalLeaves

section DebLeaves

open OracleEncBotDebitLay

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- What the leaves of the debit layout stage look like: an outcome of the shape of an exit, or a
hand-off whose calibrated exit returns outcomes of that shape. -/
def DebShape : EnclosedLevelOutcome k ⊕ EncDebitReady n K k → Prop
  | .inl o => ExitShape o
  | .inr r => AllLeaves ExitShape r.L.runCalibrated

lemma payTreeL_leaves (sv : Fin k → ℝ) : AllLeaves ExitShape (payTreeL inp sv) := by
  unfold payTreeL
  refine AllLeaves.bind _ fun pcs => AllLeaves.bind _ fun res => ?_
  cases res with
  | some t => exact .pure (exitShape_disc _ _ _)
  | none => exact AllLeaves.map' _ fun _ => exitShape_continued _ _ _ _ _

lemma fixStage_leaves (sv : Fin k → ℝ) (D : LD k) :
    AllLeaves (PostD ExitShape fun _ => True) (fixStage inp sv D) := by
  classical
  unfold fixStage
  refine AllLeaves.map' _ fun pv => ?_
  split_ifs
  · exact exitShape_disc _ _ _
  · trivial

lemma modelStage_leaves (sv : Fin k → ℝ) (D : LD k) (R : Fin 2 → DRec k) :
    AllLeaves (PostD ExitShape fun _ => True) (modelStage inp sv D R) := by
  classical
  unfold modelStage
  split_ifs
  · refine AllLeaves.map' _ fun vals => ?_
    split_ifs
    · exact exitShape_disc _ _ _
    · exact exitShape_completed _ _
  · exact .pure (exitShape_completed _ _)
  · exact .pure trivial

lemma demStage_leaves (sv : Fin k → ℝ) (r : EncDebitReady n K k) :
    AllLeaves (PostD ExitShape fun _ => True) (demStage inp sv r) := by
  classical
  unfold demStage
  split_ifs
  · refine AllLeaves.map' _ fun vals => ?_
    split_ifs
    · exact exitShape_disc _ _ _
    · exact exitShape_disc _ _ _
  · split
    · exact .pure (exitShape_disc _ _ _)
    · exact .pure (exitShape_completed _ _)
  · exact .pure trivial

lemma layStageD_leaves (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    AllLeaves DebShape (layStageD inp hk sv S fg zc) := by
  unfold layStageD
  refine AllLeaves.map (Q := PostD ExitShape fun r : EncDebitReady n K k =>
    AllLeaves ExitShape r.L.runCalibrated) ?_ ?_
  · refine allLeaves_bindD (allLeaves_okD _) fun _ _ => ?_
    refine allLeaves_bindD (allLeaves_okD _) fun _ _ => ?_
    refine allLeaves_bindD (fixStage_leaves inp sv _) fun _ _ => ?_
    refine allLeaves_bindD (allLeaves_okD _) fun _ _ => ?_
    refine allLeaves_bindD (modelStage_leaves inp sv _ _) fun _ _ => ?_
    refine allLeaves_bindD (allLeaves_okD _) fun _ _ => ?_
    refine allLeaves_bindD (allLeaves_okD _) fun _ _ => ?_
    refine allLeaves_bindD (allLeaves_okD _) fun _ _ => ?_
    refine allLeaves_bindD (demStage_leaves inp sv _) fun _ _ => ?_
    exact .pure (calibratedOf_leaves inp _)
  · intro x hx
    rcases x with o | r
    · exact hx
    · exact hx

lemma afterStockD_leaves (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : AllLeaves DebShape (afterStockD inp hk sv S) := by
  classical
  unfold afterStockD
  split_ifs
  all_goals first
    | exact AllLeaves.map (payTreeL_leaves inp sv) fun o ho => (ho : DebShape (Sum.inl o))
    | exact .pure (exitShape_disc _ _ _)
    | exact AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ => layStageD_leaves inp hk sv S _ _

/-- **The leaves of the debit layout stage.** Every early outcome is a discrepancy, a
continuation or a completion, and the calibrated exit of every hand-off returns short held
charts. -/
theorem runEncDebitLay_leaves : AllLeaves DebShape (runEncDebitLay inp) := by
  classical
  unfold runEncDebitLay
  split_ifs with hm
  · refine allLeaves_bind_of (Q := fun x => ∀ o, x = Sum.inl o → ExitShape o) ?_ ?_
    · unfold OracleEncBotFull.runEncStock
      refine AllLeaves.bind _ fun sv => AllLeaves.map' _ fun res => ?_
      intro o ho
      cases res with
      | inl Wd =>
        simp only [OracleEncBotFull.stockConvert, Sum.inl.injEq] at ho
        rw [← ho]; exact exitShape_disc _ _ _
      | inr S => simp [OracleEncBotFull.stockConvert] at ho
    · intro x hx
      cases x with
      | inl o => exact .pure (hx o rfl)
      | inr q => exact afterStockD_leaves inp _ q.1 q.2
  · exact .pure (exitShape_completed _ _)

end DebLeaves

end LeanCubic.UpperBound.OracleEncBotComplete

/-! ## Part 3: The hand-off to the decision table, and the composed runner -/

namespace LeanCubic.UpperBound.OracleEncBotComplete

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open LeanCubic.UpperBound.OracleEncBotAuditV2 (EncTwoLayoutsV2 AllLeaves ExitShape
  runEncBotAuditV2 specDep_and_leaves runEncBotAuditV2_leaves)
open LeanCubic.UpperBound.OracleEncBotDebitLay (EncDebitReady runEncDebitLay)
open Set MeasureTheory
open scoped BigOperators

section SpecP

variable {n K k : ℕ}

/-- **The decision table under `ValidP`**, with any property of the exits that also holds at the
leaves of the calibrated exit. -/
theorem runEncBotAuditV2_specP {C_w : ℝ} (hCw : OracleEncBotAuditV2.C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.ValidP C_w V inp)
    (PostExtra : EnclosedLevelOutcome k → Prop) (hPost : ∀ out, ExitShape out → PostExtra out)
    (hcalPost : AllLeaves PostExtra L.runCalibrated) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp ∧ PostExtra out)
      (runEncBotAuditV2 inp L) :=
  (specDep_and_leaves (OracleEncBotAuditV2.runEncBotAuditV2_specP' hCw V j₀ inp hj hj₀ hinp L hL)
    (runEncBotAuditV2_leaves inp L hPost hcalPost)).mono fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩

end SpecP

section Ready

variable {n K k : ℕ}

/-- The private fits of the two modules agree at the last scale, where `levelCutoff K (H + 1)`
is `d_H`. -/
lemma chooseFit_b_congr {G : BipOpenGraph (Fin k) (Fin k)} {H : Finset (Fin k)} {d d' : ℕ}
    (h : d = d') (A : Fin k → Fin k → ℝ) :
    (chooseOptimalPrivateFit G H d A).b = (chooseOptimalPrivateFit G H d' A).b := by
  subst h; rfl

lemma fitL_b_eq (inp : EnclosedLevelInput n K k) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (sv : Fin k → ℝ) (c : Fin inp.numCls) :
    (OracleEncBotAuditV2.fitL inp sv c).b = (OracleEncBotDebitLay.fitL inp sv c).b := by
  have h : levelCutoff K inp.j = OracleEncBotDebitLay.dH K := by
    rw [hj]; exact OracleEncBotDebitLay.levelCutoff_last
  unfold OracleEncBotAuditV2.fitL OracleEncBotDebitLay.fitL
  exact chooseFit_b_congr h _

/-- The hand-off of the debit layout stage as an input of the decision table, with the calibrated
exit `X`. -/
noncomputable def readyV2 (r : EncDebitReady n K k) (X : RWTree n (EnclosedLevelOutcome k)) :
    EncTwoLayoutsV2 n K k :=
  { toEncTwoLayouts := { r.L with runCalibrated := X }, sv := r.sv }

/-- What a calibrated exit must do (the clause `calibrated` of `EncTwoLayoutsV2.Valid`). -/
def CalOK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : EncDebitReady n K k) (X : RWTree n (EnclosedLevelOutcome k)) : Prop :=
  ∀ C, r.L.C_opt = some C → (∀ i, 0 < r.L.cVal i) → r.L.calPassed = true →
    (∀ i, r.L.D_err i ≤ 100 * r.L.mode.t_trig k * r.L.cVal i) →
    (∀ i, r.b_err i ≤ 100 * r.L.mode.t_trig k * r.L.cVal i) →
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) X

lemma readyV2_b_err {inp : EnclosedLevelInput n K k} (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {C_w : ℝ} {V : Fin n → CakeValuation} {r : EncDebitReady n K k} (hr : r.Valid C_w V inp)
    (X : RWTree n (EnclosedLevelOutcome k)) (i : Fin k) :
    (readyV2 r X).b_err inp i = r.b_err i := by
  rw [hr.b_eq]
  unfold EncTwoLayoutsV2.b_err OracleEncBotDebitLay.bErr
  rw [fitL_b_eq inp hj]
  rfl

/-- **A valid hand-off is a valid input of the decision table**, once its calibrated exit does
what the table asks. -/
theorem readyV2_validP {inp : EnclosedLevelInput n K k}
    (hj : inp.j = GlobalComplexity.levelsH K + 1) {C_w : ℝ} {V : Fin n → CakeValuation}
    {r : EncDebitReady n K k} (hr : r.Valid C_w V inp) {X : RWTree n (EnclosedLevelOutcome k)}
    (hX : CalOK C_w V inp r X) : (readyV2 r X).ValidP C_w V inp := by
  have hb := readyV2_b_err hj hr X
  exact
  { ord_zero := hr.ord_zero
    shell_part := hr.shell_part
    src_phys := hr.src_phys
    src_score := hr.src_score
    wit_phys := hr.wit_phys
    wit_score := hr.wit_score
    wit_sub := hr.wit_sub
    wit_ref := hr.wit_ref
    M_perfect := hr.M_perfect
    sv_eq := hr.sv_eq
    D_ge := fun a i => by rw [hb]; exact hr.D_ge a i
    c_eq := hr.c_eq
    c_pos := hr.c_pos
    Fsh_ge := hr.Fsh_ge
    anchor_share := hr.anchor_share
    shell_share := hr.shell_share
    dem_fit := fun i => by rw [hb]; exact hr.dem_fit i
    anchor_bk := hr.anchor_bk
    T_bk := hr.T_bk
    wit_cover := fun a _ _ => hr.wit_cover a
    wit_bk := fun a _ => Or.inr (hr.wit_bk a)
    zVal_eq := hr.zVal_eq
    cal_fail := hr.cal_fail
    calibrated := fun C hC hc hp hD hbb =>
      hX C hC hc hp hD fun i => by rw [← hb]; exact hbb i }

end Ready

section Runner

variable {n K k : ℕ}

/-- The calibrated exit of a hand-off: the given exit for fine stock, the exit of
`OracleEncBotLay` otherwise. -/
noncomputable def calExit (fine : EncDebitReady n K k → RWTree n (EnclosedLevelOutcome k))
    (r : EncDebitReady n K k) : RWTree n (EnclosedLevelOutcome k) :=
  if r.case = .fine then fine r else r.L.runCalibrated

/-- **The enclosed last scale with a given fine calibrated exit**: the debit layout stage, then
the decision table on its two layouts. -/
noncomputable def runEncBotGlue (fine : EncDebitReady n K k → RWTree n (EnclosedLevelOutcome k))
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runEncDebitLay inp).bind fun x =>
    match x with
    | .inl o => .pure o
    | .inr r => runEncBotAuditV2 inp (readyV2 r (calExit fine r))

/-- The weight constant of the composed runner. -/
noncomputable def C_w_enc_glue : ℝ := 10 ^ 6

lemma C_w_enc_glue_pos : 0 < C_w_enc_glue := by unfold C_w_enc_glue; norm_num

/-- **Specification of the composed runner.** If the fine calibrated exit does what the decision
table asks, and returns short held charts, then every run returns a verified outcome within the
level budget, and every early division holds at most `10` entries. The `c_ref` precondition of
the table is not needed. -/
theorem runEncBotGlue_spec {C_w : ℝ} (hCw : C_w_enc_glue ≤ C_w) (V : Fin n → CakeValuation)
    (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    (fine : EncDebitReady n K k → RWTree n (EnclosedLevelOutcome k))
    (hfine : ∀ r : EncDebitReady n K k, r.Valid C_w V inp → r.case = .fine →
      CalOK C_w V inp r (fine r))
    (hfineShape : ∀ r : EncDebitReady n K k, r.case = .fine → AllLeaves ExitShape (fine r)) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ ExitShape out) (runEncBotGlue fine inp) := by
  classical
  have hCwD : OracleEncBotDebitLay.C_w_enc_debit ≤ C_w := by
    unfold OracleEncBotDebitLay.C_w_enc_debit; unfold C_w_enc_glue at hCw; linarith
  have hCwA : OracleEncBotAuditV2.C_w_enc_aud_v2 ≤ C_w := by
    unfold OracleEncBotAuditV2.C_w_enc_aud_v2; unfold C_w_enc_glue at hCw; linarith
  have hCw0 : 0 ≤ C_w := C_w_enc_glue_pos.le.trans hCw
  have hW := levelWorkBudget_nonneg hCw0 K inp.j
  have h1 := specDep_and_leaves
    (OracleEncBotDebitLay.runEncDebitLay_spec hCwD V j₀ inp hinp hj hj₀ hpub)
    (runEncDebitLay_leaves inp)
  unfold runEncBotGlue
  refine h1.bind fun x q₁ ⟨⟨hq₁, hpost⟩, hshape⟩ => ?_
  cases x with
  | inl o =>
    refine .pure ⟨⟨?_, hpost⟩, hshape⟩
    have : ((q₁ + 0 : ℕ) : ℝ) = (q₁ : ℝ) := by simp
    rw [this]; linarith
  | inr r =>
    have hX : CalOK C_w V inp r (calExit fine r) := by
      unfold calExit
      split_ifs with hf
      · exact hfine r hpost hf
      · exact fun C hC hc hp hD hb => hpost.calibrated C hC hc hp hf hD hb
    have hXs : AllLeaves ExitShape (calExit fine r) := by
      unfold calExit
      split_ifs with hf
      · exact hfineShape r hf
      · exact hshape
    refine (runEncBotAuditV2_specP hCwA V j₀ inp hj hj₀ hinp (readyV2 r (calExit fine r))
      (readyV2_validP hj hpost hX) ExitShape (fun _ h => h) hXs).mono
      fun out q₂ ⟨hq₂, hsem, hsh⟩ => ⟨⟨?_, hsem⟩, hsh⟩
    push_cast; linarith

lemma hundred_le_divSlotCap (K j : ℕ) : 100 ≤ divSlotCap K j := by
  unfold divSlotCap
  have := Nat.one_le_pow (H_levels K + 1 - j) 100 (by norm_num)
  omega

/-- An exit of short shape holds at most `divSlotCap K j` entries in every early division. -/
lemma exitShape_le_divSlotCap {out : EnclosedLevelOutcome k} (h : ExitShape out) (K j : ℕ) :
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K j :=
  fun acct kind he => (h acct kind he).trans (le_trans (by norm_num) (hundred_le_divSlotCap K j))

/-- **Specification of the composed runner, in the form of the level interface**: a verified
outcome within the level budget, and every early division holds at most `divSlotCap K j`
entries. -/
theorem runEncBotGlue_spec' {C_w : ℝ} (hCw : C_w_enc_glue ≤ C_w) (V : Fin n → CakeValuation)
    (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    (fine : EncDebitReady n K k → RWTree n (EnclosedLevelOutcome k))
    (hfine : ∀ r : EncDebitReady n K k, r.Valid C_w V inp → r.case = .fine →
      CalOK C_w V inp r (fine r))
    (hfineShape : ∀ r : EncDebitReady n K k, r.case = .fine → AllLeaves ExitShape (fine r)) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧
      ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j)
      (runEncBotGlue fine inp) :=
  (runEncBotGlue_spec hCw V j₀ inp hinp hj hj₀ hpub fine hfine hfineShape).mono
    fun _ _ ⟨hv, hs⟩ => ⟨hv, exitShape_le_divSlotCap hs K inp.j⟩

end Runner

end LeanCubic.UpperBound.OracleEncBotComplete
