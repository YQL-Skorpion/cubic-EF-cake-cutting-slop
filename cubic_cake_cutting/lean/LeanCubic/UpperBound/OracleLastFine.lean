import LeanCubic.UpperBound.OracleLastFineLayout
import LeanCubic.UpperBound.OracleLastF5Audit
import LeanCubic.UpperBound.OracleLastFineCalPay
import LeanCubic.UpperBound.OracleLastDirectGlue
import LeanCubic.UpperBound.OracleSmallSubtree

/-!
# The last scale, fine stock: the assembled branch

This module assembles the `.fine` branch of Lemma C.5 at the last scale from its three parts: the
two layouts (`OracleLastFineLayout`), the Section F.5 decision table at `E = ∅`
(`OracleLastF5Audit`) and the payment at the calibrated outcome (`OracleLastFineCalPay`). It
instantiates the two fine-branch interfaces that the trial runners take as parameters.

## Main results

* `runFine` and `runFine_spec`: the branch on the remaining chart of a tightened state. Every run
  returns a valid unit outcome with the charge `LastCharge` and at most ten recorded slots, within
  `C_fine (|G| + k m + k)` queries, where `C_fine = 3 C_inner = 90600`.
* `directFineRunner : OracleLastDirectGlue.FineRunner`, with `C_rem_fine = 10`.
* `smallFineRunner : OracleSmallSubtree.FineRunner`, the same runner at `m = 1`.

## The protocol (`fineTree`)

1. Build the two layouts (`runFineLayoutS`). An early outcome is returned as it is.
2. Give every row one signed pair: the larger of the witnesses of the two layouts, or the extra
   witness of the mode if it is larger still (`selOf`). The extra witness is the low-window
   witness, or the high-window witness moved onto a working slot and the calibration host
   (`moveHi`, at most five queries).
3. Run the decision table on `mkInp`, and return its exit. At the calibrated outcome, pay the
   nominated marks on the intact reserve (`calStage`). In the other modes the calibrated outcome
   cannot occur, since the extra witness or the failed calibration rules it out.

## Where this module departs from `OracleLastFineLayout`

The decision table keeps two exchange hosts per layout, the same for all rows, and a pair found in
layout `a` must lie on the exchange hosts of the other layout. `OracleLastFineLayout` puts the pairs
of layout `a` on its working slot and its spare, the low-window witness on `W₁ = slotAt 0` and the
calibration host, and the high-window witness on two of `spare₁`, `W₁` and the calibration host.
Then five slots can carry the larger side of a pair, while the two layouts offer four exchange
hosts, so no choice of hosts accommodates all pairs, even after prefix comparisons. Every row needs
its pair, because the table bounds both shortfalls of a row by its discrepancy `D̂_i`.

So after a passed calibration `runFineLayoutS` audits the rows of both layouts against the
calibration host, and the high-window test uses `W₂ = slotAt 1` as its spare. Every pair then lies
on a working slot and the calibration host. Layout `0` keeps `W₂` and the calibration host whole at
the depot, and layout `1` keeps `W₁` and the calibration host. The table's calibration host matters
only after a failed calibration (`StoppedTwoLayouts.Valid.cal`), so here it is `spare₁`. A
high-window pair on `W₁` and `W₂` is
compared with a prefix of the calibration host of the same reference value. After a failed
calibration the layouts are those of `OracleLastFineLayout`. The protocols, specifications and
costs are those of `OracleLastFineLayout` with the spares as parameters (`runFixedPairS`,
`runNomPairS`, `hiStage_specS`).
-/

namespace LeanCubic.UpperBound.OracleLastFine

open LeanCubic LeanCubic.UpperBound
open TrialToolkit TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
  OracleLastFineLayout
open LeanCubic.UpperBound.OracleLastF5Audit (Px oth oth_oth StoppedTwoLayouts AuditMode Fv DhTrue
  F5UnitResult runUnitF5Audit runUnitF5Audit_spec C_f5_unit)
open LeanCubic.UpperBound.OracleLastFineCalPay (fineTrig markThr calGain calScore LayoutOpenValid
  runFineCalibratedPay runFineCalibratedPay_spec_ctx)
open Set MeasureTheory
open scoped BigOperators


/-! ## Part 1: The layouts with chosen comparison spares -/

section SpareDefs

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- Validity of layout `a` whose rows are audited against the comparison spare `slotAt sp`
(`FineLay.Valid` with the spare as a parameter). -/
structure LayOK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (hk : 1 ≤ k) (tOrd : Fin k ≃ Fin k) (a : Fin 2) (sp : Fin 8) (L : FineLay k S) : Prop where
  hold_eq : L.hold = layHold S a L.cuts tOrd P.d_dep L.own
  cuts : CutsOK S a L.cuts
  shell_cons : IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx a)) L.cuts.shellG
  shell_val : ∀ t, B.normVal W P.r_ref (L.cuts.shellG t).toSet = P.F / k
  layout : LayoutValid (Set.Ioc 0 1 \ S.C0.toSet) L.hold
  obs : ∀ i t, (i, t) ∈ P.G.edges → L.obs i t = (W i).val (slotListSet (L.hold t))
  matching : P.G.IsPerfectMatching L.M
  short : ∀ i, P.G.rowShortfall (fun i' t => table i' t + L.obs i' t) L.M i ≤
    pList k * B.rawBankVal i * (L.wit i).D
  wit : ∀ i, (L.wit i).row = i ∧ (L.wit i).hostX = S.specialSlots.slotAt (wIdx a) ∧
    (L.wit i).hostY = S.specialSlots.slotAt sp ∧ (L.wit i).Valid W B P.r_ref

/-- Validity of the mode, with the high-window spare `slotAt hs`. -/
def ModeOK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (cal : CalibrationPrefixResult (Fin k)) (hs : Fin 8) (lay : Fin 2 → FineLay k S) :
    FineMode k → Prop
  | .uncal => cal.passed = false ∧ ∀ a, (lay a).own = fun _ => P.d_dep
  | .low w => cal.passed = true ∧ (∀ a, (lay a).own = fun _ => P.d_dep) ∧
      w.Valid W B P.r_ref ∧ w.hostX = S.specialSlots.slotAt (wIdx 0) ∧
      w.hostY = S.specialSlots.calHostZ ∧ P.q * S.bVal w.row / 8 ≤ w.D
  | .nominated D hi => cal.passed = true ∧ (lay 0).own = (lay 1).own ∧ D ⊆ P.G.edges ∧
      (min P.m (Finset.univ.sup P.G.buyerDeg) ≤ 32 * D.card ∨
        ¬ (P.G.filterEdges (· ∉ D)).IsElementary) ∧
      (hi = none → ∀ i t, (i, t) ∈ D → markThrL P * (W i).val S.C0.toSet ≤
        (table i ((lay 0).M i) + (lay 0).obs i ((lay 0).M i)) - (table i t + (lay 0).obs i t)) ∧
      (∀ w, hi = some w → w.Valid W B P.r_ref ∧
        w.hostX ∈ [S.specialSlots.slotAt hs, S.specialSlots.slotAt (wIdx 0),
          S.specialSlots.calHostZ] ∧
        w.hostY ∈ [S.specialSlots.slotAt hs, S.specialSlots.slotAt (wIdx 0),
          S.specialSlots.calHostZ] ∧
        markThrL P * S.bVal w.row / pList k ≤ w.D)

/-- Validity of a stopped pair with spares `sp` and high-window spare `slotAt hs`. -/
def PairOK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (cal : CalibrationPrefixResult (Fin k)) (hk : 1 ≤ k) (sp : Fin 2 → Fin 8) (hs : Fin 8)
    (pr : FineStoppedPair k S) : Prop :=
  pr.tOrd ⟨0, hk⟩ = P.d_dep ∧ (∀ a, LayOK W B P table S hk pr.tOrd a (sp a) (pr.lay a)) ∧
    ModeOK W B P table S cal hs pr.lay pr.mode

/-- The comparison spares of a mode: the two spares after a failed calibration, and the
calibration host for both layouts after a passed one. -/
def spMode : FineMode k → Fin 2 → Fin 8
  | .uncal => sIdx
  | _ => fun _ => 7

/-- The high-window spare: the working slot `W₂` of the second layout. -/
def hiSp : Fin 8 := 1

/-- Validity of the result of the modified builder. -/
def ResOK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (cal : CalibrationPrefixResult (Fin k)) (hk : 1 ≤ k) : FineLayoutResult S → Prop
  | .earlyExit out => ExitOK W P.G table P.m out
  | .stopped pr => PairOK W B P table S cal hk (spMode pr.mode) hiSp pr

/-- The two fixed-placement layouts with comparison spares `sp`. -/
noncomputable def runFixedPairS (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (wv : Fin 2 × Fin k → ℝ) (sp : Fin 2 → Fin 8) (mode : FineMode k) :
    Ex k (FineStoppedPair k S) :=
  bindE (okE (runShared hk B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
      (nArmDepot S P.d_dep))) fun sh =>
    bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 0 (cutsOf S sh 0) (tOrdOf hk P.d_dep)
        P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
          (nArmDepot S P.d_dep) sh.compR) sh.compR)
        (faceOwn S fgL fgR (fun _ => P.d_dep)) (fun i => wv (0, i))
        (S.specialSlots.slotAt (sp 0)) (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr))
      fun res0 =>
      bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 1 (cutsOf S sh 1) (tOrdOf hk P.d_dep)
          P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
            (nArmDepot S P.d_dep) sh.compR) sh.compR)
          (faceOwn S fgL fgR (fun _ => P.d_dep)) (fun i => wv (1, i))
          (S.specialSlots.slotAt (sp 1)) (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr))
        fun res1 => .pure (.ok ⟨tOrdOf hk P.d_dep, fun a => if a = 0 then
          toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 0 (cutsOf S sh 0) res0 else
          toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 1 (cutsOf S sh 1) res1, mode⟩)

/-- The nominated layouts with comparison spares `sp` and high-window spare `slotAt hs`. -/
noncomputable def runNomPairS (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) (wv : Fin 2 × Fin k → ℝ)
    (sp : Fin 2 → Fin 8) (hs : Fin 8)
    (dp : Fin S.numForeground × Fin k → ℝ × ℝ × ℝ × ℝ) : Ex k (FineStoppedPair k S) :=
  bindE (okE (runShared hk B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
      (nArmSites (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
        (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2)))
    fun sh =>
    bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 0 (cutsOf S sh 0) (tOrdOf hk P.d_dep)
        P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
          (nArmSites (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
            (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2)
          sh.compR) sh.compR)
        (fun _ t => (nArmSites
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2 t : ℝ) *
            (P.F + P.δ_raw))
        (fun i => wv (0, i)) (S.specialSlots.slotAt (sp 0))
        (fun _ pr => boostPlan P.G M (S.specialSlots.slotAt (wIdx 0)) dp
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2
          (etaNom (uWin P) (cal.zVal P.r_ref) dp) pr))
      fun res0 =>
      bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 1 (cutsOf S sh 1) (tOrdOf hk P.d_dep)
          P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
            (nArmSites
              (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
              (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2)
            sh.compR) sh.compR)
          (faceOwn S fgL fgR res0.pl.own) (fun i => wv (1, i)) (S.specialSlots.slotAt (sp 1))
          (fun _ pr => plainPlan P.G res0.pl.own pr))
        fun res1 =>
        bindE (okE (hiStage B P.r_ref (lamHW P) (markThrL P) S.bVal (S.specialSlots.slotAt (wIdx 0))
            S.specialSlots.calHostZ (S.specialSlots.slotAt hs) cal.Z
            (trueN table B S (tOrdOf hk P.d_dep) P.d_dep res0.pv fgL fgR res0.pl.own res0.gv)
            res0.pl.M res0.pl.desig
            (listL res0.g (S.specialSlots.slotAt (wIdx 0)) res0.pr res0.pl.debL res0.pl.M)
            (listR res0.g (S.specialSlots.slotAt (wIdx 0)) res0.pr res0.pl.debL res0.pl.M)))
          fun hi => .pure (.ok ⟨tOrdOf hk P.d_dep, fun a => if a = 0 then
            toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 0 (cutsOf S sh 0) res0 else
            toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 1 (cutsOf S sh 1) res1,
            .nominated res0.pl.desig hi⟩)

/-- **The fine layout builder with chosen spares.** It runs `OracleLastFineLayout.runFineLayout`,
except that after a passed calibration both layouts audit their rows against the calibration
host, and the high-window test uses the working slot `W₂` as its spare. Then every signed pair
lies on the working slot of its layout and the calibration host, which the other layout keeps
whole at the depot. -/
noncomputable def runFineLayoutS (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) : RWTree k (FineLayoutResult S) :=
  (bindE (fgTest table M S fgL fgR) fun _ =>
    bindE (okE (readWv B S)) fun wv =>
      bindE (prelude table M B S fgL fgR cal wv) fun pm =>
        match pm with
        | .uncal => runFixedPairS hk table M B S fgL fgR wv sIdx .uncal
        | .low w => runFixedPairS hk table M B S fgL fgR wv (fun _ => 7) (.low w)
        | .nom dp => runNomPairS hk table M B S fgL fgR cal wv (fun _ => 7) hiSp dp).map fun e =>
    match e with
    | .error o => .earlyExit o
    | .ok pr => .stopped pr

end SpareDefs

/-! ### Specifications -/

section SpareSpecs

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

theorem runLay_ctxS (FC : FineCtx W B P table M S fgL fgR cal) {nArm : Fin k → ℕ}
    {sh : SharedRes k S}
    (hsh : SharedPost W B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep nArm FC.hk sh)
    (a : Fin 2) (j : Fin 8) (hj : j ≠ wIdx a) (faceN : Fin k → Fin k → ℝ) (σ : ℝ)
    (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (plan : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground)
    (hplan : ∀ pv pr, FixPost W B P.G S a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep) P.d_dep
        (refvSh S P.d_dep nArm sh) pv →
      PrefPost W B P.G P.r_ref (S.specialSlots.slotAt (wIdx a))
        (dTgt P.G (aN table B S (tOrdOf FC.hk P.d_dep) P.d_dep pv faceN) (fun i => wv (a, i))) pr →
      PlanOK W B P.G P.r_ref S (S.specialSlots.slotAt (wIdx a)) fgL fgR faceN P.F σ pr (plan pv pr)) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (LayPost W B P.G P.r_ref S fgL fgR table P.F σ a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep)
          P.d_dep (refvSh S P.d_dep nArm sh) faceN (fun i => wv (a, i))
          (S.specialSlots.slotAt j) plan))
      (layCost P.G S (tOrdOf FC.hk P.d_dep) P.d_dep)
      (runLay FC.hk table P.G M P.r_ref B S fgL fgR P.F a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep)
        P.d_dep (refvSh S P.d_dep nArm sh) faceN (fun i => wv (a, i))
        (S.specialSlots.slotAt j) plan) := by
  have hk := FC.hk
  have hF := FC.num.hF
  have hδ := FC.num.hδ
  have hFpos := P.hF_pos
  have hrawr := B.hRawPos P.r_ref
  refine runLay_spec FC.C S fgL fgR (δ := P.δ_raw) a (cutsOf S sh a) (tOrdOf hk P.d_dep) P.d_dep
    (refvSh S P.d_dep nArm sh) faceN (fun i => wv (a, i)) (S.specialSlots.slotAt j) plan
    (fun x hx => refv_correct FC.hS hsh rfl a x hx) (fun i => hwv a i) (FC.spec_ref _)
    (FC.spec_disj (Ne.symm hj)) ?_ (fun i => ?_) ?_ ?_ hplan
  · rw [FC.spec_raw, FC.spec_raw]
    nlinarith
  · have := abs_le.mp (FC.spec_ftest (wIdx a) i)
    rw [hwv]; linarith
  · rw [hF, hδ]
    have := ypow_anti hk (show 3 ≤ 8300 by norm_num)
    linarith
  · rw [hF, hδ]; exact clip_fit hk FC.m_le

theorem lay_validS (FC : FineCtx W B P table M S fgL fgR cal) {nArm : Fin k → ℕ}
    {sh : SharedRes k S}
    (hsh : SharedPost W B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep nArm FC.hk sh)
    {a : Fin 2} {j : Fin 8} {faceN : Fin k → Fin k → ℝ} {σ : ℝ} {wv : Fin k → ℝ}
    {planF : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground}
    {res : LayRes k S}
    (h : LayPost W B P.G P.r_ref S fgL fgR table P.F σ a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep)
      P.d_dep (refvSh S P.d_dep nArm sh) faceN wv (S.specialSlots.slotAt j) planF res) :
    LayOK W B P table S FC.hk (tOrdOf FC.hk P.d_dep) a j
      (toLay table B S (tOrdOf FC.hk P.d_dep) P.d_dep fgL fgR a (cutsOf S sh a) res) := by
  obtain ⟨hc, hlv, hobs, hshort⟩ := lay_facts FC.C FC.hS FC.hfg h hsh.base (hsh.shell a)
  refine ⟨rfl, hc, hsh.shell_cons a, hsh.shell_val a, hlv, hobs, h.plan.M_perfect, fun i => ?_,
    fun i => ?_⟩
  · refine (hshort i).trans ?_
    have hD : 0 ≤ (res.wit i).D := by
      rw [((h.wit i).2.2.2.1).2.2.2.2]; exact abs_nonneg _
    have hp := pList_ge FC.hk FC.m_le
    have hr := (B.hRawPos i).le
    change B.rawBankVal i * ((2 * (6 * ((4 + 2 * S.numForeground : ℕ) : ℝ) + 4)) * (res.wit i).D) ≤
      pList k * B.rawBankVal i * (res.wit i).D
    nlinarith [mul_le_mul_of_nonneg_right hp hD]
  · obtain ⟨h1, h2, h3, h4, -⟩ := h.wit i
    exact ⟨h1, h2, h3, h4⟩

theorem runFixedPairS_spec (FC : FineCtx W B P table M S fgL fgR cal)
    (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (sp : Fin 2 → Fin 8) (hsp : ∀ a, sp a ≠ wIdx a) (hs : Fin 8)
    (mode : FineMode k)
    (hmode : ∀ lay : Fin 2 → FineLay k S, (∀ a, (lay a).own = fun _ => P.d_dep) →
      ModeOK W B P table S cal hs lay mode) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (fun pr => pr.mode = mode ∧ PairOK W B P table S cal FC.hk sp hs pr))
      (pairCost P S FC.hk) (runFixedPairS FC.hk table M B S fgL fgR wv sp mode) := by
  unfold runFixedPairS pairCost
  have hnArm : ∀ t, nArmDepot S P.d_dep t ≤ 2 * S.numForeground := fun t => by
    unfold nArmDepot; split_ifs <;> omega
  refine spec_bindE (spec_okE (runShared_spec FC.C FC.hS P.d_dep (nArmDepot S P.d_dep) hnArm
    (hTC_of FC))) fun sh hsh => ?_
  have hcard := card_depot S P.d_dep
  refine spec_bindE (runLay_ctxS FC hsh 0 (sp 0) (hsp 0) (faceOwn S fgL fgR fun _ => P.d_dep) 0 wv
    hwv (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr)
    (fun pv pr hpv hpr => plain_hplan FC hft 0 (fun _ => P.d_dep) hcard _ pv pr hpv hpr))
    fun res0 h0 => ?_
  have hb : layCost P.G S (tOrdOf FC.hk P.d_dep) P.d_dep + 0 ≤ layCost P.G S (tOrdOf FC.hk P.d_dep)
      P.d_dep + highCost (lamHW P) (4 + 2 * S.numForeground) := by omega
  refine RWTree.Spec.mono_budget ?_ hb
  refine spec_bindE (q₂ := 0) (runLay_ctxS FC hsh 1 (sp 1) (hsp 1)
    (faceOwn S fgL fgR fun _ => P.d_dep) 0 wv hwv
    (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr)
    (fun pv pr hpv hpr => plain_hplan FC hft 1 (fun _ => P.d_dep) hcard _ pv pr hpv hpr))
    fun res1 h1 => spec_pureE ?_
  have hv0 := lay_validS FC hsh h0
  have hv1 := lay_validS FC hsh h1
  refine ⟨rfl, tOrdOf_zero FC.hk P.d_dep, fun a => ?_, hmode _ fun a => ?_⟩
  · fin_cases a
    · simpa using hv0
    · simpa using hv1
  · fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, toLay]
      rw [h0.pl_eq]; exact plainPlan_own _ _ _
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, toLay]
      rw [h1.pl_eq]; exact plainPlan_own _ _ _

end SpareSpecs

section HiSpare

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

/-- Postcondition of the high-window stage with spare `slotAt hs`. -/
def HiPostS (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (hs : Fin 8) (T : Fin k → Fin k → ℝ) (M' : Fin k ≃ Fin k) (D : Finset (Fin k × Fin k))
    (hi : Option (Wit k)) : Prop :=
  (hi = none → ∀ i t, (i, t) ∈ D → markThrL P * S.bVal i ≤ T i (M' i) - T i t) ∧
  (∀ w, hi = some w → w.Valid W B P.r_ref ∧
    w.hostX ∈ [S.specialSlots.slotAt hs, S.specialSlots.slotAt (wIdx 0),
      S.specialSlots.calHostZ] ∧
    w.hostY ∈ [S.specialSlots.slotAt hs, S.specialSlots.slotAt (wIdx 0),
      S.specialSlots.calHostZ] ∧
    markThrL P * S.bVal w.row / pList k ≤ w.D)

theorem hiStage_specS (FC : FineCtx W B P table M S fgL fgR cal) (hs : Fin 8)
    (hs0 : hs ≠ wIdx 0) (hs7 : hs ≠ 7) {tOrd : Fin k ≃ Fin k}
    {d : Fin k} {faceN : Fin k → Fin k → ℝ} {wv : Fin k → ℝ} {σ : ℝ} (res : LayRes k S)
    (hpref : PrefPost W B P.G P.r_ref (S.specialSlots.slotAt (wIdx 0))
      (dTgt P.G (aN table B S tOrd d res.pv faceN) wv) res.pr)
    (hplan : PlanOK W B P.G P.r_ref S (S.specialSlots.slotAt (wIdx 0)) fgL fgR faceN P.F σ res.pr
      res.pl)
    (hwork : PartOf res.g (S.specialSlots.slotAt (wIdx 0)))
    (hwork_val : ∀ t, B.normVal W P.r_ref (res.g t).toSet = LastScale.slotGrant k P.F res.pl.p t)
    (hgv : ∀ p ∈ P.G.edges, res.gv p = B.normVal W p.1 (res.g p.2).toSet)
    (hclip : ∀ i, rowMaxN P.G (aN table B S tOrd d res.pv faceN) i -
      aN table B S tOrd d res.pv faceN i (res.pl.M i) ≤ wv i / 2)
    (hσ : lamHW P * cal.zVal P.r_ref ≤ σ) :
    RWTree.Spec W (HiPostS W B S hs (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv)
        res.pl.M res.pl.desig)
      (highCost (lamHW P) (4 + 2 * S.numForeground))
      (hiStage B P.r_ref (lamHW P) (markThrL P) S.bVal (S.specialSlots.slotAt (wIdx 0))
        S.specialSlots.calHostZ (S.specialSlots.slotAt hs) cal.Z
        (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv) res.pl.M res.pl.desig
        (listL res.g (S.specialSlots.slotAt (wIdx 0)) res.pr res.pl.debL res.pl.M)
        (listR res.g (S.specialSlots.slotAt (wIdx 0)) res.pr res.pl.debL res.pl.M)) := by
  classical
  have hk := FC.hk
  set T := trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv
  set W1 := S.specialSlots.slotAt (wIdx 0)
  unfold hiStage
  split_ifs with h
  · obtain ⟨hD, hlt⟩ := h.choose_spec
    set i := h.choose.1
    set t := h.choose.2
    have hit : (i, t) ∈ P.G.edges := hplan.desig_sub hD
    have hcmp := lists_compare FC.C hpref hplan hwork_val hgv hclip i t hit
    have hslack := hplan.desig_slack i t hD
    have htne : t ≠ res.pl.M i := by
      intro he
      rw [he] at hslack
      have : 0 < σ := lt_of_lt_of_le (by
        rw [lamHW_eq FC, FC.hzVal]; exact mul_pos (ypow_pos hk 507) FC.hZr) hσ
      linarith
    have hraw := B.hRawPos i
    have hrawr := B.hRawPos P.r_ref
    have hc : (W i).val S.C0.toSet = S.bVal i * B.rawBankVal i := by
      rw [FC.hS.hbVal, FC.C.raw_mul_normVal]
    have hcpos : 0 < (W i).val S.C0.toSet := by rw [hc]; exact mul_pos (FC.hbpos i) hraw
    have hlam := lamHW_eq FC
    have hspec := highWin_spec FC.C P.r_ref (lam := lamHW P) (c := (W i).val S.C0.toSet) W1
      S.specialSlots.calHostZ (S.specialSlots.slotAt hs) cal.Z
      (FC.spec_disj (j := wIdx 0) (j' := 7) (by decide))
      (FC.spec_disj (j := wIdx 0) (j' := hs) (Ne.symm hs0))
      (FC.spec_disj (j := 7) (j' := hs) (Ne.symm hs7)) FC.hZsub
      (by rw [FC.spec_raw, FC.spec_raw]; nlinarith [P.hF_pos])
      (by rw [FineCtx.calHost_eq S, FC.spec_raw, FC.spec_raw]; nlinarith [P.hF_pos]) i
      (listL res.g W1 res.pr res.pl.debL res.pl.M i t) (listR res.g W1 res.pr res.pl.debL res.pl.M i t)
      (by
        intro X hX
        simp only [listL, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | rfl | ⟨y, hy, rfl⟩
        · exact hwork.sub _
        · exact W1.prefixAt_subset _
        · exact hplan.deb_sub i t y hy)
      (by
        intro X hX
        simp only [listR, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | rfl | ⟨y, hy, rfl⟩
        · exact hwork.sub _
        · exact W1.prefixAt_subset _
        · exact hplan.deb_sub i _ y hy)
      hcpos (by rw [← FC.C.raw_mul_normVal]; exact mul_pos FC.hZr hrawr)
      (by
        have e : (W i).val cal.Z.toSet = B.normVal W i cal.Z.toSet * B.rawBankVal i :=
          (FC.C.raw_mul_normVal _ _).symm
        rw [hc, e]
        exact mul_le_mul_of_nonneg_right (FC.hbZ i) hraw.le)
      (by rw [hlam]; exact ypow_pos hk 507)
      (by rw [hlam]; exact (ypow_anti hk (Nat.zero_le _)).trans (by rw [ypow_def, pow_zero]))
      (by
        rw [hcmp.1, ← FC.C.raw_mul_normVal, ← FC.hzVal]
        have h1 : lamHW P * cal.zVal P.r_ref ≤
            (modT res.pr res.pl.debL i (res.pl.M i) + res.pl.p (res.pl.M i)) -
              (modT res.pr res.pl.debL i t + res.pl.p t) := by linarith
        nlinarith)
      (by
        have h2 := hcmp.2
        rw [le_div_iff₀ hraw] at h2
        have h3 : T i (res.pl.M i) - T i t < markThrL P * S.bVal i := hlt
        have h4 := markThrL_le FC
        rw [hc]
        have h5 : markThrL P * S.bVal i * B.rawBankVal i ≤
            lamHW P / 32 * S.bVal i * B.rawBankVal i := by
          have := FC.hbpos i
          apply mul_le_mul_of_nonneg_right _ hraw.le
          exact mul_le_mul_of_nonneg_right h4 this.le
        have h6 : (T i (res.pl.M i) - T i t) * B.rawBankVal i <
            markThrL P * S.bVal i * B.rawBankVal i := by
          have := mul_lt_mul_of_pos_right h3 hraw
          linarith
        nlinarith [lamHW_eq FC ▸ ypow_pos hk 507, FC.hbpos i])
    have hlen : (listL res.g W1 res.pr res.pl.debL res.pl.M i t).length +
        (listR res.g W1 res.pr res.pl.debL res.pl.M i t).length ≤ 4 + 2 * S.numForeground := by
      simp only [listL, listR, List.length_cons, List.length_map]
      have := hplan.deb_len i t (res.pl.M i) htne
      omega
    refine ((hspec.mono_budget (highCost_mono _ hlen)).map fun w hw => ?_)
    refine ⟨fun hne => absurd hne (Option.some_ne_none _), fun w' hw' => ?_⟩
    rw [Option.some.injEq] at hw'
    subst hw'
    obtain ⟨hrow, hx, hy, hv, hD'⟩ := hw
    refine ⟨hv, by simpa using hx, by simpa using hy, ?_⟩
    have hP : 6 * ((((listL res.g W1 res.pr res.pl.debL res.pl.M i t).length +
        (listR res.g W1 res.pr res.pl.debL res.pl.M i t).length + 1 : ℕ)) : ℝ) + 4 ≤ pList k := by
      unfold pList
      have h1 : ((((listL res.g W1 res.pr res.pl.debL res.pl.M i t).length +
          (listR res.g W1 res.pr res.pl.debL res.pl.M i t).length + 1 : ℕ)) : ℝ) ≤
          5 + 2 * S.numForeground := by exact_mod_cast (by omega : _ ≤ 5 + 2 * S.numForeground)
      have h2 : (S.numForeground : ℝ) ≤ k := by exact_mod_cast FC.m_le
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 := hD' (pList k) hP
    rw [hc] at h1
    rw [hrow]
    have hpl : 0 < pList k := by
      unfold pList
      have : (0 : ℝ) < k := by exact_mod_cast hk
      linarith
    calc markThrL P * S.bVal i / pList k ≤ lamHW P / 32 * S.bVal i / pList k := by
          apply div_le_div_of_nonneg_right _ hpl.le
          exact mul_le_mul_of_nonneg_right (markThrL_le FC) (FC.hbpos i).le
      _ = lamHW P * (S.bVal i * B.rawBankVal i) / (32 * pList k) / B.rawBankVal i := by
          field_simp
      _ ≤ w.D := h1
  · refine .pure ⟨fun _ i t hit => ?_, fun w hw => absurd hw (by simp)⟩
    push Not at h
    exact h (i, t) hit

theorem runNomPairS_spec (FC : FineCtx W B P table M S fgL fgR cal)
    (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (sp : Fin 2 → Fin 8) (hsp : ∀ a, sp a ≠ wIdx a) (hs : Fin 8) (hs0 : hs ≠ wIdx 0)
    (hs7 : hs ≠ 7)
    (dp : Fin S.numForeground × Fin k → ℝ × ℝ × ℝ × ℝ)
    (hpre : PrePost W B S fgL fgR cal (.nom dp)) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (fun pr => (∃ D hi, pr.mode = .nominated D hi) ∧ PairOK W B P table S cal FC.hk sp hs pr))
      (pairCost P S FC.hk) (runNomPairS FC.hk table M B S fgL fgR cal wv sp hs dp) := by
  classical
  obtain ⟨hp, hdp, hdeb, hrange⟩ := hpre
  have hk := FC.hk
  obtain ⟨hm, hHZ, hsites⟩ := nom_facts FC hdp hrange
  set HZ := cal.zVal P.r_ref
  set ηn := etaNom (uWin P) HZ dp
  set s₁ := (chooseSites P.G (zNom dp) ηn 1 P.d_dep).1
  set s₂ := (chooseSites P.G (zNom dp) ηn 1 P.d_dep).2
  set nArm := nArmSites s₁ s₂
  set W1 := S.specialSlots.slotAt (wIdx 0)
  have hnArm : ∀ t, nArm t ≤ 2 * S.numForeground := fun t => card_filter_le_two_m _ t
  have hu : uWin P = ypow k 504 := uWin_eq FC
  have hmη : mNom dp * ηn = uWin P * HZ := by
    unfold ηn etaNom; field_simp
  have hHZF : HZ ≤ P.F := by
    rw [show HZ = B.normVal W P.r_ref cal.Z.toSet from FC.hzVal _, ← FC.spec_ref 7]
    exact B.normVal_mono W _ FC.hZsub
  unfold runNomPairS pairCost
  refine spec_bindE (spec_okE (runShared_spec FC.C FC.hS P.d_dep nArm hnArm (hTC_of FC)))
    fun sh hsh => ?_
  set σ := lamHW P * HZ
  have hface0 : ∀ (i t : Fin k), |(fun (_ : Fin k) (t : Fin k) => (nArm t : ℝ) * (P.F + P.δ_raw)) i t -
      nArm t * P.F| ≤
      2 * S.numForeground * P.δ_raw := by
    intro i t
    have h1 : ((nArm t : ℕ) : ℝ) ≤ 2 * S.numForeground := by exact_mod_cast hnArm t
    show |(nArm t : ℝ) * (P.F + P.δ_raw) - nArm t * P.F| ≤ _
    rw [show (nArm t : ℝ) * (P.F + P.δ_raw) - nArm t * P.F = nArm t * P.δ_raw by ring,
      abs_of_nonneg (by have := P.hδ_pos; positivity)]
    exact mul_le_mul_of_nonneg_right h1 P.hδ_pos.le
  have hσ : σ ≤ mNom dp * (ηn / (1000 * (k : ℝ) ^ 2)) / k := by
    rw [← mul_div_assoc, hmη, hu]
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk
    have hl : σ = ypow k 504 * ypow k 3 * HZ := by
      show lamHW P * HZ = _
      rw [lamHW_eq FC, show (507 : ℕ) = 504 + 3 from rfl, ypow_add]
    rw [hl, div_div, le_div_iff₀ (by positivity)]
    have h3 : ypow k 3 * (1000 * (k : ℝ) ^ 2 * k) ≤ 1 := by
      rw [ypow_def]
      have : ((1000 * (k : ℝ))⁻¹) ^ 3 * (1000 * (k : ℝ) ^ 2 * k) = 1 / 1000000 := by
        field_simp; ring
      rw [this]; norm_num
    have h5 := ypow_pos hk 504
    calc ypow k 504 * ypow k 3 * HZ * (1000 * (k : ℝ) ^ 2 * k) =
        (ypow k 504 * HZ) * (ypow k 3 * (1000 * (k : ℝ) ^ 2 * k)) := by ring
      _ ≤ (ypow k 504 * HZ) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ypow k 504 * HZ := by ring
  have hnum : (k : ℝ) * ((k : ℝ) * (tZero S + (2 * S.numForeground + 1) * thr k) +
      mNom dp * (ηn / (1000 * (k : ℝ) ^ 2))) ≤ P.F / 8 := by
    have h1 := boost_fit hk FC.m_le (compList_length_le FC.hS FC.C.hbank) (uHZ := uWin P * HZ)
      (by
        rw [hu]
        have := ypow_anti hk (show 0 ≤ 504 by norm_num) (k := k)
        rw [ypow_def k 0, pow_zero] at this
        have h0 : 0 ≤ HZ := hHZ.le
        calc ypow k 504 * HZ ≤ 1 * HZ := mul_le_mul_of_nonneg_right this h0
          _ = HZ := one_mul _
          _ ≤ P.F := hHZF
          _ = ypow k 3 := FC.num.hF)
    rw [show mNom dp * (ηn / (1000 * (k : ℝ) ^ 2)) = uWin P * HZ / (1000 * (k : ℝ) ^ 2) by
      rw [← hmη]; ring]
    unfold tZero
    rw [FC.num.hF, FC.num.hδ]
    exact h1
  have hplan0 : ∀ pv pr, FixPost W B P.G S 0 (cutsOf S sh 0) (tOrdOf hk P.d_dep) P.d_dep
      (refvSh S P.d_dep nArm sh) pv →
      PrefPost W B P.G P.r_ref W1 (dTgt P.G (aN table B S (tOrdOf hk P.d_dep) P.d_dep pv
        (fun _ t => (nArm t : ℝ) * (P.F + P.δ_raw))) (fun i => wv (0, i))) pr →
      PlanOK W B P.G P.r_ref S W1 fgL fgR (fun _ t => (nArm t : ℝ) * (P.F + P.δ_raw)) P.F σ pr
        (boostPlan P.G M W1 dp s₁ s₂ ηn pr) := fun pv pr hpv hpr =>
    (boostPlan_ok FC.C hdp hdeb hsites hm hpr (fun i => dTgt_le_tZero FC hpv hface0 i)
      (tZero_nonneg FC) hσ hnum).1
  refine spec_bindE (runLay_ctxS FC hsh 0 (sp 0) (hsp 0) (fun _ t => (nArm t : ℝ) * (P.F + P.δ_raw))
    σ wv hwv (fun _ pr => boostPlan P.G M W1 dp s₁ s₂ ηn pr) hplan0) fun res0 h0 => ?_
  have hcard : ∀ t, (Finset.univ.filter (fun x => res0.pl.own x = t)).card = nArm t := by
    intro t
    rw [h0.pl_eq, boostPlan_own]
    exact card_armOwner s₁ s₂ _ _ t
  refine spec_bindE (runLay_ctxS FC hsh 1 (sp 1) (hsp 1) (faceOwn S fgL fgR res0.pl.own) 0 wv hwv
    (fun _ pr => plainPlan P.G res0.pl.own pr)
    (fun pv pr hpv hpr => plain_hplan FC hft 1 res0.pl.own hcard _ pv pr hpv hpr))
    fun res1 h1 => ?_
  have hclip0 := unclipped h0.plan h0.pref (δ := P.δ_raw) (fun i => by
      have := abs_le.mp (FC.spec_ftest (wIdx 0) i); rw [hwv]; linarith)
    (by rw [FC.num.hF, FC.num.hδ]; linarith [ypow_anti hk (show 3 ≤ 8300 by norm_num) (k := k)])
    (by rw [FC.num.hF, FC.num.hδ]; exact clip_fit hk FC.m_le)
  rw [← add_zero (highCost (lamHW P) (4 + 2 * S.numForeground))]
  refine spec_bindE (spec_okE (hiStage_specS FC hs hs0 hs7 res0 h0.pref h0.plan h0.work
    h0.work_val h0.gv hclip0 le_rfl)) fun hi hhi => spec_pureE ?_
  have hv0 := lay_validS FC hsh h0
  have hv1 := lay_validS FC hsh h1
  have hown1 : res1.pl.own = res0.pl.own := by rw [h1.pl_eq]; exact plainPlan_own _ _ _
  have hbo := boostPlan_ok FC.C hdp hdeb hsites hm h0.pref
    (fun i => dTgt_le_tZero FC h0.fix hface0 i) (tZero_nonneg FC) hσ hnum
  refine ⟨⟨_, _, rfl⟩, tOrdOf_zero hk P.d_dep, fun a => ?_, ?_⟩
  · fin_cases a
    · simpa using hv0
    · simpa using hv1
  · simp only [ModeOK, toLay, ↓reduceIte, Fin.isValue, one_ne_zero]
    refine ⟨hp, hown1.symm, h0.plan.desig_sub, ?_, fun hnone i t hit => ?_, fun w hw => ?_⟩
    · obtain ⟨hM, hD, hc⟩ := hbo.2
      rw [hD] at hc
      rw [← h0.pl_eq] at hD
      rw [hD, ← FC.m_eq]
      exact count_convert hM _ _ _ hc
    · have h := hhi.1 hnone i t hit
      have hraw := B.hRawPos i
      have hc : (W i).val S.C0.toSet = S.bVal i * B.rawBankVal i := by
        rw [FC.hS.hbVal, FC.C.raw_mul_normVal]
      rw [hc]
      unfold layObs
      have e : ∀ t', table i t' + B.rawBankVal i *
          (trueN table B S (tOrdOf hk P.d_dep) P.d_dep res0.pv fgL fgR res0.pl.own res0.gv i t' -
            table i t' / B.rawBankVal i) = B.rawBankVal i *
          trueN table B S (tOrdOf hk P.d_dep) P.d_dep res0.pv fgL fgR res0.pl.own res0.gv i t' := by
        intro t'; field_simp; ring
      rw [e, e]
      nlinarith
    · exact hhi.2 w hw

/-- **Specification of the builder with chosen spares.** -/
theorem runFineLayoutS_spec (FC : FineCtx W B P table M S fgL fgR cal) :
    RWTree.Spec W (ResOK W B P table S cal FC.hk) (fineBudget P S FC.hk)
      (runFineLayoutS FC.hk table M B S fgL fgR cal) := by
  unfold runFineLayoutS fineBudget
  refine RWTree.Spec.map (postA := PostE (ExitOK W P.G table P.m)
    (fun pr : FineStoppedPair k S => PairOK W B P table S cal FC.hk (spMode pr.mode) hiSp pr))
    ?_ fun e he => ?_
  · refine spec_bindE (fgTest_spec FC) fun _ hft => ?_
    refine spec_bindE (spec_okE (readWv_spec W B S)) fun wv hwv => ?_
    refine spec_bindE (prelude_spec FC wv hwv hft) fun pm hpm => ?_
    rcases pm with _ | w | dp
    · refine (runFixedPairS_spec FC hft wv hwv sIdx (fun a => (wIdx_ne_sIdx a).symm) hiSp .uncal
        fun lay hown => ⟨hpm, hown⟩).mono_post fun r hr => ?_
      rcases r with o | pr
      · exact hr
      · obtain ⟨hm, h⟩ := hr
        show PairOK W B P table S cal FC.hk (spMode pr.mode) hiSp pr
        rw [hm]; exact h
    · obtain ⟨hp, hv, hx, hy, hD⟩ := hpm
      refine (runFixedPairS_spec FC hft wv hwv (fun _ => 7) (fun a => by fin_cases a <;> decide)
        hiSp (.low w) fun lay hown => ⟨hp, hown, hv, hx, hy, hD⟩).mono_post fun r hr => ?_
      rcases r with o | pr
      · exact hr
      · obtain ⟨hm, h⟩ := hr
        show PairOK W B P table S cal FC.hk (spMode pr.mode) hiSp pr
        rw [hm]; exact h
    · refine (runNomPairS_spec FC hft wv hwv (fun _ => 7) (fun a => by fin_cases a <;> decide)
        hiSp (by decide) (by decide) dp hpm).mono_post fun r hr => ?_
      rcases r with o | pr
      · exact hr
      · obtain ⟨⟨D, hi, hm⟩, h⟩ := hr
        show PairOK W B P table S cal FC.hk (spMode pr.mode) hiSp pr
        rw [hm]; exact h
  · rcases e with o | pr
    · exact he
    · exact he

end HiSpare

/-! ## Part 2: Holdings assembled from atoms

A layout of the fine branch holds atoms (`LIdx`): grants, backups, parked special slots,
complement pieces and arms. The decision table wants the same cake split into fixed bases and
movable pieces. We assign every atom a position, a title's base or a piece, and read off the
physical validity and the holdings from the assignment. -/

section Atoms

variable {k : ℕ} {ι ρ : Type}

lemma slotListSet_map (f : ι → CakeSlot) (l : List ι) :
    slotListSet (l.map f) = ⋃ x ∈ l, (f x).toSet := by
  ext y; simp [slotListSet]

lemma slotsDisjoint_map {f : ι → CakeSlot}
    (hf : Pairwise fun x y => Disjoint (f x).toSet (f y).toSet) {l : List ι} (hl : l.Nodup) :
    SlotsDisjoint (l.map f) := by
  unfold SlotsDisjoint
  rw [List.pairwise_map]
  exact hl.pairwise_of_forall_ne fun x _ y _ hxy => hf hxy

lemma disj_map {f : ι → CakeSlot}
    (hf : Pairwise fun x y => Disjoint (f x).toSet (f y).toSet) {l l' : List ι}
    (h : ∀ x ∈ l, x ∉ l') :
    Disjoint (slotListSet (l.map f)) (slotListSet (l'.map f)) := by
  rw [slotListSet_map, slotListSet_map, Set.disjoint_iUnion_left]
  intro x
  rw [Set.disjoint_iUnion_left]
  intro hx
  rw [Set.disjoint_iUnion_right]
  intro y
  rw [Set.disjoint_iUnion_right]
  intro hy
  have hne : x ≠ y := fun hxy => h x hx (hxy ▸ hy)
  exact hf hne

/-- **Physical validity from an assignment of atoms.** If the atoms are pairwise disjoint and cover
`outside`, and every base and every piece lists exactly the atoms assigned to it, without
repetition, then the bases and pieces are physically valid. -/
theorem pv_of_atoms {outside : Set ℝ} (f : ι → CakeSlot)
    (hf : Pairwise fun x y => Disjoint (f x).toSet (f y).toSet)
    (hcov : (⋃ x, (f x).toSet) = outside)
    (pos : ι → Fin k ⊕ ρ) (aB : Fin k → List ι) (aP : ρ → List ι)
    (hB : ∀ t x, x ∈ aB t ↔ pos x = .inl t) (hP : ∀ p x, x ∈ aP p ↔ pos x = .inr p)
    (hBn : ∀ t, (aB t).Nodup) (hPn : ∀ p, (aP p).Nodup) :
    PiecesValid outside (fun t => (aB t).map f) (fun p => (aP p).map f) where
  base_disj t := slotsDisjoint_map hf (hBn t)
  base_cross t₁ t₂ h := disj_map hf fun x hx hx' => h (by
    have h1 := (hB t₁ x).mp hx
    have h2 := (hB t₂ x).mp hx'
    rw [h1] at h2; exact Sum.inl_injective h2)
  piece_disj p := slotsDisjoint_map hf (hPn p)
  piece_cross p₁ p₂ h := disj_map hf fun x hx hx' => h (by
    have h1 := (hP p₁ x).mp hx
    have h2 := (hP p₂ x).mp hx'
    rw [h1] at h2; exact Sum.inr_injective h2)
  base_piece t p := disj_map hf fun x hx hx' => by
    have h1 := (hB t x).mp hx
    have h2 := (hP p x).mp hx'
    rw [h1] at h2; exact Sum.inl_ne_inr h2
  cover := by
    rw [← hcov]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion, slotListSet_map]
    constructor
    · rintro (⟨t, x, hx, hy⟩ | ⟨p, x, hx, hy⟩)
      · exact ⟨x, hy⟩
      · exact ⟨x, hy⟩
    · rintro ⟨x, hy⟩
      rcases hpx : pos x with t | p
      · exact Or.inl ⟨t, x, (hB t x).mpr hpx, hy⟩
      · exact Or.inr ⟨p, x, (hP p x).mpr hpx, hy⟩

/-- The holding of a title under an assignment of atoms: the atoms whose owner is the title. -/
theorem hold_of_atoms [Fintype ρ] (f : ι → CakeSlot) (pos : ι → Fin k ⊕ ρ) (aB : Fin k → List ι)
    (aP : ρ → List ι) (hB : ∀ t x, x ∈ aB t ↔ pos x = .inl t)
    (hP : ∀ p x, x ∈ aP p ↔ pos x = .inr p) (own : ρ → Fin k) (t : Fin k) :
    slotListSet (ownedHold (fun t => (aB t).map f) (fun p => (aP p).map f) own t) =
      ⋃ x ∈ {x | Sum.elim id own (pos x) = t}, (f x).toSet := by
  rw [slotListSet_ownedHold]
  ext y
  simp only [slotListSet_map, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨x, hx, hy⟩ | ⟨p, hp, x, hx, hy⟩)
    · refine ⟨x, ?_, hy⟩
      rw [(hB t x).mp hx]; rfl
    · refine ⟨x, ?_, hy⟩
      rw [(hP p x).mp hx]; exact hp
  · rintro ⟨x, hx, hy⟩
    rcases hpx : pos x with t' | p
    · rw [hpx] at hx
      simp only [Sum.elim_inl, id_eq] at hx
      subst hx
      exact Or.inl ⟨x, (hB _ x).mpr hpx, hy⟩
    · rw [hpx] at hx
      simp only [Sum.elim_inr] at hx
      exact Or.inr ⟨p, hx, x, (hP p x).mpr hpx, hy⟩

/-- The holding of a layout of the fine branch: the atoms owned by the title. -/
theorem layHold_set {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (a : Fin 2)
    (c : Cuts k) (tOrd : Fin k ≃ Fin k) (d : Fin k) (own : Fin S.numForeground × Bool → Fin k)
    (t : Fin k) :
    slotListSet (layHold S a c tOrd d own t) =
      ⋃ x ∈ {x | lOwner S tOrd d own x = t}, (lSlot S a c x).toSet := by
  unfold layHold
  rw [slotListSet_ownedHold]
  ext y
  simp only [slotListSet_nil, Set.empty_union, Set.mem_iUnion, slotListSet_singleton,
    Set.mem_ofPred_eq]

end Atoms

/-! ## Part 3: Signed pairs on the exchange hosts

Every row brings one signed pair to the decision table. A pair found in layout `a` lies on the
working slot `W_a` and a second host, and the other layout keeps both whole at the depot. -/

section Pairs

variable {k : ℕ}

/-- A signed pair found in layout `src`: `X` on the working slot of `src`, `Y` on its second host,
and the discrepancy `D` it certifies. -/
structure HPair (k : ℕ) where
  src : Fin 2
  X : CakeSlot
  Y : CakeSlot
  D : ℝ

/-- Validity of a signed pair of row `i`, for the hosts `Wsl a` and `Ysl a` of layout `a`. -/
def HPair.OK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (r : Fin k)
    (Wsl Ysl : Fin 2 → CakeSlot) (i : Fin k) (h : HPair k) : Prop :=
  h.X.toSet ⊆ (Wsl h.src).toSet ∧ h.Y.toSet ⊆ (Ysl h.src).toSet ∧
    (W r).val h.X.toSet = (W r).val h.Y.toSet ∧ 0 ≤ h.D ∧
    h.D * B.rawBankVal i ≤ 2 * |(W i).val h.Y.toSet - (W i).val h.X.toSet|

/-- The pair with the larger discrepancy. -/
noncomputable def best (c₀ c₁ : HPair k) : HPair k := if c₁.D ≤ c₀.D then c₀ else c₁

lemma best_ge_left (c₀ c₁ : HPair k) : c₀.D ≤ (best c₀ c₁).D := by
  unfold best; split_ifs with h
  · exact le_rfl
  · push Not at h; exact h.le

lemma best_ge_right (c₀ c₁ : HPair k) : c₁.D ≤ (best c₀ c₁).D := by
  unfold best; split_ifs with h
  · exact h
  · exact le_rfl

lemma best_ok {p : HPair k → Prop} {c₀ c₁ : HPair k} (h₀ : p c₀) (h₁ : p c₁) : p (best c₀ c₁) := by
  unfold best; split_ifs
  · exact h₀
  · exact h₁

/-- The pair of a row with the largest discrepancy among the witnesses of the two layouts and the
optional extra witness. -/
noncomputable def pick (c₀ c₁ : HPair k) : Option (HPair k) → HPair k
  | none => best c₀ c₁
  | some s => best (best c₀ c₁) s

lemma pick_ge₀ (c₀ c₁ : HPair k) (s : Option (HPair k)) : c₀.D ≤ (pick c₀ c₁ s).D := by
  rcases s with _ | s
  · exact best_ge_left _ _
  · exact (best_ge_left c₀ c₁).trans (best_ge_left _ _)

lemma pick_ge₁ (c₀ c₁ : HPair k) (s : Option (HPair k)) : c₁.D ≤ (pick c₀ c₁ s).D := by
  rcases s with _ | s
  · exact best_ge_right _ _
  · exact (best_ge_right c₀ c₁).trans (best_ge_left _ _)

lemma pick_geS (c₀ c₁ s : HPair k) : s.D ≤ (pick c₀ c₁ (some s)).D := best_ge_right _ _

lemma pick_ok {p : HPair k → Prop} {c₀ c₁ : HPair k} {s : Option (HPair k)} (h₀ : p c₀)
    (h₁ : p c₁) (hs : ∀ x, s = some x → p x) : p (pick c₀ c₁ s) := by
  rcases s with _ | s
  · exact best_ok h₀ h₁
  · exact best_ok (best_ok h₀ h₁) (hs s rfl)

/-- The pair of a layout witness. -/
def witPair (a : Fin 2) (w : Wit k) : HPair k := ⟨a, w.X, w.Y, w.D⟩

lemma witPair_ok {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {r : Fin k}
    {Wsl Ysl : Fin 2 → CakeSlot} {a : Fin 2} {w : Wit k} (hv : w.Valid W B r)
    (hx : w.hostX = Wsl a) (hy : w.hostY = Ysl a) (hpos : ∀ i, 0 < B.rawBankVal i)
    (hnorm : ∀ i S, B.normVal W i S * B.rawBankVal i = (W i).val S) :
    (witPair a w).OK W B r Wsl Ysl w.row := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hv
  refine ⟨hx ▸ h1, hy ▸ h2, ?_, ?_, ?_⟩
  · show (W r).val w.X.toSet = (W r).val w.Y.toSet
    rw [← hnorm, ← hnorm, h4]
  · show 0 ≤ w.D
    rw [h5]; exact abs_nonneg _
  · show w.D * B.rawBankVal w.row ≤ 2 * |(W w.row).val w.Y.toSet - (W w.row).val w.X.toSet|
    rw [h5, ← hnorm, ← hnorm, ← sub_mul, abs_mul, abs_of_pos (hpos _), abs_sub_comm]
    have := abs_nonneg (B.normVal W w.row w.Y.toSet - B.normVal W w.row w.X.toSet)
    have := hpos w.row
    nlinarith

/-- The extra witness of row `i`, if the given one belongs to row `i`. -/
def extraFor (spc : Option (Fin k × HPair k)) (i : Fin k) : Option (HPair k) :=
  match spc with
  | some (j, h) => if j = i then some h else none
  | none => none

lemma extraFor_some {spc : Option (Fin k × HPair k)} {i : Fin k} {x : HPair k}
    (h : extraFor spc i = some x) : spc = some (i, x) := by
  rcases spc with _ | ⟨j, h'⟩
  · simp [extraFor] at h
  · simp only [extraFor] at h
    split_ifs at h with hj
    subst hj; rw [Option.some.injEq] at h; rw [h]

end Pairs

/-! ### Moving a high-window witness onto an exchange host

After a passed calibration both layouts keep the calibration host whole, and the second host of
every pair is the calibration host. The high-window test separates its pair onto two of `W₂`, `W₁`
and the calibration host. A pair on `W₁` and `W₂` is compared with a prefix of the calibration host
of the same reference value, which keeps at least half of its discrepancy on one of the two new
pairs (two readings, a cut and three readings). -/

section Move

variable {k : ℕ}

open Classical in
/-- The layout whose working slot is `h` (`W₁` or `W₂`). -/
noncomputable def srcOf (S0 h : CakeSlot) : Fin 2 := if h = S0 then 0 else 1

open Classical in
/-- Put the high-window witness `w` on a working slot and the calibration host `S7`. -/
noncomputable def moveHi (B : EntranceBank k (Fin k)) (r : Fin k) (S0 S7 : CakeSlot) (w : Wit k) :
    RWTree k (HPair k) :=
  if w.hostY = S7 then .pure ⟨srcOf S0 w.hostX, w.X, w.Y, w.D⟩
  else if w.hostX = S7 then .pure ⟨srcOf S0 w.hostY, w.Y, w.X, w.D⟩
  else
    (RWTree.askEval r w.X.leftEnd w.X.rightEnd).bind fun ρ =>
    (RWTree.askCut r S7.leftEnd ρ).bind fun b =>
    (B.evalNormSlot w.row w.X).bind fun x =>
    (B.evalNormSlot w.row w.Y).bind fun y =>
    (B.evalNormSlot w.row (S7.prefixAt b)).map fun u =>
      if |y - u| ≤ |x - u| then ⟨srcOf S0 w.hostX, w.X, S7.prefixAt b, |x - u|⟩
      else ⟨srcOf S0 w.hostY, w.Y, S7.prefixAt b, |y - u|⟩

lemma ne_of_disj_pos {v : CakeValuation} {A B : CakeSlot} (hd : Disjoint A.toSet B.toSet)
    (hB : 0 < v.val B.toSet) : A ≠ B := by
  intro h
  rw [h, disjoint_self] at hd
  rw [hd, Set.bot_eq_empty, v.val_empty] at hB
  exact lt_irrefl _ hB

lemma srcOf_host {S0 S1 h : CakeSlot} (hS : S1 ≠ S0) (hh : h = S1 ∨ h = S0) :
    (if srcOf S0 h = 0 then S0 else S1) = h := by
  unfold srcOf
  rcases hh with rfl | rfl
  · rw [ite_eq_right (fun e => hS e)]; simp
  · simp

/-- **Specification of the move.** The result is a pair on `W_{src}` and the calibration host with
equal reference value, certifying at least half of the witness's discrepancy. -/
theorem moveHi_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {r : Fin k}
    (hnorm : ∀ i S, B.normVal W i S * B.rawBankVal i = (W i).val S)
    (hpos : ∀ i, 0 < B.rawBankVal i)
    {S0 S1 S7 : CakeSlot} (h01 : Disjoint S0.toSet S1.toSet)
    (hr0 : (W r).val S0.toSet = (W r).val S7.toSet) (hr1 : (W r).val S1.toSet = (W r).val S7.toSet)
    (hr7 : 0 < (W r).val S7.toSet)
    (w : Wit k) (hv : w.Valid W B r) (hx : w.hostX ∈ [S1, S0, S7]) (hy : w.hostY ∈ [S1, S0, S7]) :
    RWTree.Spec W (fun hp : HPair k =>
        hp.OK W B r (fun a => if a = 0 then S0 else S1) (fun _ => S7) w.row ∧ w.D ≤ 2 * hp.D)
      5 (moveHi B r S0 S7 w) := by
  classical
  obtain ⟨hX, hY, hXY, hrXY, hD⟩ := hv
  have hrawXY : (W r).val w.X.toSet = (W r).val w.Y.toSet := by rw [← hnorm, ← hnorm, hrXY]
  have hS10 : S1 ≠ S0 := ne_of_disj_pos h01.symm (v := W r) (by rw [hr0]; exact hr7)
  have hDnn : 0 ≤ w.D := by rw [hD]; exact abs_nonneg _
  have hDraw : w.D * B.rawBankVal w.row = |(W w.row).val w.X.toSet - (W w.row).val w.Y.toSet| := by
    rw [hD, ← hnorm, ← hnorm, ← sub_mul, abs_mul, abs_of_pos (hpos _)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  unfold moveHi
  split_ifs with h7y h7x
  · -- the second host is the calibration host
    have hxne : w.hostX ≠ S7 := by
      intro e; rw [e, h7y] at hXY
      exact ne_of_disj_pos hXY (v := W r) hr7 rfl
    have hx' : w.hostX = S1 ∨ w.hostX = S0 := by tauto
    refine .pure ⟨⟨?_, ?_, hrawXY, hDnn, ?_⟩, by linarith⟩
    · show w.X.toSet ⊆ (if srcOf S0 w.hostX = 0 then S0 else S1).toSet
      rw [srcOf_host hS10 hx']; exact hX
    · show w.Y.toSet ⊆ S7.toSet
      rw [← h7y]; exact hY
    · show w.D * B.rawBankVal w.row ≤ 2 * |(W w.row).val w.Y.toSet - (W w.row).val w.X.toSet|
      rw [hDraw, abs_sub_comm]
      linarith [abs_nonneg ((W w.row).val w.Y.toSet - (W w.row).val w.X.toSet)]
  · -- the first host is the calibration host
    have hy' : w.hostY = S1 ∨ w.hostY = S0 := by tauto
    refine .pure ⟨⟨?_, ?_, hrawXY.symm, hDnn, ?_⟩, by linarith⟩
    · show w.Y.toSet ⊆ (if srcOf S0 w.hostY = 0 then S0 else S1).toSet
      rw [srcOf_host hS10 hy']; exact hY
    · show w.X.toSet ⊆ S7.toSet
      rw [← h7x]; exact hX
    · show w.D * B.rawBankVal w.row ≤ 2 * |(W w.row).val w.X.toSet - (W w.row).val w.Y.toSet|
      rw [hDraw]
      linarith [abs_nonneg ((W w.row).val w.X.toSet - (W w.row).val w.Y.toSet)]
  · -- both hosts are working slots: compare with a prefix of the calibration host
    have hx' : w.hostX = S1 ∨ w.hostX = S0 := by tauto
    have hy' : w.hostY = S1 ∨ w.hostY = S0 := by tauto
    have hXr : (W r).val w.X.toSet ≤ (W r).val S7.toSet := by
      have : (W r).val w.X.toSet ≤ (W r).val w.hostX.toSet := (W r).val_mono hX
      rcases hx' with e | e <;> rw [e] at this <;> linarith
    have hS7I : (W r).val S7.toSet ≤ (W r).val (Set.Icc S7.leftEnd 1) :=
      OracleLastF5Audit.val_Icc_le_of_sub (W r) S7
    refine (OracleLastF5Audit.askEval_slot_spec W r w.X).bind (q₂ := 4) fun ρ hρ => ?_
    refine (RWTree.Spec.askCut (V := W) r S7.hLeft (S7.hLe.trans S7.hRight)
      (by rw [hρ]; exact (W r).val_nonneg _) (by rw [hρ]; linarith)).bind (q₂ := 3)
      fun b hb => ?_
    obtain ⟨hb0, -, hbv⟩ := hb
    have hU : (W r).val (S7.prefixAt b).toSet = ρ :=
      OracleLastF5Audit.val_prefixAt_of_cut (W r) S7 hb0 hbv (by rw [hρ]; exact hXr)
    refine (B.spec_evalNormSlot W w.row w.X).bind (q₂ := 2) fun x hxv => ?_
    refine (B.spec_evalNormSlot W w.row w.Y).bind (q₂ := 1) fun y hyv => ?_
    refine (B.spec_evalNormSlot W w.row (S7.prefixAt b)).map fun u huv => ?_
    have hraw := hpos w.row
    have hdx : |x - u| * B.rawBankVal w.row =
        |(W w.row).val (S7.prefixAt b).toSet - (W w.row).val w.X.toSet| := by
      rw [hxv, huv, ← hnorm, ← hnorm, ← sub_mul, abs_mul, abs_of_pos hraw, abs_sub_comm]
    have hdy : |y - u| * B.rawBankVal w.row =
        |(W w.row).val (S7.prefixAt b).toSet - (W w.row).val w.Y.toSet| := by
      rw [hyv, huv, ← hnorm, ← hnorm, ← sub_mul, abs_mul, abs_of_pos hraw, abs_sub_comm]
    have htri : w.D ≤ |x - u| + |y - u| := by
      rw [hD, ← hxv, ← hyv]
      calc |x - y| = |(x - u) - (y - u)| := by ring_nf
        _ ≤ |x - u| + |y - u| := abs_sub _ _
    split_ifs with hcmp
    · refine ⟨⟨?_, S7.prefixAt_subset b, by rw [hU, hρ], abs_nonneg _, ?_⟩, by linarith⟩
      · show w.X.toSet ⊆ (if srcOf S0 w.hostX = 0 then S0 else S1).toSet
        rw [srcOf_host hS10 hx']; exact hX
      · show |x - u| * B.rawBankVal w.row ≤
          2 * |(W w.row).val (S7.prefixAt b).toSet - (W w.row).val w.X.toSet|
        rw [hdx]
        linarith [abs_nonneg ((W w.row).val (S7.prefixAt b).toSet - (W w.row).val w.X.toSet)]
    · push Not at hcmp
      refine ⟨⟨?_, S7.prefixAt_subset b, by rw [hU, hρ, hrawXY], abs_nonneg _, ?_⟩, by linarith⟩
      · show w.Y.toSet ⊆ (if srcOf S0 w.hostY = 0 then S0 else S1).toSet
        rw [srcOf_host hS10 hy']; exact hY
      · show |y - u| * B.rawBankVal w.row ≤
          2 * |(W w.row).val (S7.prefixAt b).toSet - (W w.row).val w.Y.toSet|
        rw [hdy]
        linarith [abs_nonneg ((W w.row).val (S7.prefixAt b).toSet - (W w.row).val w.Y.toSet)]

end Move

/-! ## Part 4: The input of the decision table

Layout `a` of the fine branch keeps six special slots whole at the depot. Five of them become the
movable pieces of the decision table: the anchor host, the calibration host (or, after a passed
calibration, the spare `W₁`-comparison slot `spare₁`), the other layout's shell, and the two hosts
of the pairs found in the other layout: its working slot and its comparison spare. -/

section Config

/-- The comparison spares: `spare_a` after a failed calibration, the calibration host otherwise. -/
def spC (pass : Bool) : Fin 2 → Fin 8 := if pass then fun _ => 7 else sIdx

/-- The slot playing the calibration host in the decision table. -/
def cHC (pass : Bool) : Fin 8 := if pass then 2 else 7

/-- The special slot of each movable piece of layout `a` (none for the two empty arms). -/
def pIdx (pass : Bool) (a : Fin 2) : Fin 7 → Option (Fin 8) :=
  ![some 6, some (cHC pass), some (tIdx (oth a)), some (wIdx (oth a)), none,
    some (spC pass (oth a)), none]

/-- The movable piece holding a parked special slot. -/
def pieceOf (pass : Bool) (a : Fin 2) (J : Fin 8) : Option (Fin 7) :=
  if J = 6 then some 0 else if J = cHC pass then some 1 else if J = tIdx (oth a) then some 2
  else if J = wIdx (oth a) then some 3 else if J = spC pass (oth a) then some 5 else none

/-- The parking position of a special slot. -/
def unpark (a : Fin 2) (J : Fin 8) : Fin 6 :=
  if a = 0 then ![0, 0, 1, 2, 0, 3, 4, 5] J else ![0, 0, 1, 2, 3, 0, 4, 5] J

lemma pieceOf_iff (pass : Bool) (a : Fin 2) (j : Fin 6) (p : Fin 7) :
    pieceOf pass a (parkIdx a j) = some p ↔ pIdx pass a p = some (parkIdx a j) := by
  revert pass a j p; decide

lemma pIdx_parked (pass : Bool) (a : Fin 2) (p : Fin 7) (J : Fin 8) (h : pIdx pass a p = some J) :
    parkIdx a (unpark a J) = J := by
  revert pass a p J; decide

lemma unpark_parkIdx (a : Fin 2) (j : Fin 6) : unpark a (parkIdx a j) = j := by
  revert a j; decide

lemma spC_ne (pass : Bool) (a : Fin 2) : spC pass a ≠ wIdx a := by
  revert pass a; decide

lemma spC_false : spC false = sIdx := rfl

lemma spC_true (a : Fin 2) : spC true a = 7 := rfl

end Config

section Build

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- Whether a mode comes from a passed calibration. -/
def passOf : FineMode k → Bool
  | .uncal => false
  | _ => true

lemma spMode_eq (m : FineMode k) : spMode m = spC (passOf m) := by
  cases m <;> rfl

/-- Whether an atom is a shell grant. -/
def isShellAtom (S : PreparedStock P) : LIdx S → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))

/-- The position of an atom of layout `a` in the decision table: the base of a title or a
movable piece. -/
def posA (S : PreparedStock P) (pass : Bool) (a : Fin 2) (tOrd : Fin k ≃ Fin k) (d : Fin k)
    (own : Fin S.numForeground × Bool → Fin k) : LIdx S → Fin k ⊕ Px k :=
  Sum.elim (fun t => .inl t) (Sum.elim (fun s => .inl (tOrd s)) (Sum.elim (fun t => .inl t)
    (Sum.elim (fun jb => .inr (.inl jb)) (Sum.elim (fun j =>
      match pieceOf pass a (parkIdx a j) with
      | some p => .inr (.inr p)
      | none => .inl d)
      (Sum.elim (fun _ => .inl d) (fun x => .inl (own x)))))))

/-- The base atoms of a title other than its shell grant. -/
noncomputable def coreAtoms (S : PreparedStock P) (pass : Bool) (a : Fin 2) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (t : Fin k) : List (LIdx S) :=
  (Finset.univ.filter fun x => posA S pass a tOrd d own x = .inl t ∧ isShellAtom S x = false).toList

/-- The base atoms of a title: the core and the shell grant at its position. -/
noncomputable def baseAtoms (S : PreparedStock P) (pass : Bool) (a : Fin 2) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (t : Fin k) : List (LIdx S) :=
  coreAtoms S pass a tOrd d own t ++ [.inr (.inl (tOrd.symm t))]

/-- The atoms of a movable piece. -/
def pieceAtoms (S : PreparedStock P) (pass : Bool) (a : Fin 2) : Px k → List (LIdx S)
  | .inl jb => [.inr (.inr (.inr (.inl jb)))]
  | .inr p => match pIdx pass a p with
    | some J => [.inr (.inr (.inr (.inr (.inl (unpark a J)))))]
    | none => []

lemma mem_baseAtoms {S : PreparedStock P} {pass : Bool} {a : Fin 2} {tOrd : Fin k ≃ Fin k}
    {d : Fin k} {own : Fin S.numForeground × Bool → Fin k} (t : Fin k) (x : LIdx S) :
    x ∈ baseAtoms S pass a tOrd d own t ↔ posA S pass a tOrd d own x = .inl t := by
  unfold baseAtoms coreAtoms
  simp only [List.mem_append, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_singleton]
  constructor
  · rintro (⟨h, -⟩ | rfl)
    · exact h
    · simp [posA]
  · intro h
    by_cases hs : isShellAtom S x = false
    · exact Or.inl ⟨h, hs⟩
    · right
      rcases x with t' | s | x
      · simp [isShellAtom] at hs
      · simp only [posA, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq] at h
        rw [← h]; simp
      · simp [isShellAtom] at hs

lemma baseAtoms_nodup (S : PreparedStock P) (pass : Bool) (a : Fin 2) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (t : Fin k) :
    (baseAtoms S pass a tOrd d own t).Nodup := by
  unfold baseAtoms
  refine List.Nodup.append (Finset.nodup_toList _) (List.nodup_singleton _) ?_
  intro x hx hy
  rw [List.mem_singleton] at hy
  subst hy
  unfold coreAtoms at hx
  rw [Finset.mem_toList, Finset.mem_filter] at hx
  simp [isShellAtom] at hx

lemma mem_pieceAtoms {S : PreparedStock P} {pass : Bool} {a : Fin 2} {tOrd : Fin k ≃ Fin k}
    {d : Fin k} {own : Fin S.numForeground × Bool → Fin k} (p : Px k) (x : LIdx S) :
    x ∈ pieceAtoms S pass a p ↔ posA S pass a tOrd d own x = .inr p := by
  rcases p with jb | p
  · simp only [pieceAtoms, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro h
      rcases x with t | s | t | jb' | j | j | x <;>
        simp_all [posA]
      split at h <;> simp_all
  · simp only [pieceAtoms]
    constructor
    · intro hx
      split at hx
      · rename_i J hJ
        rw [List.mem_singleton] at hx
        subst hx
        have hp := pIdx_parked pass a p J hJ
        have : pieceOf pass a (parkIdx a (unpark a J)) = some p := by
          rw [pieceOf_iff, hp]; exact hJ
        simp only [posA, Sum.elim_inr, Sum.elim_inl, this]
      · simp at hx
    · intro h
      rcases x with t | s | t | jb' | j | j | x <;> simp [posA] at h
      split at h
      · rename_i p' hp'
        rw [Sum.inr.injEq, Sum.inr.injEq] at h
        subst h
        have hJ := (pieceOf_iff pass a j p').mp hp'
        rw [hJ]
        simp only [List.mem_singleton, unpark_parkIdx]
      · exact absurd h (by simp)

lemma pieceAtoms_nodup (S : PreparedStock P) (pass : Bool) (a : Fin 2) (p : Px k) :
    (pieceAtoms S pass a p).Nodup := by
  rcases p with jb | p
  · exact List.nodup_singleton _
  · simp only [pieceAtoms]
    split
    · exact List.nodup_singleton _
    · exact List.nodup_nil

lemma owner_posA (S : PreparedStock P) (pass : Bool) (a : Fin 2) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (x : LIdx S) :
    Sum.elim id (fun p : Px k => match p with | .inl tb => tb.1 | .inr _ => d)
      (posA S pass a tOrd d own x) = lOwner S tOrd d own x := by
  rcases x with t | s | t | jb | j | j | x
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [posA, lOwner, Sum.elim_inr, Sum.elim_inl]
    split <;> rfl
  · rfl
  · rfl

end Build

section Inp

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

open Classical in
/-- A row failing the calibration, read off the recorded values (the reference buyer if none). -/
noncomputable def calFailOf (S : PreparedStock P) (cal : CalibrationPrefixResult (Fin k))
    (dflt : Fin k) : Fin k :=
  if h : ∃ i, 2 * S.bVal i < cal.zVal i then h.choose else dflt

/-- **The input of the decision table** built from a stopped pair of the fine branch and one
signed pair per row. -/
noncomputable def mkInp (hk : 1 ≤ k) (S : PreparedStock P) (cal : CalibrationPrefixResult (Fin k))
    (pr : FineStoppedPair k S)
    (h : ∀ b, IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx b)) (pr.lay b).cuts.shellG)
    (sel : Fin k → HPair k) : StoppedTwoLayouts k where
  mode := .fineMode
  hk1 := hk
  rRef := P.r_ref
  d := P.d_dep
  ord := pr.tOrd
  C0 := S.C0
  R_res := [S.C0]
  calPassed := cal.passed
  Z := cal.Z
  calAtt := cal.attainer
  calFail := calFailOf S cal P.r_ref
  anchorHost := S.specialSlots.slotAt 6
  calHost := S.specialSlots.slotAt (cHC (passOf pr.mode))
  shell b := S.specialSlots.slotAt (tIdx b)
  sh b := (pr.lay b).cuts.shellG
  hPart := h
  ex1 a := S.specialSlots.slotAt (wIdx (oth a))
  ex2 a := S.specialSlots.slotAt (spC (passOf pr.mode) (oth a))
  bk := S.homeBackup
  core a t := (coreAtoms S (passOf pr.mode) a pr.tOrd P.d_dep (pr.lay a).own t).map
    (lSlot S a (pr.lay a).cuts)
  M a := (pr.lay a).M
  tbl a := (pr.lay a).obs
  D i := (sel i).D
  src i := (sel i).src
  X i := (sel i).X
  Y i := (sel i).Y

variable {hk : 1 ≤ k} {S : PreparedStock P} {cal : CalibrationPrefixResult (Fin k)}
  {pr : FineStoppedPair k S}
  {h : ∀ b, IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx b)) (pr.lay b).cuts.shellG}
  {sel : Fin k → HPair k}

lemma inp_base (a : Fin 2) :
    (mkInp hk S cal pr h sel).base a = fun t =>
      (baseAtoms S (passOf pr.mode) a pr.tOrd P.d_dep (pr.lay a).own t).map
        (lSlot S a (pr.lay a).cuts) := by
  funext t
  simp only [StoppedTwoLayouts.base, mkInp, baseAtoms, List.map_append, List.map_cons,
    List.map_nil]
  rfl

lemma inp_piece (a : Fin 2) :
    (mkInp hk S cal pr h sel).piece a = fun p =>
      (pieceAtoms S (passOf pr.mode) a p).map (lSlot S a (pr.lay a).cuts) := by
  funext p
  rcases p with jb | p
  · rfl
  · have e1 : (mkInp hk S cal pr h sel).piece a (.inr p) =
        (pIdx (passOf pr.mode) a p).toList.map S.specialSlots.slotAt := by
      fin_cases p <;> rfl
    rw [e1]
    simp only [pieceAtoms]
    split
    · rename_i J hJ
      simp only [hJ, Option.toList_some, List.map_cons, List.map_nil, lSlot, Sum.elim_inr,
        Sum.elim_inl, pIdx_parked _ a p J hJ]
    · rename_i hJ
      simp [hJ]

lemma inp_outside : (mkInp hk S cal pr h sel).outside = Set.Ioc 0 1 \ S.C0.toSet := by
  simp only [StoppedTwoLayouts.outside, mkInp, slotListSet_singleton]

lemma owner_posA' (pass : Bool) (a : Fin 2) (d : Fin k) (own : Fin S.numForeground × Bool → Fin k)
    (own0 : Px k → Fin k) (h0 : ∀ tb, own0 (.inl tb) = tb.1) (h1 : ∀ j, own0 (.inr j) = d)
    (x : LIdx S) : Sum.elim id own0 (posA S pass a pr.tOrd d own x) = lOwner S pr.tOrd d own x := by
  rcases x with t | s | t | jb | j | j | x
  · rfl
  · rfl
  · rfl
  · exact h0 jb
  · simp only [posA, lOwner, Sum.elim_inr, Sum.elim_inl]
    split
    · exact h1 _
    · rfl
  · rfl
  · rfl

theorem inp_hold_set (a : Fin 2) (t : Fin k) :
    slotListSet ((mkInp hk S cal pr h sel).hold a t) =
      slotListSet (layHold S a (pr.lay a).cuts pr.tOrd P.d_dep (pr.lay a).own t) := by
  unfold StoppedTwoLayouts.hold
  rw [inp_base, inp_piece, hold_of_atoms (lSlot S a (pr.lay a).cuts)
    (posA S (passOf pr.mode) a pr.tOrd P.d_dep (pr.lay a).own) _ _
    (fun t x => mem_baseAtoms t x) (fun p x => mem_pieceAtoms p x), layHold_set]
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨x, ?_, hy⟩
    rw [← owner_posA' (passOf pr.mode) a P.d_dep (pr.lay a).own (mkInp hk S cal pr h sel).own0
      (fun _ => rfl) (fun _ => rfl)]
    exact hx
  · rintro ⟨x, hx, hy⟩
    refine ⟨x, ?_, hy⟩
    rw [owner_posA' (passOf pr.mode) a P.d_dep (pr.lay a).own (mkInp hk S cal pr h sel).own0
      (fun _ => rfl) (fun _ => rfl)]
    exact hx

theorem inp_phys {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot)
    (hc : ∀ a, CutsOK S a (pr.lay a).cuts) (a : Fin 2) :
    PiecesValid (mkInp hk S cal pr h sel).outside ((mkInp hk S cal pr h sel).base a)
      ((mkInp hk S cal pr h sel).piece a) := by
  rw [inp_base, inp_piece, inp_outside]
  exact pv_of_atoms (lSlot S a (pr.lay a).cuts) (lSlot_disj hS hbank (hc a))
    (lSlot_cover hS hbank (hc a)) (posA S (passOf pr.mode) a pr.tOrd P.d_dep (pr.lay a).own) _ _
    (fun t x => mem_baseAtoms t x) (fun p x => mem_pieceAtoms p x)
    (baseAtoms_nodup S _ a pr.tOrd P.d_dep _) (pieceAtoms_nodup S _ a)

lemma inp_whole (S' : CakeSlot) (hS' : S' ∈ (mkInp hk S cal pr h sel).wholeSlots) :
    ∃ J, S' = S.specialSlots.slotAt J := by
  simp only [StoppedTwoLayouts.wholeSlots, mkInp, List.mem_cons, List.not_mem_nil, or_false] at hS'
  rcases hS' with e | e | e | e | e | e | e <;> exact ⟨_, e⟩

end Inp

/-- `(1000 k)^{-4} · 100 k ≤ 1`. -/
lemma ypow4_pList_le {k : ℕ} (hk : 1 ≤ k) : ypow k 4 * pList k ≤ 1 := by
  have h1 : ypow k 4 ≤ ypow k 1 := ypow_anti hk (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : ypow k 1 * pList k = 1 / 10 := by
    rw [ypow_one]; unfold pList; field_simp; ring
  have h3 : 0 ≤ pList k := by unfold pList; positivity
  nlinarith

section InpValid

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

lemma fineMode_e0 (k : ℕ) : AuditMode.fineMode.e0 k = ypow k 1411 := by
  unfold AuditMode.e0 AuditMode.kExp; rfl

/-- **The input is valid.** -/
theorem mkInp_valid (FC : FineCtx W B P table M S fgL fgR cal) (hη : P.η = ypow k 1411)
    (hd : ∀ l, P.G.titleDeg P.d_dep ≤ P.G.titleDeg l)
    (hatt : B.normVal W cal.attainer cal.Z.toSet = S.bVal cal.attainer)
    (hfail : cal.passed = false → ∃ w, 2 * S.bVal w < B.normVal W w cal.Z.toSet)
    {pr : FineStoppedPair k S} (hpr : PairOK W B P table S cal FC.hk (spMode pr.mode) hiSp pr)
    (h : ∀ b, IsConsecutiveShellPartition FC.hk (S.specialSlots.slotAt (tIdx b))
      (pr.lay b).cuts.shellG)
    {sel : Fin k → HPair k}
    (hsel : ∀ i, (sel i).OK W B P.r_ref (fun a => S.specialSlots.slotAt (wIdx a))
      (fun a => S.specialSlots.slotAt (spC (passOf pr.mode) a)) i)
    (hsel₀ : ∀ i, ((pr.lay 0).wit i).D ≤ (sel i).D)
    (hsel₁ : ∀ i, ((pr.lay 1).wit i).D ≤ (sel i).D) :
    (mkInp FC.hk S cal pr h sel).Valid W B P.G table := by
  obtain ⟨hord, hlay, hmode⟩ := hpr
  have hk := FC.hk
  have hraw : ∀ i, 0 < B.rawBankVal i := B.hRawPos
  have hnv : ∀ i S', B.normVal W i S' * B.rawBankVal i = (W i).val S' := fun i S' =>
    FC.C.raw_mul_normVal i S'
  have hc0 : ∀ i, (W i).val S.C0.toSet = S.bVal i * B.rawBankVal i := fun i => by
    rw [FC.hS.hbVal, hnv]
  refine
    { hk2 := FC.num.hk2
      hd := hd
      hord := hord
      hres := Or.inl rfl
      phys := inp_phys FC.hS FC.C.hbank (fun a => (hlay a).cuts)
      tbl_eq := fun a i t hit => ?_
      M_perf := fun a => (hlay a).matching
      short := fun a i => ?_
      D_nn := fun i => (hsel i).2.2.2.1
      pairX := fun i => ?_
      pairY := fun i => ?_
      pairRef := fun i => (hsel i).2.2.1
      pairD := fun i => (hsel i).2.2.2.2
      anchorF := fun i => ?_
      shellRef := fun a s => ?_
      inter := fun t b i hi S' hS' => ?_
      cal := fun hcal => ?_ }
  · show (pr.lay a).obs i t = _
    rw [(hlay a).obs i t hit, (hlay a).hold_eq, inp_hold_set]
  · have hcong : P.G.rowShortfall (fun i t => table i t +
        (W i).val (slotListSet ((mkInp FC.hk S cal pr h sel).hold a t)))
        ((mkInp FC.hk S cal pr h sel).M a) i =
        P.G.rowShortfall (fun i' t => table i' t + (pr.lay a).obs i' t) (pr.lay a).M i := by
      refine OracleLastF5Audit.rowShortfall_congr_edges _ i (fun l hl => ?_) ((hlay a).matching i)
      show table i l + (W i).val (slotListSet ((mkInp FC.hk S cal pr h sel).hold a l)) =
        table i l + (pr.lay a).obs i l
      rw [(hlay a).obs i l hl, (hlay a).hold_eq, inp_hold_set]
    rw [hcong]
    have hs := (hlay a).short i
    have hD : ((pr.lay a).wit i).D ≤ (sel i).D := by
      fin_cases a
      · exact hsel₀ i
      · exact hsel₁ i
    have hDw : 0 ≤ ((pr.lay a).wit i).D := by
      rw [((hlay a).wit i).2.2.2.2.2.2.2]; exact abs_nonneg _
    have hDh : (sel i).D ≤ DhTrue W B (mkInp FC.hk S cal pr h sel) i := le_max_left _ _
    have hp := ypow4_pList_le hk
    have hy0 := (ypow_pos hk 4).le
    have hpl : 0 ≤ pList k := by unfold pList; positivity
    have h1 : ypow k 4 * P.G.rowShortfall (fun i' t => table i' t + (pr.lay a).obs i' t)
        (pr.lay a).M i ≤ ypow k 4 * (pList k * B.rawBankVal i * ((pr.lay a).wit i).D) :=
      mul_le_mul_of_nonneg_left hs hy0
    have h2 : ypow k 4 * (pList k * B.rawBankVal i * ((pr.lay a).wit i).D) ≤
        B.rawBankVal i * ((pr.lay a).wit i).D := by
      have := mul_le_mul_of_nonneg_right hp (mul_nonneg (hraw i).le hDw)
      nlinarith
    have h3 : B.rawBankVal i * ((pr.lay a).wit i).D ≤
        DhTrue W B (mkInp FC.hk S cal pr h sel) i * B.rawBankVal i := by
      nlinarith [hraw i]
    linarith
  · show (sel i).X.toSet ⊆ (S.specialSlots.slotAt (wIdx (oth (oth (sel i).src)))).toSet
    rw [oth_oth]; exact (hsel i).1
  · show (sel i).Y.toSet ⊆
      (S.specialSlots.slotAt (spC (passOf pr.mode) (oth (oth (sel i).src)))).toSet
    rw [oth_oth]; exact (hsel i).2.1
  · show Fv k / 2 * B.rawBankVal i ≤ (W i).val (S.specialSlots.slotAt 6).toSet
    rw [← hnv]
    have h1 := abs_le.mp (FC.spec_ftest 6 i)
    have hF := FC.num.hF
    have hδ := FC.num.hδ
    have hle : P.δ_raw ≤ P.F / 2 := by
      rw [hF, hδ]
      have := ypow_anti hk (show 4 ≤ 8300 by norm_num)
      have h4 : ypow k 4 ≤ ypow k 3 / 1000 := by
        have := ypow_succ_le hk 3; simpa using this
      have := ypow_pos hk 3
      linarith
    have : Fv k / 2 ≤ B.normVal W i (S.specialSlots.slotAt 6).toSet := by
      unfold Fv; rw [← hF]; linarith
    exact mul_le_mul_of_nonneg_right this (hraw i).le
  · show (W P.r_ref).val ((pr.lay a).cuts.shellG s).toSet = Fv k / k * B.rawBankVal P.r_ref
    rw [← hnv, (hlay a).shell_val, FC.num.hF]; rfl
  · obtain ⟨J, rfl⟩ := inp_whole S' hS'
    obtain ⟨f8, -, hf8⟩ := special_eq_pub FC.hS
    have hmem : i ∈ P.G.readers (t, b).1 ∪ P.G.readers P.d_dep := by
      rw [Finset.mem_union, BipOpenGraph.mem_readers, BipOpenGraph.mem_readers]; exact hi
    have hb := (FC.hS.hHomeBackupBound (t, b) i hmem).2 (f8 J)
    rw [← hf8, FC.hfine] at hb
    show |(W i).val (S.homeBackup (t, b)).toSet - (W i).val (S.specialSlots.slotAt J).toSet| ≤
      5 * AuditMode.fineMode.e0 k * (W i).val (slotListSet [S.C0])
    rw [slotListSet_singleton, fineMode_e0, hc0, ← hnv, ← hnv, ← sub_mul, abs_mul,
      abs_of_pos (hraw i)]
    have he : P.e0 StockKind.fine = ypow k 1411 := by rw [← hη]; rfl
    rw [he] at hb
    have := hraw i
    nlinarith
  · -- a failed calibration
    have hm : pr.mode = .uncal := by
      rcases hm' : pr.mode with _ | w | ⟨D, hi⟩
      · rfl
      · rw [hm'] at hmode; exact absurd hmode.1 (by rw [show cal.passed = false from hcal]; simp)
      · rw [hm'] at hmode; exact absurd hmode.1 (by rw [show cal.passed = false from hcal]; simp)
    obtain ⟨w, hw⟩ := hfail hcal
    have hex : ∃ i, 2 * S.bVal i < cal.zVal i := ⟨w, by rw [FC.hzVal]; exact hw⟩
    set f := calFailOf S cal P.r_ref with hf
    have hfspec : 2 * S.bVal f < cal.zVal f := by
      rw [hf]; unfold calFailOf; rw [dite_eq_left hex]; exact hex.choose_spec
    rw [FC.hzVal] at hfspec
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show cal.Z.toSet ⊆ (S.specialSlots.slotAt (cHC (passOf pr.mode))).toSet
      rw [hm]; exact FC.hZsub
    · show 0 < (W cal.attainer).val S.C0.toSet
      rw [hc0]; exact mul_pos (FC.hbpos _) (hraw _)
    · show (W cal.attainer).val cal.Z.toSet = (W cal.attainer).val S.C0.toSet
      rw [hc0, ← hnv, hatt]
    · show 0 < (W f).val S.C0.toSet
      rw [hc0]; exact mul_pos (FC.hbpos _) (hraw _)
    · show 2 * (W f).val S.C0.toSet < (W f).val cal.Z.toSet
      rw [hc0, ← hnv]
      have := hraw f
      nlinarith

end InpValid

/-! ## Part 5: The fine branch on the unit slot -/

section Tree

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The extra witness of the mode: the low-window witness, or the high-window witness moved onto a
working slot and the calibration host. -/
noncomputable def extraTree (B : EntranceBank k (Fin k)) (S : PreparedStock P) :
    FineMode k → RWTree k (Option (Fin k × HPair k))
  | .uncal => .pure none
  | .low w => .pure (some (w.row, witPair 0 w))
  | .nominated _ none => .pure none
  | .nominated _ (some w) =>
      (moveHi B P.r_ref (S.specialSlots.slotAt (wIdx 0)) (S.specialSlots.slotAt 7) w).map
        fun hp => some (w.row, hp)

/-- The signed pair of row `i`: the largest of the witnesses of the two layouts and the extra one. -/
noncomputable def selOf {S : PreparedStock P} (pr : FineStoppedPair k S)
    (spc : Option (Fin k × HPair k)) (i : Fin k) : HPair k :=
  pick (witPair 0 ((pr.lay 0).wit i)) (witPair 1 ((pr.lay 1).wit i)) (extraFor spc i)

/-- The calibrated exit: pay the nominated marks on the intact reserve. In the other modes the
calibrated outcome cannot occur, and the tree returns a placeholder. -/
noncomputable def calStage (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (pr : FineStoppedPair k S) : FineMode k → RWTree k (UnitLastOutcome k)
  | .nominated D none =>
      runFineCalibratedPay hk P.G table S.C0 (pr.lay 0).hold (pr.lay 0).obs (pr.lay 0).M D
  | _ => .pure (.completion (fun _ => []) (Equiv.refl _))

open Classical in
/-- After two stopped layouts: the extra witness, the decision table, and the calibrated exit. -/
noncomputable def afterStop (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (cal : CalibrationPrefixResult (Fin k))
    (pr : FineStoppedPair k S) : RWTree k (UnitLastOutcome k) :=
  (extraTree B S pr.mode).bind fun spc =>
    if h : ∀ b, IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx b))
        (pr.lay b).cuts.shellG then
      (runUnitF5Audit B P.G table M (mkInp hk S cal pr h (selOf pr spc))).bind fun res =>
        match res with
        | .exit out => .pure out
        | .calibrated => calStage hk table S pr pr.mode
    else .pure (.completion (fun _ => []) (Equiv.refl _))

/-- **The fine branch on the unit slot.** -/
noncomputable def fineTree (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) : RWTree k (UnitLastOutcome k) :=
  (runFineLayoutS hk table M B S fgL fgR cal).bind fun res =>
    match res with
    | .earlyExit o => .pure o
    | .stopped pr => afterStop hk table M B S cal pr

end Tree

section TreeSpec

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

/-- What the extra witness satisfies. -/
def ExtraOK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (md : FineMode k) (spc : Option (Fin k × HPair k)) : Prop :=
  (∀ j x, spc = some (j, x) → x.OK W B P.r_ref (fun a => S.specialSlots.slotAt (wIdx a))
    (fun a => S.specialSlots.slotAt (spC (passOf md) a)) j) ∧
  (∀ w, md = .low w → ∃ x, spc = some (w.row, x) ∧ w.D ≤ 2 * x.D) ∧
  (∀ D w, md = .nominated D (some w) → ∃ x, spc = some (w.row, x) ∧ w.D ≤ 2 * x.D)

theorem extraTree_spec (FC : FineCtx W B P table M S fgL fgR cal) (md : FineMode k)
    (lay : Fin 2 → FineLay k S) (hmd : ModeOK W B P table S cal hiSp lay md) :
    RWTree.Spec W (ExtraOK W B S md) 5 (extraTree B S md) := by
  have hnorm : ∀ i S', B.normVal W i S' * B.rawBankVal i = (W i).val S' := fun i S' =>
    FC.C.raw_mul_normVal i S'
  rcases md with _ | w | ⟨D, _ | w⟩
  · exact .pure ⟨fun j x h => absurd h (by simp), fun w h => absurd h (by simp),
      fun D w h => absurd h (by simp)⟩
  · obtain ⟨-, -, hv, hx, hy, -⟩ := hmd
    refine .pure ⟨fun j x h => ?_, fun w' h => ?_, fun D w' h => absurd h (by simp)⟩
    · rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact witPair_ok hv hx hy B.hRawPos hnorm
    · rw [FineMode.low.injEq] at h; rw [← h]
      have : 0 ≤ w.D := by rw [hv.2.2.2.2]; exact abs_nonneg _
      exact ⟨_, rfl, by show w.D ≤ 2 * w.D; linarith⟩
  · exact .pure ⟨fun j x h => absurd h (by simp), fun w h => absurd h (by simp),
      fun D' w h => absurd h (by simp)⟩
  · obtain ⟨-, -, -, -, -, hw⟩ := hmd
    obtain ⟨hv, hx, hy, -⟩ := hw w rfl
    have hr7 : (W P.r_ref).val (S.specialSlots.slotAt 7).toSet = P.F * B.rawBankVal P.r_ref :=
      FC.spec_raw 7
    have hspec := moveHi_spec hnorm B.hRawPos (S0 := S.specialSlots.slotAt (wIdx 0))
      (S1 := S.specialSlots.slotAt hiSp) (S7 := S.specialSlots.slotAt 7)
      (FC.spec_disj (by decide)) (by rw [FC.spec_raw, hr7]) (by rw [FC.spec_raw, hr7])
      (by rw [hr7]; exact mul_pos P.hF_pos (B.hRawPos _)) w hv hx hy
    have e : ∀ a : Fin 2, (if a = 0 then S.specialSlots.slotAt (wIdx 0) else
        S.specialSlots.slotAt hiSp) = S.specialSlots.slotAt (wIdx a) := by
      intro a; fin_cases a <;> rfl
    refine hspec.map fun hp ⟨hok, hD⟩ => ⟨fun j x h => ?_, fun w' h => absurd h (by simp),
      fun D'' w' h => ?_⟩
    · rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok
      refine ⟨?_, h2, h3, h4, h5⟩
      have h1' : hp.X.toSet ⊆ (if hp.src = 0 then S.specialSlots.slotAt (wIdx 0) else
          S.specialSlots.slotAt hiSp).toSet := h1
      rw [e] at h1'
      exact h1'
    · rw [FineMode.nominated.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hp, rfl, hD⟩

end TreeSpec

section AfterSpec

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

lemma markThrL_eq (FC : FineCtx W B P table M S fgL fgR cal) : markThrL P = markThr k := by
  unfold markThrL uWin markThr calGain
  rw [FC.num.hq, lastQ_eq_ypow]

lemma tTrig_fine (k : ℕ) : AuditMode.fineMode.t_trig k = fineTrig k := by
  unfold AuditMode.t_trig AuditMode.kExp
  rw [OracleLastFineCalPay.fineTrig_eq_ypow]

lemma two_pList_le {k : ℕ} (hk : 1 ≤ k) : 2 * pList k ≤ (1000 * (k : ℝ)) ^ 4 := by
  have h1 : (1 : ℝ) ≤ 1000 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2 : 1000 * (k : ℝ) ≤ (1000 * (k : ℝ)) ^ 4 := le_self_pow₀ h1 (by norm_num)
  unfold pList
  have : (0 : ℝ) ≤ k := by positivity
  linarith

/-- The calibrated payment of a nominated pair without a high-window witness. -/
theorem calPay_spec (FC : FineCtx W B P table M S fgL fgR cal) {pr : FineStoppedPair k S}
    (hlay : ∀ a, LayOK W B P table S FC.hk pr.tOrd a (spMode pr.mode a) (pr.lay a))
    {D : Finset (Fin k × Fin k)} (hDsub : D ⊆ P.G.edges)
    (hC2 : min P.m (Finset.univ.sup P.G.buyerDeg) ≤ 32 * D.card ∨
      ¬ (P.G.filterEdges (· ∉ D)).IsElementary)
    (hmark : ∀ i t, (i, t) ∈ D → markThrL P * (W i).val S.C0.toSet ≤
      (table i ((pr.lay 0).M i) + (pr.lay 0).obs i ((pr.lay 0).M i)) -
        (table i t + (pr.lay 0).obs i t))
    (hpos : ∀ i, 0 < (W i).val S.C0.toSet) (Dn : Fin k → ℝ) (hDn0 : ∀ i, 0 ≤ Dn i)
    (hD0 : ∀ i, ((pr.lay 0).wit i).D ≤ Dn i)
    (hDh : ∀ i, Dn i * B.rawBankVal i ≤ 100 * fineTrig k * (W i).val S.C0.toSet) :
    RWTree.Spec W (ExitOK W P.G table P.m) (payOpenBound k P.G.numEdges 1 + 2 * k)
      (runFineCalibratedPay FC.hk P.G table S.C0 (pr.lay 0).hold (pr.lay 0).obs (pr.lay 0).M D) := by
  have hk := FC.hk
  have hraw := B.hRawPos
  have hnv : ∀ i S', B.normVal W i S' * B.rawBankVal i = (W i).val S' := fun i S' =>
    FC.C.raw_mul_normVal i S'
  have hL0 : LayoutOpenValid W id (Set.Ioc 0 1 \ S.C0.toSet) P.G
      ⟨(pr.lay 0).hold, (pr.lay 0).obs⟩ := by
    obtain ⟨h1, h2, h3⟩ := (hlay 0).layout
    exact ⟨h1, h2, h3, fun a t hat => (hlay 0).obs a t hat⟩
  have hpl0 : 0 ≤ pList k := by unfold pList; positivity
  have hpl : pList k ≤ (1000 * (k : ℝ)) ^ 4 := by
    have := two_pList_le hk; linarith
  have hN : ∀ i, B.normVal W i S.C0.toSet = (W i).val S.C0.toSet / B.rawBankVal i := fun i => by
    rw [eq_div_iff (hraw i).ne', hnv]
  have hcal' : ∀ i, Dn i ≤ 100 * fineTrig k * B.normVal W i S.C0.toSet := by
    intro i
    rw [hN, mul_div_assoc', le_div_iff₀ (hraw i)]
    exact hDh i
  have hmark' : ∀ i l, (i, l) ∈ D → markThr k - pList k * (Dn i / B.normVal W i S.C0.toSet) ≤
      calScore W S.C0 table (pr.lay 0).obs i ((pr.lay 0).M i) -
        calScore W S.C0 table (pr.lay 0).obs i l := by
    intro i l hil
    have h1 := hmark i l hil
    rw [markThrL_eq FC] at h1
    have hc := hpos i
    have hDn : 0 ≤ pList k * (Dn i / B.normVal W i S.C0.toSet) :=
      mul_nonneg hpl0 (div_nonneg (hDn0 i) (B.normVal_nonneg W i _))
    have h2 : markThr k ≤ calScore W S.C0 table (pr.lay 0).obs i ((pr.lay 0).M i) -
        calScore W S.C0 table (pr.lay 0).obs i l := by
      unfold calScore
      rw [← sub_div, le_div_iff₀ hc]
      exact h1
    linarith
  have hshort' : ∀ i, P.G.rowShortfall (calScore W S.C0 table (pr.lay 0).obs) (pr.lay 0).M i ≤
      pList k * (Dn i / B.normVal W i S.C0.toSet) := by
    intro i
    have hc := hpos i
    have hri := hraw i
    have hs := (hlay 0).short i
    have hsf0 : 0 ≤ P.G.rowShortfall (fun i' t => table i' t + (pr.lay 0).obs i' t)
        (pr.lay 0).M i := P.G.rowShortfall_nonneg_of_mem _ ((hlay 0).matching i)
    have e : pList k * (Dn i / ((W i).val S.C0.toSet / B.rawBankVal i)) =
        pList k * B.rawBankVal i * Dn i / (W i).val S.C0.toSet := by
      field_simp
    have hbound' : P.G.rowShortfall (fun i' t => table i' t + (pr.lay 0).obs i' t)
        (pr.lay 0).M i / (W i).val S.C0.toSet ≤ pList k * (Dn i / B.normVal W i S.C0.toSet) := by
      rw [hN, e]
      apply div_le_div_of_nonneg_right _ hc.le
      have : pList k * B.rawBankVal i * ((pr.lay 0).wit i).D ≤ pList k * B.rawBankVal i * Dn i :=
        mul_le_mul_of_nonneg_left (hD0 i) (mul_nonneg hpl0 hri.le)
      linarith
    refine OracleLastStep2.rowShortfall_le_of_forall _ _ i
      (le_trans (div_nonneg hsf0 hc.le) hbound') fun l hl => ?_
    have h1 : (table i l + (pr.lay 0).obs i l) - (table i ((pr.lay 0).M i) +
        (pr.lay 0).obs i ((pr.lay 0).M i)) ≤ P.G.rowShortfall
          (fun i' t => table i' t + (pr.lay 0).obs i' t) (pr.lay 0).M i :=
      P.G.sub_le_rowShortfall (fun i' t => table i' t + (pr.lay 0).obs i' t) _ hl
    have h2 : calScore W S.C0 table (pr.lay 0).obs i l -
        calScore W S.C0 table (pr.lay 0).obs i ((pr.lay 0).M i) =
        ((table i l + (pr.lay 0).obs i l) - (table i ((pr.lay 0).M i) +
          (pr.lay 0).obs i ((pr.lay 0).M i))) / (W i).val S.C0.toSet := by
      unfold calScore; rw [sub_div]
    rw [h2]
    exact le_trans (div_le_div_of_nonneg_right h1 hc.le) hbound'
  have hspec := runFineCalibratedPay_spec_ctx FC.C P.m P.hm1 S.C0 hpos (pr.lay 0).hold
    (pr.lay 0).obs hL0 (pr.lay 0).M (hlay 0).matching D hDsub hC2 (C_cal := 100)
    (P_list := pList k) (by norm_num) hpl0 hpl Dn hcal' hmark' hshort'
  exact hspec.mono_post fun out ho => ⟨ho.1, ho.2.1, le_trans ho.2.2 (by norm_num)⟩

/-- **The fine branch after two stopped layouts.** -/
theorem afterStop_spec (FC : FineCtx W B P table M S fgL fgR cal) (hη : P.η = ypow k 1411)
    (hd : ∀ l, P.G.titleDeg P.d_dep ≤ P.G.titleDeg l)
    (hatt : B.normVal W cal.attainer cal.Z.toSet = S.bVal cal.attainer)
    (hfail : cal.passed = false → ∃ w, 2 * S.bVal w < B.normVal W w cal.Z.toSet)
    (pr : FineStoppedPair k S) (hpr : PairOK W B P table S cal FC.hk (spMode pr.mode) hiSp pr) :
    RWTree.Spec W (ExitOK W P.G table P.m)
      (5 + (C_f5_unit * (P.G.numEdges + k * P.m + k) + (payOpenBound k P.G.numEdges 1 + 2 * k)))
      (afterStop FC.hk table M B S cal pr) := by
  classical
  have hk := FC.hk
  obtain ⟨hord, hlay, hmode⟩ := id hpr
  have hraw := B.hRawPos
  have hnv : ∀ i S', B.normVal W i S' * B.rawBankVal i = (W i).val S' := fun i S' =>
    FC.C.raw_mul_normVal i S'
  have hc0 : ∀ i, (W i).val S.C0.toSet = S.bVal i * B.rawBankVal i := fun i => by
    rw [FC.hS.hbVal, hnv]
  unfold afterStop
  refine (extraTree_spec FC pr.mode pr.lay hmode).bind fun spc hspc => ?_
  have hsh : ∀ b, IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx b))
      (pr.lay b).cuts.shellG := fun b => (hlay b).shell_cons
  rw [dite_eq_left hsh]
  have hsel : ∀ i, (selOf pr spc i).OK W B P.r_ref (fun a => S.specialSlots.slotAt (wIdx a))
      (fun a => S.specialSlots.slotAt (spC (passOf pr.mode) a)) i := by
    intro i
    refine pick_ok ?_ ?_ fun x hx => hspc.1 i x (extraFor_some hx)
    · obtain ⟨hrow, hx, hy, hv⟩ := (hlay 0).wit i
      have := witPair_ok (Wsl := fun a => S.specialSlots.slotAt (wIdx a))
        (Ysl := fun a => S.specialSlots.slotAt (spC (passOf pr.mode) a)) (a := 0) hv hx
        (by rw [hy, spMode_eq]) hraw hnv
      rw [hrow] at this; exact this
    · obtain ⟨hrow, hx, hy, hv⟩ := (hlay 1).wit i
      have := witPair_ok (Wsl := fun a => S.specialSlots.slotAt (wIdx a))
        (Ysl := fun a => S.specialSlots.slotAt (spC (passOf pr.mode) a)) (a := 1) hv hx
        (by rw [hy, spMode_eq]) hraw hnv
      rw [hrow] at this; exact this
  have hv := mkInp_valid FC hη hd hatt hfail hpr hsh hsel (fun i => pick_ge₀ _ _ _)
    (fun i => pick_ge₁ _ _ _)
  refine (runUnitF5Audit_spec FC.C hv P.m).bind fun res hres => ?_
  rcases res with out | _
  · exact .pure hres
  obtain ⟨-, hpos, hpass, hbound⟩ := hres
  change cal.passed = true at hpass
  change ∀ i, 0 < (W i).val S.C0.toSet at hpos
  have hDh : ∀ i, (selOf pr spc i).D * B.rawBankVal i ≤
      100 * fineTrig k * (W i).val S.C0.toSet := by
    intro i
    have hb := hbound i
    change DhTrue W B (mkInp hk S cal pr hsh (selOf pr spc)) i * B.rawBankVal i ≤
      OracleLastF5Audit.C_cal * AuditMode.fineMode.t_trig k * (W i).val S.C0.toSet at hb
    rw [tTrig_fine] at hb
    unfold OracleLastF5Audit.C_cal at hb
    have : (selOf pr spc i).D ≤ DhTrue W B (mkInp hk S cal pr hsh (selOf pr spc)) i :=
      le_max_left _ _
    nlinarith [hraw i]
  have hge : ∀ j x, spc = some (j, x) → x.D ≤ (selOf pr spc j).D := by
    intro j x hx
    unfold selOf
    have : extraFor spc j = some x := by rw [hx]; simp [extraFor]
    rw [this]; exact pick_geS _ _ _
  have hq : P.q = lastQ k := by rw [FC.num.hq, lastQ_eq_ypow]
  show RWTree.Spec W (ExitOK W P.G table P.m) _ (calStage hk table S pr pr.mode)
  rcases hm : pr.mode with _ | w | ⟨D, _ | w⟩
  · rw [hm] at hmode
    rw [hmode.1] at hpass
    exact absurd hpass (by simp)
  · exfalso
    obtain ⟨x, hx, hxD⟩ := hspc.2.1 w hm
    rw [hm] at hmode
    obtain ⟨-, -, -, -, -, hqD⟩ := hmode
    have h1 := hge _ _ hx
    have hb : 0 < (W w.row).val S.C0.toSet := hpos _
    refine OracleLastFineCalPay.not_lowWindow_fail_of_calibrated hk (C_cal := 100) (by norm_num)
      hb (hDh w.row) ?_
    rw [hc0, ← hq]
    have := hraw w.row
    have hbv := FC.hbpos w.row
    nlinarith
  · rw [hm] at hmode
    obtain ⟨-, -, hDsub, hC2, hmark, -⟩ := hmode
    have hlay' : ∀ a, LayOK W B P table S FC.hk pr.tOrd a (spMode pr.mode a) (pr.lay a) := hlay
    exact calPay_spec FC hlay' hDsub hC2 (hmark rfl) hpos (fun i => (selOf pr spc i).D)
      (fun i => (hsel i).2.2.2.1) (fun i => pick_ge₀ _ _ _) hDh
  · exfalso
    obtain ⟨x, hx, hxD⟩ := hspc.2.2 D w hm
    rw [hm] at hmode
    obtain ⟨-, -, -, -, -, hw⟩ := hmode
    obtain ⟨-, -, -, hmw⟩ := hw w rfl
    have h1 := hge _ _ hx
    have hb : 0 < (W w.row).val S.C0.toSet := hpos _
    have hpl : 0 < pList k := by
      unfold pList; have : (0 : ℝ) < k := by exact_mod_cast hk
      linarith
    refine OracleLastFineCalPay.not_highWindow_fail_of_calibrated hk (C_cal := 100) (by norm_num)
      (P := 2 * pList k) (by linarith) (two_pList_le hk) hb (hDh w.row) ?_
    rw [← markThrL_eq FC, hc0]
    have := hraw w.row
    have hm2 : markThrL P * S.bVal w.row / pList k ≤ 2 * (selOf pr spc w.row).D := by linarith
    rw [div_le_iff₀ hpl] at hm2
    have e : markThrL P / (2 * pList k) * (S.bVal w.row * B.rawBankVal w.row) =
        (markThrL P * S.bVal w.row) * B.rawBankVal w.row / (2 * pList k) := by ring
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith

end AfterSpec

section FineTreeSpec

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

/-- **Specification of the fine branch on the unit slot.** -/
theorem fineTree_spec (FC : FineCtx W B P table M S fgL fgR cal) (hη : P.η = ypow k 1411)
    (hd : ∀ l, P.G.titleDeg P.d_dep ≤ P.G.titleDeg l)
    (hatt : B.normVal W cal.attainer cal.Z.toSet = S.bVal cal.attainer)
    (hfail : cal.passed = false → ∃ w, 2 * S.bVal w < B.normVal W w cal.Z.toSet) :
    RWTree.Spec W (ExitOK W P.G table P.m)
      (fineBudget P S FC.hk + (5 + (C_f5_unit * (P.G.numEdges + k * P.m + k) +
        (payOpenBound k P.G.numEdges 1 + 2 * k))))
      (fineTree FC.hk table M B S fgL fgR cal) := by
  unfold fineTree
  refine (runFineLayoutS_spec FC).bind fun res hres => ?_
  rcases res with o | pr
  · exact .pure hres
  · exact afterStop_spec FC hη hd hatt hfail pr hres

end FineTreeSpec

/-! ## Part 6: The last-scale instance and the runners -/

/-- The constant of the inner query bound. -/
def C_inner : ℕ := 30200

/-- The fine branch of a calibrated state in restricted coordinates (a placeholder for the other
constructors, which the specification never reaches). -/
noncomputable def fineInner {k : ℕ} {P : StockParams (Fin k) (Fin k)} (hk : 1 ≤ k)
    (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) :
    CalibratedLastState P → RWTree k (UnitLastOutcome k)
  | .fine S fgL fgR _ _ cal => fineTree hk table M B S fgL fgR cal
  | _ => .pure (.completion (fun _ => []) (Equiv.refl _))

/-- **The fine branch at the last scale, in restricted coordinates.** -/
theorem fineInner_spec {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hElem : G.IsElementary)
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} (C : InnerCtx W B (lastStockParams k m hm1 hmk G r d).G table M)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d))
    (hcs : CalibratedPost B W (lastStockParams k m hm1 hmk G r d) cs) (hf : IsFineState cs) :
    RWTree.Spec W (ExitOK W G table m) (C_inner * (G.numEdges + k * m + k))
      (fineInner C.hk B table M cs) := by
  cases cs with
  | fine S fgL fgR thr zHost cal =>
      have FC := fineCtx_of_post C (lastStockParams_fineNum hk2 hm1 hmk G r d) hElem hcs
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hatt, -, -, -, hfail⟩ := hcs
      have h := fineTree_spec FC (lastEta_eq_ypow k) hd hatt hfail
      refine h.mono_budget ?_
      have h1 := fineBudget_le FC hd
      have h2 := payOpenBound_le k G.numEdges 1
      have h3 := numEdges_ge FC
      have h4 : 1 ≤ k * m := Nat.mul_pos (by omega) hm1
      change fineBudget _ S FC.hk + (5 + (C_f5_unit * (G.numEdges + k * m + k) +
        (payOpenBound k G.numEdges 1 + 2 * k))) ≤ C_inner * (G.numEdges + k * m + k)
      change fineBudget _ S FC.hk ≤ C_fine_lay * (G.numEdges + k * m + k) at h1
      change k ≤ G.numEdges at h3
      unfold C_inner C_f5_unit
      unfold C_fine_lay at h1
      generalize fineBudget _ S FC.hk = fb at h1 ⊢
      generalize payOpenBound k G.numEdges 1 = pb at h2 ⊢
      generalize k * m = km at h1 h4 ⊢
      omega
  | discrepant => exact hf.elim
  | equal => exact hf.elim
  | nullReserve => exact hf.elim
  | comparable => exact hf.elim
  | excessReserve => exact hf.elim

/-- **The fine branch of the last scale** on the remaining chart of a tightened state: the inner
tree on `(0, 1]` lifted to `st.rem` and relabeled to the `n` buyers. -/
noncomputable def runFine {n k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (st : TightState k)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d)) : RWTree n (UnitLastOutcome k) :=
  relabel buyers (TrialToolkit.TK.liftToChart st.rem st.remVals
    (fineInner (Nat.le_of_succ_le hk2) (remEntrance st.remVals) st.table st.M cs))

/-- The constant of the query bound of `runFine`. -/
def C_fine : ℕ := 3 * C_inner

/-- **Specification of the fine branch.** For a fine state satisfying `CalibratedPost` on the
remaining chart of a valid tightened state, with an elementary graph and a minimum-degree depot,
the run returns a valid outcome on `(0, 1]` under the restricted profile, with the charge
`LastCharge` and at most ten recorded slots, within `C_fine (|G| + k m + k)` queries. -/
theorem runFine_spec {n k m : ℕ} (V : Fin n → CakeValuation) (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (r d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    (hElem : G.IsElementary) (st : TightState k) (hst : st.Valid V buyers G bank scores)
    (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d))
    (hcs : CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (lastStockParams k m hm1 hmk G r d) cs)
    (hf : IsFineState cs) :
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out ∧
        LastCharge m G out ∧ readLen out ≤ 10 * (k + 1))
      (C_fine * (G.numEdges + k * m + k)) (runFine hk2 hm1 hmk buyers G r d st cs) := by
  obtain ⟨-, hremv, -, -, -, hvals, -, hM, hshort, hhalf⟩ := hst
  have hk : 1 ≤ k := hm1.trans hmk
  have hrempos : ∀ a, 0 < (V (buyers a)).val st.rem.toSet := fun a => by
    have := hhalf a; have := hpos a; linarith
  have hW : ∀ a, (remProfile V buyers st.rem a).val (Set.Ioc 0 1) =
      (V (buyers a)).val st.rem.toSet := fun a => rv_unitSlot _ hremv
  have C : InnerCtx (remProfile V buyers st.rem) (remEntrance st.remVals)
      (lastStockParams k m hm1 hmk G r d).G st.table st.M :=
    { hk := hk
      hB := remEntrance_validFor hremv hvals hrempos
      hbank := rfl
      hidx := fun _ => rfl
      hM := hM
      hpos := fun a => by rw [hW]; exact hrempos a
      hshort := fun a => by rw [hW]; exact hshort a }
  have hinner := fineInner_spec hk2 hm1 hmk G r d hElem hd C cs hcs hf
  unfold runFine
  apply relabel_spec
  refine ((TrialToolkit.TK.liftToChart_spec (fun a => V (buyers a)) st.rem st.remVals hremv hvals
    hinner).mono_post fun _ h => ⟨h.1, h.2.1, h.2.2.trans (by nlinarith)⟩).mono_budget ?_
  unfold C_fine
  rw [mul_assoc]

/-- **The fine-branch runner of the direct sparse trial** (`OracleLastDirectGlue.FineRunner`),
with `C_fine = 3 C_inner` and `C_rem_fine = 10`. -/
noncomputable def directFineRunner : OracleLastDirectGlue.FineRunner where
  C_fine := C_fine
  C_rem_fine := 10
  run := fun hk2 hm1 hmk buyers G r d st cs => runFine hk2 hm1 hmk buyers G r d st cs
  spec := fun V hk2 hm1 hmk buyers G bank scores r d hd hElem st hst hpos cs hcs hf =>
    runFine_spec V hk2 hm1 hmk buyers G bank scores r d hd hElem st hst hpos cs hcs hf

/-- **The fine-branch runner of the small trial** (`OracleSmallSubtree.FineRunner`): the direct
runner at stock size `m = 1`. -/
noncomputable def smallFineRunner : OracleSmallSubtree.FineRunner where
  C_fine := C_fine
  run := fun hk2 buyers G r d st cs =>
    runFine hk2 le_rfl (Nat.le_of_succ_le hk2) buyers G r d st cs
  spec := fun V hk2 buyers G bank scores r d hd hElem st hst hpos cs hcs hf =>
    (runFine_spec V hk2 le_rfl (Nat.le_of_succ_le hk2) buyers G bank scores r d hd hElem st hst
      hpos cs hcs hf).mono_post fun _ h => h.1

end LeanCubic.UpperBound.OracleLastFine
