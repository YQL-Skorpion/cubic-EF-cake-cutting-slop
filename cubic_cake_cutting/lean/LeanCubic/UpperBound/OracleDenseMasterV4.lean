import LeanCubic.UpperBound.OracleDenseMasterV3
import LeanCubic.UpperBound.OracleEncBotRunnerV2
import LeanCubic.UpperBound.OracleDenseEqualCompComplete
import LeanCubic.UpperBound.OracleDenseFineRootCycleComplete
import LeanCubic.UpperBound.OracleDenseFineRootOPF5

/-!
# The depth recursion with no refunds on a graph division

A graph division of Paper line 3060 holds its chart with no refunds. We record this as the
invariant `GraphNoRefund`: an early division whose graph is not elementary holds its chart `E`
with zero refund rates. We want every enclosed call of the depth recursion to return it, so we
add it to the guarantee of a call (`MasterPostV4`), prove it for the existing runners, and
rebuild the depth recursion of `OracleDenseMasterV3` on a dense level that returns it.

## What the module proves

1. *The invariant* (Parts 1 to 3). `GraphNoRefund` holds on an account on the call's graph
   (`graphNoRefund_of_G`, since a valid call's graph is elementary), on an account without refunds
   (`graphNoRefund_of_zero`), and under the renaming of titles
   (`graphNoRefund_relabelTitlesOut`). A measured chart keeps the refund rates of the chart it
   refines (`refund_mem_buildIndicatorUnspent`), so a layout payment keeps the invariant of its
   saved account (`leaves_payLayout`, `leaves_payLayoutNarrow`).
2. *The last scale* (Part 4). Every early division of `encBotCompleteRunner` keeps the call's
   graph or holds only plain slots (`encBot_graphNoRefund`).
3. *The recursion* (Parts 5 to 7). `DenseLevelStepRunnerV4` is `DenseLevelStepRunnerV3` with
   `MasterPostV4` for its children and for itself. The depth recursion of version 4 meets
   `MasterPostV4` (`runDepthMasterV4_spec`), and with the dense root, the trial oracle and the
   division oracle of `OracleDenseMasterV3` it gives `cubic_upper_bound_of_v4_step`.
4. *The pieces of a dense level* (Parts 8 to 11). The two layouts record that every child return
   satisfies the invariant (`childrenOK_graphNoRefund`). The settlement keeps the invariant of the
   kept proposal (`settleReserveOnHeld_graphNoRefund`), so the audit core keeps it when the
   children do (`runDenseF1Core_graphNoRefund`). The fine preliminary stage divides only on its
   entry account, which holds no refunds (`prelimR_done_graphNoRefund`). The probe and Section F.5
   with the payment exits keep it when their callbacks do (`leaves_runProbeAndF5WithExits`).
5. *The dense regimes* (Parts 12 to 16). `equalComp_graphNoRefund`, `rootOP_graphNoRefund` and
   `rootWit_graphNoRefund` add `GraphNoRefund` to `runEqualCompComplete_spec`,
   `runRootOPComplete_spec` and `runRootWitComplete_spec` for children of `MasterPostV4`. The
   runner of the root tails and its calibrated exit keep the invariant too
   (`fineF5RunnerL_graphNoRefund`, `runFineNomCalExit_graphNoRefund`).

## Notes

* A child's graph is elementary only along legal replies, where the loop invariant makes the
  child valid. So, the children cannot be followed with `Leaves`. `runChildLoopsV4_spec` restates
  `runChildLoops_spec` with the invariant in the children's postcondition, and the dense regimes
  follow the legal replies (`LeavesV`, with `leavesV_of_specDep`) and combine the result with
  their specifications (`OracleDenseMasterV3.specDep_and_leavesV`).
* The funded exit of Lemma C.3 holds the refunded prefix `Z` with a refund (`c3Entry`). It runs
  on the close-shares account of Section F.5, whose graph is the call's graph. So, the callbacks of
  the F.5 runners must keep the invariant only on close-shares data on the call's graph (`CbNR`,
  `CbNRF`).
* The settlement is stated for a kept proposal whose held chart has no refunds when its graph is
  not elementary (`PropNR`). A kept child return has this property when the return satisfies
  `GraphNoRefund` (`keptProp_propNR`).
* The fine preliminary stage needs no hypothesis on the call's graph, since its entry account
  holds no refunds. We state `prelimR_done_graphNoRefund` with the hypothesis, as requested, and
  `leaves_runDenseFinePrelimR_done` without it.
* A runner of version 3 cannot serve as one of version 4, since its children need not return the
  invariant. So, Part 7 restates the dense root and the trial oracle of `OracleDenseMasterV3` for
  the depth recursion of version 4. The last scale is `encBotCompleteRunner`.
-/
namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

/-! ## Part 1: The invariant -/

section Defs

variable {n K k : ℕ}

/-- **A graph return holds no refunds** (Paper line 3060). An early division whose graph is not
elementary holds its chart `E` with zero refund rates. -/
def GraphNoRefund {k : ℕ} : EnclosedLevelOutcome k → Prop
  | .earlyDivision acct _ => ¬ acct.G_div.IsElementary → ∀ e ∈ acct.E, ∀ l, e.refund l = 0
  | _ => True

/-- The invariant on one account. -/
def AcctNR (acct : EnclosedAccount k) : Prop :=
  ¬ acct.G_div.IsElementary → ∀ e ∈ acct.E, ∀ l, e.refund l = 0

lemma graphNoRefund_div_iff {acct : EnclosedAccount k} {kind : EnclosedDivKind k} :
    GraphNoRefund (.earlyDivision acct kind) ↔ AcctNR acct := Iff.rfl

lemma graphNoRefund_completed (g : Fin k → List CakeSlot) (M : Fin k ≃ Fin k) :
    GraphNoRefund (.completed g M) := trivial

lemma graphNoRefund_continued (g : Fin k → List CakeSlot) (T : CakeSlot)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (A : Fin k → Fin k → ℝ) :
    GraphNoRefund (.continued g T G M A) := trivial

lemma graphNoRefund_discrepancy (D : CakeSlot) (i₁ i₂ : Fin k) :
    GraphNoRefund (EnclosedLevelOutcome.discrepancy (k := k) D i₁ i₂) := trivial

/-- An account on an elementary graph satisfies the invariant. -/
lemma acctNR_of_elem {acct : EnclosedAccount k} (h : acct.G_div.IsElementary) : AcctNR acct :=
  fun h' => absurd h h'

/-- An account without refunds satisfies the invariant. -/
lemma acctNR_of_zero {acct : EnclosedAccount k} (h0 : ∀ e ∈ acct.E, ∀ l, e.refund l = 0) :
    AcctNR acct :=
  fun _ => h0

/-- **An account on the call's graph** satisfies the invariant, since the call's graph is
elementary. -/
lemma graphNoRefund_of_G {inp : EnclosedLevelInput n K k} {acct : EnclosedAccount k}
    {kind : EnclosedDivKind k} (helem : inp.G.IsElementary) (hG : acct.G_div = inp.G) :
    GraphNoRefund (.earlyDivision acct kind) :=
  fun h => absurd (hG ▸ helem) h

/-- **An account without refunds** satisfies the invariant. -/
lemma graphNoRefund_of_zero {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (h0 : ∀ e ∈ acct.E, ∀ l, e.refund l = 0) : GraphNoRefund (.earlyDivision acct kind) :=
  fun _ => h0

/-- An account with the graph and the refund rates of an account with the invariant has it. -/
lemma acctNR_of_sub {acct acct' : EnclosedAccount k} (h : AcctNR acct)
    (hG : acct'.G_div = acct.G_div) (hE : ∀ e ∈ acct'.E, ∃ e' ∈ acct.E, e.refund = e'.refund) :
    AcctNR acct' := by
  intro hne e he l
  obtain ⟨e', he', hr⟩ := hE e he
  rw [hr]
  exact h (hG ▸ hne) e' he' l

/-- **Renaming the titles keeps the invariant.** A renamed account has the renamed graph, which is
elementary exactly when the original one is, and the renamed refund rates. -/
theorem graphNoRefund_relabelTitlesOut (π : Fin k ≃ Fin k) {out : EnclosedLevelOutcome k} :
    GraphNoRefund (relabelTitlesOut π out) ↔ GraphNoRefund out := by
  cases out with
  | completed g M => exact Iff.rfl
  | continued g T G M A => exact Iff.rfl
  | discrepancy D i₁ i₂ => exact Iff.rfl
  | earlyDivision acct kind =>
      show (¬ (relG π acct.G_div).IsElementary →
          ∀ e ∈ acct.E.map (relW π), ∀ l, e.refund l = 0) ↔ AcctNR acct
      rw [relG_elementary_iff]
      refine ⟨fun h hne e he l => ?_, fun h hne e he l => ?_⟩
      · have := h hne (relW π e) (List.mem_map_of_mem he) (π l)
        simpa [relW] using this
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact h hne e' he' _

end Defs

/-! ## Part 2: Refund rates of a measured account -/

section Refunds

lemma splitFlaggedBy_refund {Title : Type} (e : CakeSlot × (Title → ℝ) × Bool) (X : CakeSlot) :
    ∀ p ∈ TK.splitFlaggedBy e X, p.2.1 = e.2.1 := by
  intro p hp
  unfold TK.splitFlaggedBy at hp
  split_ifs at hp
  · rw [List.mem_singleton] at hp
    rw [hp]
  · rcases h : TK.splitSlotBy e.1 X with ⟨a, b, c⟩
    rw [h] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl

lemma splitFlaggedByList_refund {Title : Type} :
    ∀ (Xs : List CakeSlot) (acc : List (CakeSlot × (Title → ℝ) × Bool)),
      ∀ p ∈ TK.splitFlaggedByList acc Xs, ∃ q ∈ acc, p.2.1 = q.2.1
  | [], acc => fun p hp => ⟨p, hp, rfl⟩
  | X :: Xs, acc => fun p hp => by
      obtain ⟨q, hq, hpq⟩ := splitFlaggedByList_refund Xs _ p hp
      obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
      exact ⟨e, he, hpq.trans (splitFlaggedBy_refund e X q hqe)⟩

/-- **A measured chart keeps the refund rates of the chart it refines** (Lemma F.2). -/
lemma refund_mem_buildIndicatorUnspent {Title : Type} [Fintype Title]
    {E : List (TK.WeightedSlot Title)} {Xs : List CakeSlot} {w m : ℝ} {e : TK.WeightedSlot Title}
    (he : e ∈ TK.buildIndicatorUnspent E Xs w m) : ∃ e' ∈ E, e.refund = e'.refund := by
  unfold TK.buildIndicatorUnspent at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨q, hq, hpq⟩ := splitFlaggedByList_refund Xs _ p hp
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq
  exact ⟨e', he', hpq⟩

variable {k : ℕ}

/-- A measured account on the graph of a saved account keeps the invariant. -/
lemma acctNR_build {acct : EnclosedAccount k} (h : AcctNR acct) (g : Fin k → List CakeSlot)
    (Xs : List CakeSlot) (w m : ℝ) (M : Fin k ≃ Fin k) :
    AcctNR ⟨g, TK.buildIndicatorUnspent acct.E Xs w m, acct.G_div, M⟩ :=
  acctNR_of_sub h rfl fun _ he => refund_mem_buildIndicatorUnspent he

end Refunds

/-! ## Part 3: Payments of a layout -/

section Pay

variable {n K k : ℕ}

/-- **Every leaf of a layout payment satisfies the invariant** when the saved account does. A
verified payment on a split graph holds only its plain tail, and a failed reading is measured on
the saved account. -/
theorem leaves_payLayout (inp : EnclosedLevelInput n K k) (L : OracleDenseProp334.PayLayout k)
    (pl : OracleDenseProp334.LPlan k) (hL : AcctNR L.acct) :
    Leaves GraphNoRefund (OracleDenseProp334.payLayout inp L pl) := by
  classical
  unfold OracleDenseProp334.payLayout
  refine (Leaves.triv _).map fun out _ => ?_
  cases out with
  | verified grants tail ogv _ =>
      dsimp only
      split_ifs
      · trivial
      · refine graphNoRefund_of_zero fun e he l => ?_
        rw [List.mem_singleton] at he
        subst he
        rfl
  | discrepant piece pv i₁ i₂ =>
      exact graphNoRefund_div_iff.mpr (acctNR_build hL _ _ _ _ _)

/-- **Every leaf of a narrowed layout payment satisfies the invariant** when the saved account
does. -/
theorem leaves_payLayoutNarrow (inp : EnclosedLevelInput n K k)
    (L : OracleDenseProp334.PayLayout k) (pl : OracleDenseProp334.LPlan k) (hL : AcctNR L.acct) :
    Leaves GraphNoRefund (OracleDenseNarrowPay.payLayoutNarrow inp L pl) := by
  classical
  unfold OracleDenseNarrowPay.payLayoutNarrow
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | verified grants tail ogv _ =>
      refine .pure ?_
      split_ifs
      · trivial
      · refine graphNoRefund_of_zero fun e he l => ?_
        rw [List.mem_singleton] at he
        subst he
        rfl
  | discrepant piece pv i₁ i₂ =>
      dsimp only
      split_ifs
      · exact (Leaves.triv _).map fun _ _ => graphNoRefund_div_iff.mpr (acctNR_build hL _ _ _ _ _)
      · exact .pure (graphNoRefund_div_iff.mpr (acctNR_build hL _ _ _ _ _))

end Pay

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

/-! ## Part 4: The enclosed last scale

The early divisions of the last-scale runner keep the call's graph, or hold only plain slots
(`acctOf` holds its slots with zero refund rates, and a graph division of a payment holds only its
plain tail). We follow the decision table, the layout stage and the calibrated exit. -/

section LastScaleAudit

open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open LeanCubic.UpperBound.OracleEncBotAuditV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- An account of `acctOf` holds its slots without refunds. -/
lemma graphNoRefund_acctOf (L : Lay k) (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (kind : EnclosedDivKind k) : GraphNoRefund (.earlyDivision (acctOf L G M) kind) := by
  refine graphNoRefund_of_zero fun e he l => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  rfl

/-- `PlOutcome` returns of `runPropC3Failed` keep the invariant of the saved account. -/
theorem leaves_runPropC3Failed (acct : EnclosedAccount k) (hA : AcctNR acct)
    (pool Cs : List CakeSlot) (d : Fin k) (Z : CakeSlot) (a u : Fin k) :
    Leaves (fun o : OracleDenseProp334.PlOutcome k => ∀ out, o = .done out → GraphNoRefund out)
      (OracleDenseProp334.runPropC3Failed inp acct pool Cs d Z a u) := by
  classical
  have hA' : AcctNR (OracleDenseProp334.c3Acct acct d Z) := by
    intro hne e he l
    rcases List.mem_append.mp he with h | h
    · exact hA hne e h l
    · rw [List.mem_singleton] at h
      subst h
      rfl
  unfold OracleDenseProp334.runPropC3Failed
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => ?_
  split_ifs <;> refine .pure fun out hout => ?_ <;> cases hout <;>
    exact graphNoRefund_div_iff.mpr (acctNR_build hA' _ _ _ _ _)

end LastScaleAudit

section LastScaleTable

open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open LeanCubic.UpperBound.OracleEncBotAuditV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (hel : inp.G.IsElementary)

namespace FineInput

variable (I : EncFineDecisionInput n K k)

include hel

lemma graphNoRefund_savedAcct (G' : Fin k → CakeSlot) (held : Lay k) (kind : EnclosedDivKind k) :
    GraphNoRefund (.earlyDivision (I.savedAcct inp G' held) kind) :=
  graphNoRefund_of_G hel rfl

lemma narrowDisc_gnr (G' : Fin k → CakeSlot) (piece : List CakeSlot) (i₁ i₂ : Fin k) :
    AllLeaves GraphNoRefund (I.narrowDiscV2 inp G' piece i₁ i₂) := by
  unfold EncFineDecisionInput.narrowDiscV2
  exact AllLeaves.map' _ fun _ => graphNoRefund_savedAcct inp hel I _ _ _

lemma payV2_gnr (hk : 0 < k) (G' : Fin k → CakeSlot) (p : Fin k → ℝ) (hh τ' : ℝ)
    {onVer : (Fin k → List CakeSlot) → CakeSlot → (Fin k → Fin k → ℝ) → EnclosedLevelOutcome k}
    (hver : ∀ grs tail ogv, GraphNoRefund (onVer grs tail ogv)) :
    AllLeaves GraphNoRefund (I.payV2 inp hk G' p hh τ' onVer) := by
  unfold EncFineDecisionInput.payV2
  refine AllLeaves.bind _ fun out => ?_
  cases out with
  | verified grs tail ogv tv => exact .pure (hver grs tail ogv)
  | discrepant piece pv i₁ i₂ => exact narrowDisc_gnr inp hel I G' piece i₁ i₂

open Classical in
lemma exchStage_gnr (g : ℝ) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) :
    AllLeaves GraphNoRefund (I.exchStageV2 inp g G' shNew) := by
  unfold EncFineDecisionInput.exchStageV2
  split_ifs with hk hMne hconn hex
  · unfold EncFineDecisionInput.exchBranchV2 EncFineDecisionInput.exchPayV2
    exact payV2_gnr inp hel I hk _ _ _ _ fun _ _ _ => trivial
  · exact .pure trivial
  · unfold EncFineDecisionInput.graphBranchV2 EncFineDecisionInput.graphPayV2
    exact payV2_gnr inp hel I hk _ _ _ _ fun _ _ _ => graphNoRefund_acctOf _ _ _ _
  · exact .pure trivial
  · exact .pure trivial

open Classical in
lemma priceStage_gnr (c : Fin inp.numCls) (g : ℝ) (G' : Fin k → CakeSlot)
    (shNew : Fin k → Fin k → ℝ) :
    AllLeaves GraphNoRefund (I.priceStageV2 inp c g G' shNew) := by
  unfold EncFineDecisionInput.priceStageV2
  split_ifs with hk hMne hD
  · unfold EncFineDecisionInput.pricePayV2
    exact payV2_gnr inp hel I hk _ _ _ _ fun _ _ _ => trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial

end FineInput

namespace TwoLayouts

variable (L : EncTwoLayoutsV2 n K k)

include hel

open Classical in
lemma a2Outcome_gnr (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) :
    GraphNoRefund (L.a2Outcome inp s R Q Rv Qv) := by
  unfold EncTwoLayouts.a2Outcome
  split_ifs
  · exact graphNoRefund_of_G hel rfl
  · exact graphNoRefund_of_G hel rfl
  · exact graphNoRefund_of_G hel rfl
  · trivial
  · trivial

lemma c3Stage_gnr (I : EncFineDecisionInput n K k) (G' : Fin k → CakeSlot) :
    AllLeaves GraphNoRefund (L.c3Stage inp I G') := by
  unfold EncTwoLayouts.c3Stage
  split
  · refine AllLeaves.map (Q := fun o => ∀ out, o = .done out → GraphNoRefund out)
      (OracleEncBotComplete.allLeaves_of_leaves (leaves_runPropC3Failed inp _
        (acctNR_of_elem (acct := I.savedAcct inp G' (I.poolHeld 0 0)) hel) _ _ _ _ _ _))
      fun o ho => ?_
    cases o with
    | done out => exact ho out rfl
    | declined => trivial
  · exact .pure trivial

variable (hcal : AllLeaves GraphNoRefund L.runCalibrated)
include hcal

omit hcal in
lemma exchRead_gnr (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal shNew : Fin k → Fin k → ℝ) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
    AllLeaves GraphNoRefund (L.exchRead inp w R u RVal shVal shNew xf yf G') := by
  unfold EncTwoLayoutsV2.exchRead
  exact AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ =>
    AllLeaves.bind _ fun _ => FineInput.exchStage_gnr inp hel _ _ _ _

lemma passStage_gnr (w : EncWitness k) (R : CakeSlot) (u : Fin k) (RVal : Fin k → ℝ)
    (kind : AttKind) (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot) :
    AllLeaves GraphNoRefund (L.passStage inp w R u RVal kind xf yf G') := by
  unfold EncTwoLayoutsV2.passStage
  refine AllLeaves.bind _ fun of => AllLeaves.bind _ fun nf => ?_
  split_ifs
  · exact .pure (FineInput.graphNoRefund_savedAcct inp hel _ _ _ _)
  · exact .pure (FineInput.graphNoRefund_savedAcct inp hel _ _ _ _)
  · cases kind with
    | signed => exact exchRead_gnr inp hel L _ _ _ _ _ _ _ _ _
    | calib => exact c3Stage_gnr inp hel L _ _
    | price => exact FineInput.priceStage_gnr inp hel _ _ _ _ _
  · exact hcal

lemma afterMark_gnr (hk : 1 ≤ k) (w : EncWitness k) (xR : ℝ) (u : Fin k) (kind : AttKind)
    (xf yf : Fin n → ℝ) : AllLeaves GraphNoRefund (L.afterMark inp hk w xR u kind xf yf) := by
  unfold EncTwoLayoutsV2.afterMark
  refine AllLeaves.bind _ fun rf => AllLeaves.bind _ fun sf => ?_
  split_ifs with hs hP'
  · exact .pure trivial
  · refine AllLeaves.bind _ fun res => ?_
    cases res with
    | failed t Q wgt i => exact AllLeaves.map' _ fun qf => a2Outcome_gnr inp hel L _ _ _ _ _
    | passed G' => exact passStage_gnr inp hel L hcal _ _ _ _ _ _ _ _
  · exact .pure trivial

lemma markStage_gnr (hk : 1 ≤ k) (wf af : Fin n → ℝ) :
    AllLeaves GraphNoRefund (L.markStage inp hk wf af) := by
  unfold EncTwoLayoutsV2.markStage
  split_ifs with h1
  · exact .pure trivial
  · refine AllLeaves.bind _ fun x => ?_
    split_ifs with hD hbp
    · refine AllLeaves.bind _ fun xf => AllLeaves.bind _ fun yf => ?_
      split_ifs with h2 h3
      · refine .pure ?_
        unfold zDisc
        split_ifs <;> trivial
      · exact .pure trivial
      · refine AllLeaves.bind _ fun y => ?_
        split_ifs
        · exact afterMark_gnr inp hel L hcal hk _ _ _ _ _ _
        · exact afterMark_gnr inp hel L hcal hk _ _ _ _ _ _
    · exact afterMark_gnr inp hel L hcal hk _ _ _ _ _ _
    · exact afterMark_gnr inp hel L hcal hk _ _ _ _ _ _

end TwoLayouts

include hel in
open Classical in
/-- **Every leaf of the last-scale decision table satisfies the invariant**, when the call's
graph is elementary and the calibrated exit satisfies it. -/
theorem runEncBotAuditV2_gnr (L : EncTwoLayoutsV2 n K k)
    (hcal : AllLeaves GraphNoRefund L.runCalibrated) :
    AllLeaves GraphNoRefund (runEncBotAuditV2 inp L) := by
  unfold runEncBotAuditV2
  split_ifs with hzero hk
  · unfold EncTwoLayouts.zeroBranch
    split
    · exact .pure trivial
    · split_ifs
      · exact .pure (graphNoRefund_of_G hel rfl)
      · exact hcal
  · exact AllLeaves.bind _ fun _ => AllLeaves.bind _ fun _ =>
      TwoLayouts.markStage_gnr inp hel L hcal hk _ _
  · exact .pure trivial

end LastScaleTable

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

section LastScaleLay

open LeanCubic.UpperBound.OracleEncBotDebitLay
open LeanCubic.UpperBound.OracleEncBotLayV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The leaf fact of a stage with early outcomes: an early outcome satisfies the invariant, and a
value satisfies `P`. -/
def ErrOK {α : Type} (P : α → Prop) : Except (EnclosedLevelOutcome k) α → Prop
  | .error o => GraphNoRefund o
  | .ok a => P a

lemma leaves_bindD {α β : Type} {t : ExD n k α} {f : α → ExD n k β} {P : β → Prop}
    (ht : Leaves (ErrOK fun _ => True) t) (hf : ∀ a, Leaves (ErrOK P) (f a)) :
    Leaves (ErrOK P) (bindD t f) := by
  unfold bindD
  refine ht.bind fun r hr => ?_
  cases r with
  | error o => exact .pure hr
  | ok a => exact hf a

lemma leaves_okD {α : Type} (t : RWTree n α) : Leaves (ErrOK (k := k) fun _ => True) (okD t) :=
  (Leaves.triv t).map fun _ _ => trivial

/-- The leaf fact of the layout stage: an early outcome satisfies the invariant, and the
calibrated exit of a hand-off satisfies it at every leaf. -/
def LayLeaf : EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k → Prop
  | .inl o => GraphNoRefund o
  | .inr r => Leaves GraphNoRefund r.L.runCalibrated

variable {inp} (hel : inp.G.IsElementary)
include hel

/-- **Every leaf of the calibrated exit satisfies the invariant.** The saved account keeps the
call's graph. -/
theorem leaves_calExit2 {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (D : LD2 k)
    (A : Fin 2 → Fin k → Fin k → ℝ) (M : Fin 2 → Fin k ≃ Fin k)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (c : Fin k → ℝ)
    (front : Fin D.S.numForeground → Fin k) (Dset1 : Finset (Fin k × Fin k))
    (win : Option (OracleEncBotLayV2.WinW k)) :
    Leaves GraphNoRefund (calExit2 inp S D A M fg c front Dset1 win) := by
  classical
  unfold calExit2
  split
  · unfold compExit2
    split_ifs with h
    · exact leaves_payLayout inp _ _ (acctNR_of_elem hel)
    · exact .pure trivial
  · unfold nullExit2
    split_ifs
    · exact .pure trivial
    · exact .pure (graphNoRefund_of_G hel rfl)
  · split_ifs
    · unfold fineExit2
      split_ifs with h
      · exact leaves_payLayout inp _ _ (acctNR_of_elem hel)
      · exact .pure trivial
    · exact .pure trivial
  · exact .pure trivial

omit hel in
lemma leaves_fixStage2 (sv : Fin k → ℝ) (D : LD2 k) :
    Leaves (ErrOK fun _ => True) (fixStage2 inp sv D) := by
  unfold fixStage2
  exact (Leaves.triv _).map fun _ _ => by split_ifs <;> trivial

omit hel in
lemma leaves_modelStage2 (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → OracleEncBotLayV2.FaceRec D.S.numForeground k) :
    Leaves (ErrOK fun _ => True) (modelStage2 inp sv D R FR) := by
  unfold modelStage2
  split_ifs
  · exact (Leaves.triv _).map fun _ _ => by split_ifs <;> trivial
  · exact .pure trivial

omit hel in
lemma leaves_demStage (sv : Fin k → ℝ) (r : EncDebitReady n K k) :
    Leaves (ErrOK fun _ => True) (demStage inp sv r) := by
  unfold demStage
  split_ifs
  · exact (Leaves.triv _).map fun _ _ => by split_ifs <;> trivial
  · split <;> exact .pure trivial
  · exact .pure trivial

/-- **Every leaf of the layout stage after the checks satisfies `LayLeaf`.** Its early outcomes
are discrepancies and dummy completions, and its hand-off carries the calibrated exit. -/
theorem leaves_layStageV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR : Fin 2 → OracleEncBotLayV2.FaceRec S.numForeground k)
    (wlow : Option (OracleEncBotLayV2.WinW k)) :
    Leaves LayLeaf (layStageV2 inp hk sv S fg zc FR wlow) := by
  unfold layStageV2
  refine Leaves.map (P := ErrOK fun r : EncLayV2Ready n K k =>
    Leaves GraphNoRefund r.L.runCalibrated) ?_ fun x hx => ?_
  · refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_fixStage2 _ _) fun _ => ?_
    refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_modelStage2 _ _ _ _) fun _ => ?_
    refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_okD _) fun _ => ?_
    refine leaves_bindD (leaves_demStage _ _) fun _ => ?_
    exact .pure (leaves_calExit2 hel _ _ _ _ _ _ _ _ _)
  · cases x with
    | error o => exact hx
    | ok r => exact hx

omit hel in
lemma leaves_payTreeS (sv : Fin k → ℝ) : Leaves GraphNoRefund (payTreeS inp sv) := by
  unfold payTreeS
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some t => exact .pure trivial
  | none => exact (Leaves.triv _).map fun _ _ => trivial

omit hel in
lemma leaves_armTest (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) :
    Leaves (ErrOK fun _ => True) (armTest inp sv S fg) := by
  unfold armTest
  split_ifs
  · exact .pure trivial
  · exact .pure trivial

/-- **Every leaf after the stock satisfies `LayLeaf`.** -/
theorem leaves_afterStockV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : Leaves LayLeaf (afterStockV2 inp hk sv S) := by
  classical
  unfold afterStockV2
  split_ifs
  all_goals first
    | exact (leaves_payTreeS sv).map fun o ho => ho
    | (refine .pure ?_; trivial)
    | refine (Leaves.triv _).bind fun fgC _ => (leaves_armTest _ _ _).bind fun ra hra => ?_
      cases ra with
      | error o => exact .pure hra
      | ok _ =>
          exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
            (Leaves.triv _).bind fun _ _ => leaves_layStageV2 hel hk sv S _ _ _ _

/-- **Every leaf of the last-scale layout stage satisfies `LayLeaf`.** -/
theorem leaves_runEncDebitLayV2 : Leaves LayLeaf (runEncDebitLayV2 inp) := by
  unfold runEncDebitLayV2
  split_ifs with hm
  · unfold OracleEncBotFull.runEncStock
    refine ((Leaves.triv _).bind fun sv _ => (Leaves.triv _).map
      (Q := fun out : OracleEncBotFull.EncStockOut inp hm.1 hm.2 =>
        ∀ o, out = .inl o → GraphNoRefund o) fun S _ => ?_).bind fun out hout => ?_
    · cases S with
      | inl Wd => intro o ho; cases ho; trivial
      | inr S => intro o ho; cases ho
    · cases out with
      | inl o => exact .pure (hout o rfl)
      | inr q => exact leaves_afterStockV2 hel _ _ _
  · exact .pure trivial

end LastScaleLay

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

section LastScaleRunner

open LeanCubic.UpperBound.OracleEncBotRunnerV2
open LeanCubic.UpperBound.OracleEncBotAuditV2
open LeanCubic.UpperBound.OracleEncBotAuditFrag
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)

variable {n K k : ℕ}

/-- **Every leaf of the last-scale call on sorted titles satisfies the invariant**, when the
call's graph is elementary. The decision table runs on renamed titles, whose graph is elementary
too, and renaming back keeps the invariant. -/
theorem leaves_runSorted {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary) :
    Leaves GraphNoRefund (runSorted inp) := by
  unfold runSorted
  refine (leaves_runEncDebitLayV2 hel).bind fun res hres => ?_
  cases res with
  | inl o => exact .pure hres
  | inr r =>
      have hel' : (relabelTitlesInp (stockOrder k).symm inp).G.IsElementary :=
        relG_elementary_iff.mpr hel
      have hcal : AllLeaves GraphNoRefund
          (relabelEncL (stockOrder k).symm r.L).runCalibrated :=
        allLeaves_of_leaves (hres.map fun o ho => (graphNoRefund_relabelTitlesOut _).mpr ho)
      exact (leaves_of_allLeaves (runEncBotAuditV2_gnr (relabelTitlesInp (stockOrder k).symm inp)
        hel' (relabelEncL (stockOrder k).symm r.L) hcal)).map
        fun o ho => (graphNoRefund_relabelTitlesOut _).mpr ho

/-- **Every leaf of the last-scale runner satisfies the invariant**, when the call's graph is
elementary. -/
theorem leaves_runBot {β : Type} [DecidableEq β] (blk : Fin k → β)
    {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary) :
    Leaves GraphNoRefund (runBot blk inp) := by
  unfold runBot
  exact (leaves_runSorted (relG_elementary_iff.mpr hel)).map
    fun o ho => (graphNoRefund_relabelTitlesOut _).mpr ho

/-- **The enclosed last-scale runner returns no refunds on a graph division.** Every leaf of
`encBotCompleteRunner` satisfies `GraphNoRefund` when the call's graph is elementary. -/
theorem encBot_graphNoRefund {β : Type} [DecidableEq β] (blk : Fin k → β)
    (inp : EnclosedLevelInput n K k) :
    Leaves (fun out => inp.G.IsElementary → GraphNoRefund out)
      (encBotCompleteRunner.run blk inp) := by
  by_cases hel : inp.G.IsElementary
  · exact (leaves_runBot blk hel).mono fun _ h _ => h
  · exact (Leaves.triv _).mono fun _ _ h => absurd h hel

end LastScaleRunner

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseLoop
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseMaster
open LeanCubic.UpperBound.OracleDenseMasterV2
open LeanCubic.UpperBound.OracleDenseMasterV3
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 5: The callback of a dense level, version 4 -/

section Callback

variable {n K k : ℕ}

/-- What every enclosed call of the recursion of version 4 returns: `MasterPost`, and no refunds
on a graph division. -/
def MasterPostV4 (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type} [DecidableEq β] (blk : Fin k → β) (out : EnclosedLevelOutcome k) (q : ℕ) : Prop :=
  OracleDenseMaster.MasterPost C_w V inp blk out q ∧ GraphNoRefund out

/-- A return of the relabelled call, renamed back, has the guarantee of the original call. -/
theorem masterPostV4_relabel {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {β : Type} [DecidableEq β] {blk : Fin k → β}
    (π : Fin k ≃ Fin k) {out : EnclosedLevelOutcome k} {q : ℕ}
    (h : MasterPostV4 C_w V (relabelTitlesInp π inp) (blk ∘ π) out q) :
    MasterPostV4 C_w V inp blk (relabelTitlesOut π out) q :=
  ⟨masterPost_relabel π h.1, (graphNoRefund_relabelTitlesOut π).mpr h.2⟩

end Callback

/-- **One dense level `1 ≤ j ≤ H` on sorted titles, version 4**: `DenseLevelStepRunnerV3`, whose
children return `MasterPostV4`, and which must return `MasterPostV4` itself. -/
structure DenseLevelStepRunnerV4 where
  C_w_step : ℝ
  C_w_step_pos : 0 < C_w_step
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β],
    ((Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)) →
    (Fin k → β) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_step ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → inp.j ≤ GlobalComplexity.levelsH K →
      ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      (j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) →
      (j₀ = inp.j → 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
        inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) →
      (j₀ = inp.j → inp.r_ref = OracleDensePrelim.heavyBuyer inp) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β) {b : ℕ},
        (Finset.univ.image blk).card ≤
          (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b →
        b ≤ GlobalComplexity.levelsH K + 1 →
        ContigBlk (blk ∘ (stockOrder k).symm) →
        ∀ (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
            RWTree n (EnclosedLevelOutcome k)),
          (∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
            c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
            OracleEncBotFull.ActivePublicNotRetained K c →
            (Finset.univ.image blk').card ≤
              (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
            SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c)) →
          SpecDep V (MasterPostV4 C_w V inp blk) (run rec blk inp)

/-! ## Part 6: The depth recursion, version 4

As `runDepthMasterV3`, with `encBotCompleteRunner` at the last scale. Its returns satisfy
`GraphNoRefund` since every enclosed call has an elementary graph (`encBot_graphNoRefund`). -/

section Depth

variable {n K k : ℕ}

open LeanCubic.UpperBound.OracleEncBotRunnerV2 (encBotCompleteRunner)

/-- **A dense level**: the callback on titles relabelled by `π_blk blk`, with the return renamed
back. -/
noncomputable def levelStepMasterV4 (step : DenseLevelStepRunnerV4) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (step.run rec (blk ∘ π_blk blk) (relabelTitlesInp (π_blk blk) inp)).map
    (relabelTitlesOut (π_blk blk))

/-- **The enclosed call at depth `d = H + 1 - j`**: the last-scale runner at `d = 0`, and otherwise
one dense level whose children run at depth `d - 1`. -/
noncomputable def runDepthMasterV4 (step : DenseLevelStepRunnerV4) :
    ℕ → ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)
  | 0 => fun blk inp => encBotCompleteRunner.run blk inp
  | d + 1 => fun blk inp =>
      levelStepMasterV4 step (fun blk' c => runDepthMasterV4 step d blk' c) blk inp

/-- **The depth recursion of version 4.** A valid call at depth `d` meets `MasterPostV4` under the
hypotheses of `runDepthMasterV3_spec`. At the last scale, `encBotCompleteRunner` returns no
refunds on a graph division since the call's graph is elementary. -/
theorem runDepthMasterV4_spec (step : DenseLevelStepRunnerV4) {C_w : ℝ}
    (hCb : encBotCompleteRunner.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) :
    ∀ (d : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → GlobalComplexity.levelsH K + 1 - inp.j = d →
      j₀ ≤ GlobalComplexity.levelsH K → ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      (j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) →
      (j₀ = inp.j → 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
        inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) →
      (j₀ = inp.j → inp.r_ref = OracleDensePrelim.heavyBuyer inp) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β),
        (Finset.univ.image blk).card ≤
          (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) →
        SpecDep V (MasterPostV4 C_w V inp blk) (runDepthMasterV4 step d blk inp) := by
  intro d
  induction d with
  | zero =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub _ _ _ β _ blk hB
      have hj : inp.j = GlobalComplexity.levelsH K + 1 := by have := hinp.j_le; omega
      have hlt : j₀ < inp.j := by omega
      have hs := encBotCompleteRunner.spec C_w hCb V j₀ inp hinp hj hlt (hpub hlt) hcs blk
        (hB.trans (pow_le_Bmax (by omega)))
      exact (OracleDenseFinePrelim.specDep_and_leaves hs (encBot_graphNoRefund blk inp)).mono
        fun out q h => ⟨h.1, h.2 hinp.elementary⟩
  | succ d ih =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub hsp hhv href β _ blk hB
      have hdense : inp.j ≤ GlobalComplexity.levelsH K := by omega
      have hj₀j := hinp.j₀_le
      have hunfold : runDepthMasterV4 step (d + 1) blk inp =
          (step.run (fun blk' c => runDepthMasterV4 step d blk' c) (blk ∘ π_blk blk)
            (relabelTitlesInp (π_blk blk) inp)).map (relabelTitlesOut (π_blk blk)) := rfl
      rw [hunfold]
      refine (step.spec C_w hCs V j₀ (relabelTitlesInp (π_blk blk) inp) (valid_relabel hinp)
        hdense (classSizeInv_relabel_iff.mpr hcs)
        (fun h => activePublicNotRetained_relabel_iff.mpr (hpub h))
        (fun h => by rw [numEdges_relabelTitlesInp]; exact hsp h)
        (fun h => by rw [heavyBuyerDeg_relabelTitlesInp]; exact hhv h)
        (fun h => by rw [heavyBuyer_relabelTitlesInp]; exact href h)
        (blk ∘ π_blk blk) (b := inp.j - j₀) (by rw [card_image_comp_equiv]; exact hB)
        (by omega) (contigBlk_π_blk blk) (fun blk' c => runDepthMasterV4 step d blk' c)
        ?_).map fun out q h => masterPostV4_relabel (π_blk blk) h
      intro blk' c hcj hcv hccs hcpub hcard
      have hcj' : c.j = inp.j + 1 := hcj
      -- A child sits below the root, so the root facts hold vacuously for it.
      have hne : j₀ ≠ c.j := by omega
      refine ih V j₀ c hcv (by omega) hj₀ hccs (fun _ => hcpub) (fun h => absurd h hne)
        (fun h => absurd h hne) (fun h => absurd h hne) blk' ?_
      have he : c.j - j₀ = inp.j - j₀ + 1 := by omega
      rw [he]
      exact hcard

/-- **The genuine root entrance** at level `j₀ = inp.j`, with one block. -/
noncomputable def runRootMasterV4 (step : DenseLevelStepRunnerV4)
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  runDepthMasterV4 step (GlobalComplexity.levelsH K + 1 - inp.j) (fun _ : Fin k => ()) inp

/-- **The root call** returns a verified outcome with `HeldBound`, given the three root facts. -/
theorem runRootMasterV4_spec (step : DenseLevelStepRunnerV4)
    {C_w : ℝ} (hCb : encBotCompleteRunner.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w)
    (hCh : C_w_h1_ext ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hroot : inp.j = j₀) (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hsparse : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hheavy : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ HeldBound C_w inp out)
      (runRootMasterV4 step inp) := by
  have hB : (Finset.univ.image (fun _ : Fin k => ())).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) := by
    rw [hroot, Nat.sub_self, pow_zero]
    exact (Finset.card_le_univ _).trans (by simp)
  refine (runDepthMasterV4_spec step hCb hCs _ V j₀ inp hinp rfl hj₀H
    (classSizeInv_root hinp hroot) (fun h => absurd h (by omega)) (fun _ => hsparse)
    (fun _ => hheavy) (fun _ => href) (fun _ : Fin k => ()) hB).mono
      fun out q ⟨⟨hv, hfrag, hE⟩, _⟩ => ⟨hv, ?_⟩
  cases out with
  | earlyDivision acct kind =>
      exact heldBound_of_denseOutFrag2_root hCh hinp hroot kind hv.2.1.G_div_sub hfrag
        (hE acct kind rfl)
  | completed g M => trivial
  | continued g T G' M' A => trivial
  | discrepancy D i₁ i₂ => trivial

end Depth

/-! ## Part 7: The dense root entrance, the trial oracle and the cubic bound

As Parts 4 and 5 of `OracleDenseMasterV3`, with the root call of Part 6. -/

section DenseRoot

variable {n K k : ℕ}

/-- The constants that every callback accepts, the root constant, and `128^4`. -/
noncomputable def innerCwV4 (step : DenseLevelStepRunnerV4)
    (ds : DirectSparseRunner) : ℝ :=
  max (max OracleEncBotRunnerV2.C_w_bot step.C_w_step) (max ds.C_w_ds (max C_w_h1_ext (128 ^ 4)))

variable (step : DenseLevelStepRunnerV4) (ds : DirectSparseRunner)

lemma le_innerCwV4_bot : OracleEncBotRunnerV2.encBotCompleteRunner.C_w_bot ≤ innerCwV4 step ds :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_innerCwV4_step : step.C_w_step ≤ innerCwV4 step ds :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_innerCwV4_ds : ds.C_w_ds ≤ innerCwV4 step ds :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma le_innerCwV4_h1 : C_w_h1_ext ≤ innerCwV4 step ds :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma le_innerCwV4_const : (128 : ℝ) ^ 4 ≤ innerCwV4 step ds :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **The dense root entrance** at level `j₀`, as `denseRootMasterV2`, with the reference buyer
`rootHeavyBuyer K j₀ G hk` and the root call of Part 3. -/
noncomputable def denseRootMasterV4 (j₀ : ℕ) (hk : 0 < k) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  (OracleBridge.tightenEntranceShortfall TK.c_gap_trial (rootHeavyBuyer K j₀ G hk) buyers G bank
    bankVals scores M₀).bind fun r =>
  match r with
  | .early o => .pure o
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      (OracleDenseLoop.relabel (fun a => buyers a) (TK.liftToChart remBank₀ remBankVals₀
        (runRootMasterV4 step
          (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk) remBankVals₀ scores₀ M_opt)))).bind
        fun out =>
        (convertRoot buyers G (rootHeavyBuyer K j₀ G hk) remBank₀ remBankVals₀ scores₀ M_opt
          out).map (OracleBridge.prependOutcome x₀ preGrants₀)

/-- **The dense root entrance is a genuine trial** with `C_w = 8 C_in`, as
`denseRootMasterV2_spec`. The root call receives the sparsity fact from the choice of `j₀`, and
the other two root facts from the choice of the reference buyer. -/
theorem denseRootMasterV4_spec (q_small : ℕ)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {bankVals : Fin k → List ℝ}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {j₀ : ℕ} (hk0 : 0 < k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K) (hj₀ : 1 ≤ j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwV4 step ds) q_small V buyers inPB inPT G bank scores)
      (denseRootMasterV4 step j₀ hk0 buyers inPB inPT G bank bankVals scores M₀) := by
  set C := innerCwV4 step ds with hCdef
  have hC4 := le_innerCwV4_const step ds
  rw [← hCdef] at hC4
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC4
  have hC8000 : 8000 ≤ C := le_trans (by norm_num) hC4
  have hk2 : 2 ≤ k := by have := two_le_K_0_cutoff TK.C_star_trial; omega
  have hGK := numEdges_le_sq (G := G) hk
  have hkG : (k : ℝ) ≤ (G.numEdges : ℝ) := by
    exact_mod_cast OracleBridge.card_le_numEdges_of_perfectMatching hent.matching
  have hK2pos : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hnotsmall : ¬ K < K_0_cutoff TK.C_star_trial := not_lt.mpr hK
  have hW1 : GlobalComplexity.trialW (8 * C) K 1 = 8 * C * (K : ℝ) ^ 2 :=
    GlobalComplexity.trialW_one _ K
  have hL := levelWorkBudget_le_sq hC0 K j₀
  have hLW := levelWorkBudget_le_trialW hC0 K j₀
  have h16 := sixteen_mul_le_trialW hC8000 hsparse
  have hLnn := levelWorkBudget_nonneg hC0 K j₀
  unfold denseRootMasterV4
  refine (SpecDep.of_spec (OracleBridge.tightenEntranceShortfall_spec (c_r := TK.c_r_trial)
    (C_ref := TK.C_ref_trial) (C_atom := 10) V (rootHeavyBuyer K j₀ G hk0) buyers G bank bankVals
    scores M₀ (by unfold TK.c_gap_trial; norm_num) (by norm_num) hent.bank_valid hent.bankVals_eq
    hent.bank_pos hent.matching hent.shortfall)).bind ?_
  rintro r m₁ ⟨hr, hm₁⟩
  have hm₁' : (m₁ : ℝ) ≤ 12 * (G.numEdges : ℝ) := by exact_mod_cast hm₁
  cases r with
  | early o =>
      obtain ⟨hsem, hnc⟩ := hr
      refine .pure ?_
      rw [TrialValid, OracleBridge.TrialOutcome.valid_iff]
      refine ⟨hsem, OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ o hnc
        (fun h => absurd h hnotsmall) fun _ => ?_⟩
      rw [hW1]
      push_cast
      nlinarith
  | tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      obtain ⟨hS, hrv, hM, hpos, hshort⟩ := hr
      have hB := hS.rem_valid
      have hinpV := rootInput_valid (V := V) (buyers := buyers) (inPB := inPB) (inPT := inPT)
        (r₀ := rootHeavyBuyer K j₀ G hk0) hK hK2 hk hj₀ hj₀H hdense hsparse hent.elementary hM hB
        hrv hpos hshort
      have href := rootInput_r_ref_eq_heavyBuyer (K := K) j₀ inPB inPT G hk0 remBankVals₀ scores₀
        M_opt
      have hheavy := rootHeavyBuyer_deg hinpV hj₀H href
      have henc := runRootMasterV4_spec step (le_innerCwV4_bot step ds)
        (le_innerCwV4_step step ds) (le_innerCwV4_h1 step ds)
        (rootVals V buyers remBank₀) j₀ _ hinpV rfl hj₀H hsparse hheavy href
      have hspec := henc.to_spec (P := fun out => out.Sem C (rootVals V buyers remBank₀)
          (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk0) remBankVals₀ scores₀ M_opt) ∧
          HeldBound C (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk0) remBankVals₀ scores₀
            M_opt) out)
        (Q := ⌊levelWorkBudget C K j₀⌋₊) fun out q h =>
          ⟨⟨h.1.2, h.2⟩, Nat.le_floor h.1.1⟩
      have hlift := TK.liftToChart_spec (fun a => V (buyers a)) remBank₀ remBankVals₀ hB hrv hspec
      have hrel := OracleDenseLoop.relabel_spec (V := V) (fun a => buyers a) hlift
      refine (SpecDep.of_spec hrel).bind ?_
      rintro out m₂ ⟨⟨hsem, hheld⟩, hm₂⟩
      have hm₂' : (m₂ : ℝ) ≤ 3 * levelWorkBudget C K j₀ := by
        have h1 : (m₂ : ℝ) ≤ ((3 * ⌊levelWorkBudget C K j₀⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm₂
        have h2 : (⌊levelWorkBudget C K j₀⌋₊ : ℝ) ≤ levelWorkBudget C K j₀ := Nat.floor_le hLnn
        push_cast at h1
        linarith
      have hshortτ : ∀ a, G.rowShortfall scores₀ M_opt a ≤
          tauParam k * (V (buyers a)).val remBank₀.toSet := fun a =>
        (hshort a).trans (mul_le_mul_of_nonneg_right
          (OracleBridge.tau_0_tol_le_tauParam (by omega)) ((V (buyers a)).val_nonneg _))
      cases out with
      | completed grants M_fin =>
          refine SpecDep.map
            (postA := fun o m => o = .completion (completionCharts remBank₀
              (rootHeavyBuyer K j₀ G hk0) grants) M_fin ∧ m = 0)
            (.pure ⟨rfl, rfl⟩) fun o m₃ ⟨ho, hm₃⟩ => ?_
          subst hm₃ ho
          refine finish_root hS (convert_completed_spec hB hsem)
            (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
              (fun _ _ _ _ _ _ h => by simp at h) (fun h => absurd h hnotsmall) fun _ => ?_)
          rw [hW1]
          push_cast
          nlinarith
      | continued grants tail G' M' newA =>
          have hchain := hsem.2.2.2.2.2.2.2.2
          refine (convert_continued_spec hK hK2 hk hj₀ (by omega) hB hrv hsem).map
            fun o m₃ ⟨ho, ⟨grs, tl, tv, hoeq⟩, hm₃⟩ => ?_
          refine finish_root hS ho ?_
          rw [hoeq]
          refine ⟨fun h => absurd h hnotsmall, fun _ => ?_⟩
          obtain ⟨charge, hcharge, hch⟩ := hchain
          refine ⟨8 * charge, ?_, chain_scale 8 hch⟩
          have hm₃' : (m₃ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm₃
          push_cast
          have hWc : GlobalComplexity.trialW C K j₀ ≤ charge := hcharge
          nlinarith
      | earlyDivision acct kind =>
          obtain ⟨hcost, hatoms⟩ := hheld
          refine (convert_division_spec hk2 hK2 hj₀ hB hrv hsem hatoms).map
            fun o m₃ ⟨ho, hnc, hm₃⟩ => ?_
          refine finish_root hS ho (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
            hnc (fun h => absurd h hnotsmall) fun _ => ?_)
          have hm₃' : (m₃ : ℝ) ≤ (accountReadCost acct : ℝ) := by exact_mod_cast hm₃
          have hcost' : (accountReadCost acct : ℝ) ≤ levelWorkBudget C K j₀ := hcost
          rw [hW1]
          push_cast
          nlinarith
      | discrepancy D i₁ i₂ =>
          refine (convert_discrepancy_spec hB hrv hM hpos hshortτ hsem).map
            fun o m₃ ⟨ho, hnc, hm₃⟩ => ?_
          refine finish_root hS ho (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
            hnc (fun h => absurd h hnotsmall) fun _ => ?_)
          have hm₃' : (m₃ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm₃
          rw [hW1]
          push_cast
          nlinarith

end DenseRoot

/-! ## Part 5: The trial oracle and the cubic upper bound -/

section Master

variable (step : DenseLevelStepRunnerV4)

open Classical in
/-- The genuine trial, as `oracleRunMasterV2`, with the dense root of Part 4. -/
noncomputable def oracleRunMasterV4 (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : RWTree n (TrialOutcome k) :=
  if K < K_0_cutoff TK.C_star_trial then sm.run buyers inPB inPT G bank bankVals scores M₀
  else if hsp : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) then
    ds.run buyers inPB inPT G bank bankVals scores M₀
  else if hk : 0 < k then
    denseRootMasterV4 step
      (Nat.find (⟨_, not_le.mp hsp⟩ :
        ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)))
      hk buyers inPB inPT G bank bankVals scores M₀
  else .pure (.completion (fun _ => Chart.empty) (Equiv.refl _))

theorem oracleRunMasterV4_spec (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hK2 : K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k)
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwV4 step ds) sm.q_small V buyers inPB inPT G bank scores)
      (oracleRunMasterV4 step sm ds buyers inPB inPT G bank bankVals scores M₀) := by
  classical
  unfold oracleRunMasterV4
  by_cases hK : K < K_0_cutoff TK.C_star_trial
  · simp only [hK, ↓reduceIte]
    exact sm.spec _ V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hent
  · simp only [hK, ↓reduceIte]
    have hK' : K_0_cutoff TK.C_star_trial ≤ K := not_lt.mp hK
    by_cases hsp : (G.numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
    · simp only [hsp, ↓reduceDIte]
      have hC : ds.C_w_ds ≤ 8 * innerCwV4 step ds := by
        have h1 := le_innerCwV4_ds step ds
        have h2 := le_innerCwV4_const step ds
        linarith
      exact ds.spec _ hC sm.q_small V buyers inPB inPT G bank bankVals scores M₀ hK' (hK2 hK')
        hkK hsp hent
    · simp only [hsp, ↓reduceDIte]
      have hk0 : 0 < k := by omega
      simp only [hk0, ↓reduceDIte]
      set h : ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ) := ⟨_, not_le.mp hsp⟩
      have hspec := Nat.find_spec h
      have hle : Nat.find h ≤ GlobalComplexity.levelsH K := Nat.find_min' h (not_le.mp hsp)
      have hGK := numEdges_le_sq (G := G) hkK
      have hpos : 1 ≤ Nat.find h := by
        by_contra h0
        have h0' : Nat.find h = 0 := by omega
        rw [h0'] at hspec
        have hA0 : GlobalComplexity.budgetA K 0 = (K : ℝ) ^ 2 := by
          simp [GlobalComplexity.budgetA, GlobalComplexity.scaleT_zero]
        rw [hA0] at hspec
        have : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
        linarith
      have hprev : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (Nat.find h - 1) :=
        not_lt.mp (Nat.find_min h (by omega))
      exact denseRootMasterV4_spec step ds sm.q_small hk0 hK' (hK2 hK') hkK hpos hle
        hspec hprev hent

/-- **The genuine trial oracle** from given last-scale runners and the two callbacks, with the
constants of `assembleMasterTrialOracleWithV2`. -/
noncomputable def assembleMasterTrialOracleWithV4 (sm : SmallSubtreeRunner)
    (ds : DirectSparseRunner) : GenuineTrialOracle where
  C_star := TK.C_star_trial
  C_w := 8 * innerCwV4 step ds
  c_ord := TK.c_ord_trial
  c_sp := TK.c_sp_trial
  q_small := sm.q_small
  c_r := TK.c_r_trial
  c_gap := TK.c_gap_trial
  C_ref := TK.C_ref_trial
  C_atom := 10
  C_star_pos := by unfold TK.C_star_trial; norm_num
  C_w_pos := by
    have := le_innerCwV4_const step ds
    linarith
  c_ord_pos := TK.c_ord_trial_pos
  c_sp_pos := TK.c_sp_trial_pos
  c_sp_le_one := by unfold TK.c_sp_trial; norm_num
  run := fun buyers inPB inPT G bank bankVals scores M₀ =>
    oracleRunMasterV4 step sm ds buyers inPB inPT G bank bankVals scores M₀
  spec := fun V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK hK2 hbank hbvals hpos helem
      hM hshort =>
    oracleRunMasterV4_spec step sm ds V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK
      hK2 ⟨hbank, hbvals, hpos, helem, hM, hshort⟩

/-- **The genuine trial oracle** from the two callbacks, with the last-scale runners of
`OracleLastRunners`. -/
noncomputable def assembleMasterTrialOracleV4 : GenuineTrialOracle :=
  assembleMasterTrialOracleWithV4 step OracleLastRunners.smallSubtreeRunner
    OracleLastRunners.directSparseRunner

@[simp]
lemma c_r_assembleMasterTrialOracleV4 : (assembleMasterTrialOracleV4 step).c_r = 84 := by
  show TrialToolkit.TK.c_r_trial = 84
  unfold TrialToolkit.TK.c_r_trial
  rfl

@[simp]
lemma c_gap_assembleMasterTrialOracleV4 :
    (assembleMasterTrialOracleV4 step).c_gap = 19000 := by
  show TrialToolkit.TK.c_gap_trial = 19000
  unfold TrialToolkit.TK.c_gap_trial
  rfl

@[simp]
lemma C_ref_assembleMasterTrialOracleV4 : (assembleMasterTrialOracleV4 step).C_ref = 4 := rfl

@[simp]
lemma C_atom_assembleMasterTrialOracleV4 :
    (assembleMasterTrialOracleV4 step).C_atom = 10 := rfl

@[simp]
lemma planBetaExp_assembleMasterTrialOracleV4 :
    planBetaExp (assembleMasterTrialOracleV4 step) = 19104 := by
  rw [planBetaExp, c_r_assembleMasterTrialOracleV4, c_gap_assembleMasterTrialOracleV4]

/-- `OracleDivision.physicalDivisionOracle`, retyped with the parameters that
`cubic_upper_bound_from_oracles` expects for the assembled trial oracle. -/
noncomputable def masterDivisionOracleV4 :
    PhysicalDivisionOracle (assembleMasterTrialOracleV4 step).c_r
      (planBetaExp (assembleMasterTrialOracleV4 step))
      (assembleMasterTrialOracleV4 step).C_ref
      (assembleMasterTrialOracleV4 step).C_atom :=
  OracleMasterGlue.PhysicalDivisionOracle.congr (c_r_assembleMasterTrialOracleV4 step).symm
    (planBetaExp_assembleMasterTrialOracleV4 step).symm
    (C_ref_assembleMasterTrialOracleV4 step).symm
    (C_atom_assembleMasterTrialOracleV4 step).symm OracleDivision.physicalDivisionOracle

end Master

/-- **The `O(n^3)` upper bound from one dense level of version 4.** Given one dense level that may
assume `GraphNoRefund` of its children's returns and must return it itself, there is a constant
`C` such that for every `n ≥ 1` some Robertson–Webb protocol on `n` buyers runs within `C n^3`
queries. The last scale is `encBotCompleteRunner`. -/
theorem cubic_upper_bound_of_v4_step (step : DenseLevelStepRunnerV4) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  cubic_upper_bound_from_oracles (assembleMasterTrialOracleV4 step)
    (masterDivisionOracleV4 step)

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseLoop
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseMaster
open LeanCubic.UpperBound.OracleDenseMasterV2
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

/-! ## Part 8: The two layouts of a dense level

As `runChildLoops_spec`, with children that return `MasterPostV4`: every child return of the two
layouts satisfies `GraphNoRefund`. -/

section ChildLoops

variable {n K k : ℕ}

/-- **The two layouts, followed by any continuation**, as `runChildLoops_spec`, for children
meeting `MasterPostV4`. The continuation may also use that every child return of both layouts
satisfies `GraphNoRefund`. -/
theorem runChildLoopsV4_spec {C_w : ℝ} (hCw : 128 ^ 4 ≤ C_w) {V : Fin n → CakeValuation}
    {j₀ : ℕ} {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    (hcls : ∀ a, ClassSizeInv K (st.layout a).child)
    (hpub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (st.layout a).child)
    {γ : Type} {Q : γ → ℕ → Prop}
    (cont : List (ChildStep n K k) → List (ChildStep n K k) → RWTree n γ)
    (hcont : ∀ (L₀ L₁ : List (ChildStep n K k)) (m : ℕ),
      (m : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ChildrenOK C_w j₀ V inp blk st (pairSteps L₀ L₁) →
      (∀ a, ∀ t ∈ pairSteps L₀ L₁ a, GraphNoRefund t.out) →
      SpecDep V (fun x q => Q x (m + q)) (cont L₀ L₁)) :
    SpecDep V Q
      ((runOneLayoutLoop (rec (refineBlk inp.G (st.layout 0).child.reader blk)) inp
          (st.layout 0).child).bind fun L₀ =>
        (runOneLayoutLoop (rec (refineBlk inp.G (st.layout 1).child.reader blk)) inp
          (st.layout 1).child).bind fun L₁ =>
          cont L₀ L₁) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL1 := levelWorkBudget_nonneg hCw0 K (inp.j + 1)
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hsplit := levelWorkBudget_split C_w K hj1
  have hchild : ∀ a : Fin 2, ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 →
      c.Valid j₀ V → LoopI K c →
      SpecDep V (fun out q => out.Valid C_w V c q ∧
        (ChildP K inp.j (refineBlk inp.G (st.layout a).child.reader blk) c out ∧
          GraphNoRefund out))
        (rec (refineBlk inp.G (st.layout a).child.reader blk) c) := by
    intro a c hcj hcv hI
    have hcard := card_image_refineBlk_le_pow hinp.K_cutoff hinp.k_le (hcls a) inp.G blk hBb
    refine (hrec _ c hcj hcv hI.1 hI.2 hcard).mono fun out q ⟨⟨h1, h2, h3⟩, hg⟩ =>
      ⟨h1, ⟨?_, ?_⟩, hg⟩
    · rw [hcj] at h2; exact h2
    · intro acct kind h
      have := h3 acct kind h
      rwa [hcj] at this
  have hloop : ∀ a : Fin 2, SpecDep V (fun L m =>
      ((LayoutRecord.Valid C_w j₀ V inp (st.layout a).child L ∧
        (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
        ∀ s ∈ L, (ChildP K inp.j (refineBlk inp.G (st.layout a).child.reader blk) s.input s.out ∧
          GraphNoRefund s.out)) ∧
      ∀ s ∈ L, (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
      (runOneLayoutLoop (rec (refineBlk inp.G (st.layout a).child.reader blk)) inp
        (st.layout a).child) :=
    fun a => runOneLayoutLoop_shrink _ (hst.child_frame a).2.2.2
      (runOneLayoutLoop_spec_inv hCw0 _ hinp hdense (LoopI K)
        (fun c out => ChildP K inp.j (refineBlk inp.G (st.layout a).child.reader blk) c out ∧
          GraphNoRefund out) loopI_next (hchild a)
        (loopInv_start hinp hst a) ⟨hcls a, hpub a⟩)
  refine (hloop 0).bind ?_
  rintro L₀ m₂ ⟨⟨⟨hL₀, hm₂⟩, hP₀⟩, hS₀⟩
  refine (hloop 1).bind ?_
  rintro L₁ m₃ ⟨⟨⟨hL₁, hm₃⟩, hP₁⟩, hS₁⟩
  have hch : ChildrenOK C_w j₀ V inp blk st (pairSteps L₀ L₁) :=
    { record := forall_pairSteps (Q := fun a L => LayoutRecord.Valid C_w j₀ V inp
        (st.layout a).child L) hL₀ hL₁
      frag := forall_pairSteps (Q := fun a L => ∀ t ∈ L, DenseOutFrag2 K (inp.j + 1)
        t.input.G t.input.reader (refineBlk inp.G (st.layout a).child.reader blk) t.out)
        (fun t ht => (hP₀ t ht).1.1) (fun t ht => (hP₁ t ht).1.1)
      Elen := forall_pairSteps (Q := fun a L => ∀ t ∈ L, ∀ acct kind,
        t.out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K (inp.j + 1))
        (fun t ht => (hP₀ t ht).1.2) (fun t ht => (hP₁ t ht).1.2)
      shrink := forall_pairSteps (Q := fun a L => ∀ t ∈ L,
        (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
          GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) hS₀ hS₁ }
  have hg : ∀ a, ∀ t ∈ pairSteps L₀ L₁ a, GraphNoRefund t.out :=
    forall_pairSteps (Q := fun _ L => ∀ t ∈ L, GraphNoRefund t.out)
      (fun t ht => (hP₀ t ht).2) (fun t ht => (hP₁ t ht).2)
  have hm : ((m₂ + m₃ : ℕ) : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    push_cast
    linarith
  refine (hcont L₀ L₁ (m₂ + m₃) hm hch hg).mono fun x q h => ?_
  simpa only [Nat.add_assoc] using h

/-- **The children of both layouts return no refunds on a graph division**, as
`runChildLoops_pair_spec`, for children meeting `MasterPostV4`. -/
theorem childrenOK_graphNoRefund {C_w : ℝ} (hCw : 128 ^ 4 ≤ C_w) {V : Fin n → CakeValuation}
    {j₀ : ℕ} {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    (hcls : ∀ a, ClassSizeInv K (st.layout a).child)
    (hpub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (st.layout a).child) :
    SpecDep V (fun p m => (m : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ChildrenOK C_w j₀ V inp blk st (pairSteps p.1 p.2) ∧
        ∀ a, ∀ t ∈ pairSteps p.1 p.2 a, GraphNoRefund t.out)
      (runChildLoops rec blk inp st) :=
  runChildLoopsV4_spec hCw rec hinp hdense blk hBb hrec hst hcls hpub
    (fun L₀ L₁ => .pure (L₀, L₁)) fun _ _ m hm hch hg => .pure ⟨by simpa using hm, hch, hg⟩

/-- A child of `MasterPostV4` meets `MasterPost`. -/
lemma hrec_masterPost {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {β : Type} [DecidableEq β]
    {rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)}
    {inp : EnclosedLevelInput n K k} {b : ℕ}
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c)) :
    ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c) :=
  fun blk' c h1 h2 h3 h4 h5 => (hrec blk' c h1 h2 h3 h4 h5).mono fun _ _ h => h.1

end ChildLoops

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

/-! ## Part 9: The settlement on a held chart, and the audit on recut grants

A kept child outcome is a proposal. Its held chart and graph satisfy the invariant
(`PropNR`) when the child's return does, and the settlement keeps them or divides on the call's
graph. -/

section Settle

open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseAuditG3

variable {n K k : ℕ}

/-- The invariant on a proposal: its held chart has no refunds when its graph is not elementary. -/
def PropNR (p : Proposal k) : Prop :=
  ¬ p.graph.IsElementary → ∀ e ∈ p.held, ∀ l, e.refund l = 0

lemma propNR_cont (T : CakeSlot) (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k) :
    PropNR (.cont T G' M') := by
  intro _ e he l
  rw [show (Proposal.cont T G' M').held = [plainSlot T] from rfl, List.mem_singleton] at he
  subst he
  rfl

lemma graphNoRefund_tailAccount (fg : Fin k → List CakeSlot) (T : CakeSlot)
    (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k) (kind : EnclosedDivKind k) :
    GraphNoRefund (.earlyDivision (tailAccount fg T G' M') kind) := by
  refine graphNoRefund_of_zero fun e he l => ?_
  rw [show (tailAccount fg T G' M').E = [plainSlot T] from rfl, List.mem_singleton] at he
  subst he
  rfl

/-- **A passed settlement keeps the invariant of the kept proposal.** -/
lemma passOutcome_gnr (inp : EnclosedLevelInput n K k) (fg' : Fin k → List CakeSlot)
    (sE : Fin k → ℝ) (newA : Fin k → Fin k → ℝ) {p : Proposal k} (hp : PropNR p) :
    GraphNoRefund (passOutcome inp fg' sE newA p) := by
  classical
  cases p with
  | cont T G' M' =>
      dsimp only [passOutcome]
      split_ifs <;> trivial
  | div E G_div M kind => exact hp

/-- **A failed settlement divides on the call's graph.** -/
lemma leaves_failTree {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
    (fg : Fin k → List CakeSlot) (held : List (TK.WeightedSlot (Fin k))) (M : Fin k ≃ Fin k)
    (sE : Fin k → ℝ) (Cs : CakeSlot) (cC : Fin k → ℝ) (ib lb r : Fin k) (g : Fin k → CakeSlot) :
    Leaves GraphNoRefund (failTree inp fg held M sE Cs cC ib lb r g) := by
  classical
  unfold failTree
  split_ifs <;> first
    | exact .pure (graphNoRefund_of_G hel rfl)
    | exact .eval fun gv => .pure (graphNoRefund_of_G hel rfl)

/-- **Every leaf of the settlement on a held chart satisfies the invariant**, when the call's
graph is elementary and the kept proposal satisfies it. -/
theorem settleReserveOnHeld_graphNoRefund {inp : EnclosedLevelInput n K k}
    (hel : inp.G.IsElementary) (R : Restored k) (hR : PropNR R.prop) :
    Leaves GraphNoRefund (settleReserveOnHeld inp R) := by
  unfold settleReserveOnHeld
  refine (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | ok gr => exact (Leaves.triv _).map fun _ _ => passOutcome_gnr inp _ _ _ hR
  | failed Cs cC ib lb r g => exact leaves_failTree hel _ _ _ _ _ _ _ _ _ _

/-- The same for the settlement in a given order. -/
theorem settleReserveOnHeldOrd_graphNoRefund {inp : EnclosedLevelInput n K k}
    (hel : inp.G.IsElementary) (pos : Fin k ≃ Fin k) (R : Restored k) (hR : PropNR R.prop) :
    Leaves GraphNoRefund (OracleDenseF1Complete.settleReserveOnHeldOrd inp pos R) := by
  unfold OracleDenseF1Complete.settleReserveOnHeldOrd
  refine (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | ok gr => exact (Leaves.triv _).map fun _ _ => passOutcome_gnr inp _ _ _ hR
  | failed Cs cC ib lb r g => exact leaves_failTree hel _ _ _ _ _ _ _ _ _ _

end Settle

section F1Core

open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Complete

variable {n K k : ℕ}

/-- **The kept proposal of a child step satisfies the invariant** when the child's return does. A
tiny tail is carved into plain slots. -/
lemma keptProp_propNR {t : ChildStep n K k} (ht : GraphNoRefund t.out) {p : Proposal k}
    (hp : keptProp t = some p) : PropNR p := by
  unfold keptProp at hp
  split at hp
  · cases hp
    exact propNR_cont _ _ _
  · rename_i acct kind hout
    cases hp
    rw [hout] at ht
    exact ht
  · cases hp
    intro _ e he l
    simp only [OracleDenseF1Transfer.tailProp, Proposal.held, OracleDenseF1Transfer.carveE,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl
  · cases hp

/-- **Every outcome of an ordered restoration satisfies the invariant**, when the call's graph is
elementary and the kept proposal satisfies it. The restoration keeps the held chart and the
graph. -/
theorem leaves_restoreAndSettleOrd {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
    (pos : Fin k ≃ Fin k) (len : ℕ) (fg : Fin k → List CakeSlot) (pre : Fin k → Fin k → ℝ)
    (fresh : Fin k → List CakeSlot) (C : Option CakeSlot) {p : Proposal k} (hp : PropNR p) :
    Leaves (fun o => ∀ out, o = some out → GraphNoRefund out)
      (restoreAndSettleOrd inp pos len fg pre fresh C p) := by
  unfold restoreAndSettleOrd
  refine (Leaves.triv _).bind fun o _ => ?_
  split_ifs
  · split
    · rename_i p' hkeep
      obtain ⟨hh, hg, -⟩ := keepProp_shape hkeep
      have hp' : PropNR p' := by
        intro hne
        rw [hh]
        exact hp (hg ▸ hne)
      exact (settleReserveOnHeldOrd_graphNoRefund hel pos _ hp').map fun out hout o ho => by
        cases ho; exact hout
    · exact .pure fun _ h => nomatch h
  · exact .pure fun _ h => nomatch h

/-- **Every outcome of the restoration of a layout satisfies the invariant**, when the call's
graph is elementary and the layout's last child return satisfies it. -/
theorem leaves_settleRecut {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (pos : Fin k ≃ Fin k)
    (a : Fin 2) {steps : List (ChildStep n K k)} (hs : ∀ t ∈ steps, GraphNoRefund t.out)
    (recut : Fin k → List CakeSlot) :
    Leaves (fun o => ∀ out, o = some out → GraphNoRefund out)
      (settleRecut inp st ext pos a steps recut) := by
  unfold settleRecut
  split
  · rename_i t ht
    split
    · rename_i p hp
      exact leaves_restoreAndSettleOrd hel pos _ _ _ _ _
        (keptProp_propNR (hs t (List.mem_of_getLast? ht)) hp)
    · exact .pure fun _ h => nomatch h
  · exact .pure fun _ h => nomatch h

/-- A lifted discrepancy divides on the entrance account, on the call's graph. -/
theorem leaves_liftRecordDiscrepancy {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
    (steps : List (ChildStep n K k)) :
    Leaves (fun o => ∀ out, o = some out → GraphNoRefund out)
      (liftRecordDiscrepancy inp steps) := by
  classical
  have hgap : ∀ (X : CakeSlot) (sh : Fin k → ℝ) out, gapPick inp X sh = some out →
      GraphNoRefund out := by
    intro X sh out h
    unfold gapPick at h
    split_ifs at h
    cases h
    exact graphNoRefund_of_G hel rfl
  unfold liftRecordDiscrepancy
  split
  · split
    · unfold liftChildDiscrepancy
      refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
        (Leaves.triv _).map fun _ _ out hout => ?_
      cases h : gapPick inp _ _ with
      | some o =>
          rw [h, Option.orElse_some] at hout
          cases hout
          exact hgap _ _ _ h
      | none =>
          rw [h, Option.orElse_none] at hout
          exact hgap _ _ _ hout
    · exact .pure fun _ h => nomatch h
  · exact .pure fun _ h => nomatch h

/-- **Every outcome of the audit stages on recut grants satisfies the invariant**, when the call's
graph is elementary and every child return of both layouts satisfies it. -/
theorem runDenseF1Core_graphNoRefund {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
    (ho : PrelimHandOff n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    {steps : Fin 2 → List (ChildStep n K k)} (hs : ∀ a, ∀ t ∈ steps a, GraphNoRefund t.out) :
    Leaves (fun r => ∀ out, r = .inl out → GraphNoRefund out)
      (runDenseF1Core inp ho blk steps) := by
  unfold runDenseF1Core
  refine (leaves_liftRecordDiscrepancy hel _).bind fun o₀ h₀ => ?_
  cases o₀ with
  | some out => exact .pure fun o h => by cases h; exact h₀ out rfl
  | none =>
      refine (leaves_liftRecordDiscrepancy hel _).bind fun o₁ h₁ => ?_
      cases o₁ with
      | some out => exact .pure fun o h => by cases h; exact h₁ out rfl
      | none =>
          refine (Leaves.triv _).bind fun recut _ => ?_
          refine (leaves_settleRecut hel _ _ _ _ (hs _) _).bind fun r₁ h₂ => ?_
          cases r₁ with
          | some out => exact .pure fun o h => by cases h; exact h₂ out rfl
          | none =>
              refine (leaves_settleRecut hel _ _ _ _ (hs _) _).map fun r₂ h₃ => ?_
              cases r₂ with
              | some out => exact fun o h => by cases h; exact h₃ out rfl
              | none => exact fun o h => nomatch h

end F1Core

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

/-! ## Part 10: The fine preliminary stage

Its only division is the pruning exit on the entry account, which holds the working slot and the
reserve with zero refund rates. -/

section Prelim

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDensePrelimFull
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseC2Prelim (stockP)

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The leaf fact of version 2: a returned outcome satisfies the invariant. -/
def V2Done : V2Outcome n K k → Prop
  | .done out => GraphNoRefund out
  | .ready _ => True

/-- The leaf fact of the fine stage: a returned outcome satisfies the invariant. -/
def FineDone : FinePrelimOutcome n K k → Prop
  | .done out => GraphNoRefund out
  | .ready _ => True

lemma graphNoRefund_entryAccount (fs : FullPrelimState n K k) (a : Fin 2)
    (G : BipOpenGraph (Fin k) (Fin k)) (kind : EnclosedDivKind k) :
    GraphNoRefund (.earlyDivision (fs.entryAccount a G) kind) := by
  refine graphNoRefund_of_zero fun e he l => ?_
  obtain ⟨S, _, rfl⟩ := List.mem_map.mp he
  rfl

lemma leaves_afterTestsV2_done (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    Leaves V2Done (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs
  · exact .pure (graphNoRefund_entryAccount _ _ _ EnclosedDivKind.graph)
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => trivial

lemma leaves_layoutStageV2_done (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) :
    Leaves V2Done (layoutStageV2 inp hk sv S fg zc site) := by
  unfold layoutStageV2
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure trivial
  | none => exact (Leaves.triv _).bind fun _ _ => leaves_afterTestsV2_done inp hk sv S fg zc _ _ _ _ _

lemma leaves_stockStageV2_done (rule : SiteRule n K k) (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    Leaves V2Done (stockStageV2 inp rule hk sv) := by
  classical
  unfold stockStageV2
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure trivial
  | inr S =>
      show Leaves V2Done (reserveStageV2 inp rule hk sv S)
      unfold reserveStageV2
      split_ifs
      · exact .pure trivial
      · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          leaves_layoutStageV2_done inp hk sv S _ _ _

lemma finePost_done {o : V2Outcome n K k} (h : V2Done o) : FineDone (finePost inp o) := by
  classical
  cases o with
  | done out => exact h
  | ready r =>
      unfold finePost
      dsimp only
      split_ifs with h1 h2
      · trivial
      · show GraphNoRefund (auxPick r h2.choose)
        unfold auxPick
        split
        · split_ifs <;> trivial
        · trivial
      · trivial

lemma leaves_payTreeF (sv : Fin k → ℝ) : Leaves GraphNoRefund (payTreeF inp sv) := by
  unfold payTreeF
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some t => exact .pure trivial
  | none => exact (Leaves.triv _).map fun _ _ => trivial

/-- **Every returned outcome of the fine preliminary stage satisfies the invariant**, for any
site rule. The only division is the pruning exit on the entry account, which holds no refunds. -/
theorem leaves_runDenseFinePrelimR_done (rule : SiteRule n K k) :
    Leaves FineDone (OracleDenseMasterV3.runDenseFinePrelimR inp rule) := by
  classical
  unfold OracleDenseMasterV3.runDenseFinePrelimR
  split_ifs with hk
  · refine (Leaves.triv _).bind fun sv _ => ?_
    split_ifs
    · exact (leaves_stockStageV2_done inp rule hk sv).map fun o ho => finePost_done inp ho
    · exact (leaves_payTreeF inp sv).map fun o ho => ho
  · exact .pure trivial

/-- **Every `.done` leaf of the fine preliminary stage satisfies `GraphNoRefund`.** -/
theorem prelimR_done_graphNoRefund (rule : SiteRule n K k) :
    Leaves (fun o => ∀ out, o = .done out → inp.G.IsElementary → GraphNoRefund out)
      (OracleDenseMasterV3.runDenseFinePrelimR inp rule) :=
  (leaves_runDenseFinePrelimR_done inp rule).mono fun o ho out h _ => by
    subst h
    exact ho

end Prelim

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

/-! ## Part 11: The probe and Section F.5 on recut grants, with the payment exits

The probe returns discrepancies, Section F.5 divides on the call's graph, and an exit after close
shares holds the anchor as a plain slot, or is a callback on the close-shares account, whose
graph is the call's graph. -/

section Probe

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseSmallEPayExits
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseProp334 (Placement PlOutcome)

variable {n K k : ℕ}

/-- The leaf fact of an optional outcome. -/
def SomeNR (o : Option (EnclosedLevelOutcome k)) : Prop := ∀ out, o = some out → GraphNoRefund out

/-- The leaf fact of a placement. -/
def PlNR (o : PlOutcome k) : Prop := ∀ out, o = .done out → GraphNoRefund out

lemma leaves_checkDisc (inp : EnclosedLevelInput n K k) (D : CakeSlot) (i₁ i₂ : Fin k) :
    Leaves SomeNR (checkDisc inp D i₁ i₂) := by
  unfold checkDisc
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => ?_
  split_ifs
  · intro out h; cases h; trivial
  · intro out h; cases h

lemma leaves_firstDisc (inp : EnclosedLevelInput n K k) :
    ∀ cs : List (CakeSlot × Fin k × Fin k), Leaves SomeNR (firstDisc inp cs)
  | [] => .pure fun _ h => nomatch h
  | c :: cs => by
      show Leaves SomeNR ((checkDisc inp c.1 c.2.1 c.2.2).bind fun r =>
        match r with
        | some out => .pure (some out)
        | none => firstDisc inp cs)
      refine (leaves_checkDisc inp _ _ _).bind fun r hr => ?_
      cases r with
      | some out => exact .pure hr
      | none => exact leaves_firstDisc inp cs

/-- **The probe returns only discrepancies.** -/
lemma leaves_runF5RecutProbe (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    Leaves (fun o => ∀ out, o = .inl out → GraphNoRefund out)
      (runF5RecutProbe inp st ext spareHost steps recut) := by
  unfold runF5RecutProbe
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (leaves_firstDisc inp _).map fun r hr => ?_
  cases r with
  | some out => intro o h; cases h; exact hr out rfl
  | none => intro o h; cases h

/-- The leaf fact of Section F.5: a returned outcome satisfies the invariant, and close shares
hold an account on the call's graph. -/
def F5Leaf (inp : EnclosedLevelInput n K k) : F5Outcome k → Prop
  | .done out => GraphNoRefund out
  | .sharesClose acct _ _ _ => acct.G_div = inp.G
  | .smallCrops _ _ _ => True

lemma f5Leaf_done {inp : EnclosedLevelInput n K k} {out : EnclosedLevelOutcome k}
    (h : GraphNoRefund out) : F5Leaf inp (.done out) := h

variable {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
include hel

lemma leaves_shareStage_gnr (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) (RV : Fin k → ℝ) :
    Leaves (F5Leaf inp) (shareStage inp d (fun _ => none) G' xR RV) := by
  classical
  unfold shareStage
  refine (Leaves.triv _).bind fun fC _ => ?_
  dsimp only
  split_ifs
  all_goals first
    | exact (Leaves.triv _).bind fun sv _ => .pure rfl
    | exact .pure rfl
    | exact .pure (f5Leaf_done trivial)
    | exact .pure (f5Leaf_done (graphNoRefund_of_G hel rfl))

lemma leaves_cropStage_gnr (d : F5Data k) (xR : ℝ) (RV : Fin k → ℝ) (u i : Fin k) (Q : CakeSlot)
    (w : ℝ) : Leaves (F5Leaf inp) (cropStage inp d xR RV u i Q w) := by
  classical
  unfold cropStage
  refine (Leaves.triv _).bind fun fQ _ => (Leaves.triv _).map fun fC _ => ?_
  split_ifs
  · unfold cropDecide
    dsimp only
    split_ifs
    all_goals first | trivial | exact f5Leaf_done (graphNoRefund_of_G hel rfl)
  · exact f5Leaf_done trivial

/-- **Section F.5 divides on the call's graph.** -/
lemma leaves_f5Rest_gnr (d : F5Data k) (marks : Fin k → ℝ) :
    Leaves (F5Leaf inp) (f5Rest inp d (fun _ => none) marks) := by
  classical
  unfold f5Rest
  refine (Leaves.triv _).bind fun fR _ => ?_
  split_ifs
  · refine (Leaves.triv _).bind fun Wu _ => (Leaves.triv _).bind fun sh _ => ?_
    split_ifs
    · exact .pure (f5Leaf_done trivial)
    · refine (Leaves.triv _).bind fun o _ => ?_
      cases o with
      | failed t Q w i => exact leaves_cropStage_gnr hel d _ _ _ _ Q w
      | passed G' => exact leaves_shareStage_gnr hel d G' _ _
  · exact leaves_shareStage_gnr hel d _ _ _

omit hel in
/-- **A placement keeps the invariant of its account.** -/
lemma leaves_runPlacementOrd_gnr {m : ℕ} {ι C : Type} [Fintype ι] (P : Placement k m ι C)
    (hP : AcctNR P.acct) (σ : Fin k ≃ Fin k) :
    Leaves PlNR (OracleDenseFinePrelim.runPlacementOrd inp P σ) := by
  classical
  unfold OracleDenseFinePrelim.runPlacementOrd
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ => ?_
  split_ifs
  · refine (Leaves.triv _).bind fun _ _ => ?_
    split_ifs
    · exact (leaves_payLayoutNarrow inp _ _ hP).map fun out hout o ho => by cases ho; exact hout
    · exact .pure fun _ h => nomatch h
  · exact .pure fun _ h => nomatch h
  · exact .pure fun _ h => nomatch h

omit hel in
lemma acctNR_anchAcctOf (D : SmallEData k) : AcctNR (anchAcctOf D) := by
  refine acctNR_of_zero fun e he l => ?_
  rw [show (anchAcctOf D).E = [OracleDenseProp334.tailEntry D.R] from rfl,
    List.mem_singleton] at he
  subst he
  rfl

omit hel in
lemma leaves_exchExit (hk : 0 < k) (acct : EnclosedAccount k) (hA : AcctNR acct) (R : CakeSlot)
    (Hs : OracleLastStep2.ExchangeHosts k) (zv : Fin k → ℝ) :
    Leaves GraphNoRefund (exchExit inp hk acct R Hs zv) := by
  unfold exchExit
  refine (leaves_runPlacementOrd_gnr (inp := inp) _ hA _).map fun o ho => ?_
  cases o with
  | done out => exact ho out rfl
  | declined => trivial

omit hel in
lemma leaves_payOnAnchor (hk : 0 < k) (acct : EnclosedAccount k) (hA : AcctNR acct)
    (R : CakeSlot) : Leaves GraphNoRefund (payOnAnchor inp hk acct R) := by
  classical
  unfold payOnAnchor
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => ?_
  split_ifs
  · exact leaves_payLayoutNarrow inp _ _ hA
  · exact .pure trivial

/-- The callbacks of the exits keep the invariant on close-shares data of the call's graph. -/
structure CbNR (inp : EnclosedLevelInput n K k) (cb : ExitCallbacks n K k) : Prop where
  cal : ∀ D : SmallEData k, D.acct.G_div = inp.G → Leaves GraphNoRefund (cb.runCal D)
  aux : ∀ (D : SmallEData k) (u : Fin k), D.acct.G_div = inp.G →
    Leaves GraphNoRefund (cb.runAux D u)

omit hel in
lemma leaves_smallEStageX (r : OracleDensePrelimV2.PrelimV2Ready n K k) {cb : ExitCallbacks n K k}
    (hcb : CbNR inp cb) (dem : Fin k → ℝ) (u : Fin k)
    (wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))) (d : F5Data k) (cV : Fin k → ℝ)
    (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot)
    (R : CakeSlot) (hacct : acct.G_div = inp.G) :
    Leaves GraphNoRefund (smallEStageX inp r cb dem u wi d cV acct held C R) := by
  classical
  unfold smallEStageX
  refine (Leaves.triv _).bind fun fR _ => ?_
  by_cases h1 : ∃ i, eStarX k * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i
  · rw [ite_eq_left h1]; exact .pure trivial
  rw [ite_eq_right h1]
  by_cases h2 : ¬ (0 < dem u ∧ cV u ≤ tFund k * fR (inp.reader u))
  · rw [ite_eq_left h2]; exact hcb.cal _ hacct
  rw [ite_eq_right h2]
  by_cases hk : 0 < k
  · rw [dite_eq_left hk]
    cases wi with
    | some w =>
        obtain ⟨w, xv, yv⟩ := w
        exact leaves_exchExit hk _ (acctNR_anchAcctOf _) _ _ _
    | none =>
        dsimp only
        split_ifs
        · exact hcb.aux _ _ hacct
        · exact leaves_payOnAnchor hk _ (acctNR_anchAcctOf _) _
  · rw [dite_eq_right hk]; exact .pure trivial

lemma leaves_afterMarksX (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    {cb : ExitCallbacks n K k} (hcb : CbNR inp cb) (dem : Fin k → ℝ) (hk : 1 ≤ k)
    (marks : Fin k → ℝ) (dst : Fin 2) (wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))) :
    Leaves GraphNoRefund (afterMarksX inp r steps recut cb dem hk marks dst wi) := by
  classical
  unfold afterMarksX
  split_ifs
  · refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      (leaves_f5Rest_gnr hel _ _).bind fun o ho => ?_
    cases o with
    | done out => exact .pure ho
    | smallCrops _ _ _ => exact .pure trivial
    | sharesClose acct held C R => exact leaves_smallEStageX r hcb _ _ _ _ _ _ _ _ _ ho
  · exact .pure trivial

lemma leaves_afterProbeX (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) {cb : ExitCallbacks n K k} (hcb : CbNR inp cb)
    (res : RecutProbeRes k) :
    Leaves GraphNoRefund (afterProbeX inp r st steps recut cb res) := by
  classical
  unfold afterProbeX
  split_ifs with hk
  · refine (Leaves.triv _).bind fun marks _ => ?_
    split
    · exact leaves_afterMarksX hel r steps recut hcb _ hk _ _ _
    · refine (Leaves.triv _).bind fun xv _ => (Leaves.triv _).bind fun yv _ => ?_
      split_ifs
      · refine .pure ?_
        unfold excDisc
        split_ifs <;> trivial
      · exact (Leaves.triv _).bind fun _ _ => leaves_afterMarksX hel r steps recut hcb _ hk _ _ _
  · exact .pure trivial

/-- **Every leaf of the probe and Section F.5 with the payment exits satisfies the invariant**,
when the call's graph is elementary and the callbacks keep it on close-shares data. -/
theorem leaves_runProbeAndF5WithExits (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    {cb : ExitCallbacks n K k} (hcb : CbNR inp cb) :
    Leaves GraphNoRefund (runProbeAndF5WithExits inp r st ext steps recut cb) := by
  unfold runProbeAndF5WithExits
  refine (leaves_runF5RecutProbe inp _ _ _ _ _).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr res => exact leaves_afterProbeX hel r st steps recut hcb res

end Probe

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV)

/-! ## Part 12: Legal-reply leaves of a specification -/

section LeavesSpec

variable {n : ℕ}

/-- The postcondition of a specification holds at every leaf reached by legal replies. -/
lemma leavesV_of_specDep {α : Type} {V : Fin n → CakeValuation} {P : α → ℕ → Prop}
    {t : RWTree n α} (h : SpecDep V P t) : LeavesV V (fun x => ∃ q, P x q) t := by
  induction h with
  | pure hp => exact .pure ⟨0, hp⟩
  | eval _ _ _ _ ih => exact .eval (ih.mono fun x ⟨q, hq⟩ => ⟨q + 1, hq⟩)
  | cut _ _ _ _ _ ih => exact .cut fun b h1 h2 h3 => (ih b h1 h2 h3).mono fun x ⟨q, hq⟩ =>
      ⟨q + 1, hq⟩

end LeavesSpec

/-! ## Part 13: The dense level in the equal, comparable, null and failed-calibration regimes -/

section EqualComp

open LeanCubic.UpperBound.OracleDenseEqualCompComplete
open LeanCubic.UpperBound.OracleDenseSmallEPayExits
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost runDenseF1Core)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseFineRootTail (stHandOff nilOut)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)

variable {n K k : ℕ}

/-- The refinement of the matched debits returns only discrepancies. -/
lemma leaves_zeroMErrStage (inp : EnclosedLevelInput n K k)
    (r : OracleDensePrelimV2.PrelimV2Ready n K k) :
    Leaves (fun z => ∀ out, z = .inl out → GraphNoRefund out) (zeroMErrStage inp r) := by
  unfold zeroMErrStage
  refine (Leaves.triv _).map fun rd _ => ?_
  split_ifs
  · intro out h; cases h; trivial
  · intro out h; cases h

variable {inp : EnclosedLevelInput n K k} (hel : inp.G.IsElementary)
include hel

/-- The calibrated exit of the four regimes divides on the call's graph. -/
lemma leaves_calTree (r : OracleDenseFinePrelim.FinePrelimReady n K k) (dst : Fin 2)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    Leaves GraphNoRefund (OracleDenseEqualCompStep.calTree inp r dst steps recut) := by
  classical
  unfold OracleDenseEqualCompStep.calTree
  refine Leaves.map (P := PlNR) ?_ fun o ho => ?_
  · unfold OracleDenseCompCalExit.runComparableCalExit
    split_ifs with hk
    · exact leaves_runPlacementOrd_gnr _ (acctNR_of_elem hel) _
    · exact .pure fun _ h => nomatch h
  · cases o with
    | done out => exact ho out rfl
    | declined => trivial

/-- The funded exit of Lemma C.3 divides on the graph of the close-shares account. -/
lemma leaves_c3AuxExit (r : OracleDensePrelimV2.PrelimV2Ready n K k) (D : SmallEData k) (u : Fin k)
    (hD : D.acct.G_div = inp.G) : Leaves GraphNoRefund (c3AuxExit inp r D u) := by
  classical
  unfold c3AuxExit
  split
  · unfold OracleDenseCompCalExit.runC3FundedV2
    split_ifs
    · exact .pure (graphNoRefund_of_G hel hD)
    · exact .pure (graphNoRefund_of_G hel hD)
  · exact .pure trivial

/-- The exits of the four regimes keep the invariant. -/
lemma cbNR_eqcCb (r : OracleDenseFinePrelim.FinePrelimReady n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    CbNR inp (eqcCb inp r steps recut) :=
  ⟨fun _ _ => leaves_calTree hel r _ steps recut, fun D u hD => leaves_c3AuxExit hel r.v2 D u hD⟩

omit hel

/-- **The dense level in the four regimes returns no refunds on a graph division**, as
`runEqualCompComplete_spec`, when the children return `MasterPostV4`. -/
theorem equalComp_graphNoRefund {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hCw : C_w_eqc_complete ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {r : OracleDenseFinePrelim.FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child) (hlink : ChildLink inp r.v2.st)
    (hsites : r.v2.lay.S.kind = .comparable → OracleDenseCompCalExit.SitesReady inp r.v2)
    (hreg : r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨
      (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨
      OracleDensePrelimV2.CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) :
    SpecDep V (fun out q => ((q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) ∧ GraphNoRefund out) (runEqualCompComplete rec blk inp r) := by
  have hel := hinp.elementary
  have hspec := runEqualCompComplete_spec hCw hinp hdense hpub hrootSparse rec blk hBb hb hcontig
    (hrec_masterPost hrec) hr hz hcls hlink hsites hreg
  refine OracleDenseMasterV3.specDep_and_leavesV hspec ?_
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_eqc_complete; norm_num) hCw
  unfold runEqualCompComplete
  refine (LeavesV.of_spec (OracleDenseNarrowPay.spec_and_leaves
    (OracleDenseSmallEPay.zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2 hz)
    (leaves_zeroMErrStage inp r.v2))).bind fun z ⟨hz0, hzl⟩ => ?_
  rcases z with out | ⟨st, ext⟩
  · exact .pure (hzl out rfl)
  have hZ := zOKX_of_post hinp hr hz0
  refine (leavesV_of_specDep (childrenOK_graphNoRefund hCw4 rec hinp hdense blk hBb hrec
    hZ.st_valid (fun a => (hZ.loopI hcls a).1) (fun a => (hZ.loopI hcls a).2))).bind
    fun L ⟨_, _, _, hg⟩ => LeavesV.of_leaves ?_
  refine (runDenseF1Core_graphNoRefund hel _ blk hg).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr recut =>
      exact leaves_runProbeAndF5WithExits hel r.v2 st ext _ recut (cbNR_eqcCb hel r _ recut)

end EqualComp

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV)

/-! ## Part 14: The fine runner with built-in payments

As Part 11, for `runProbeAndF5Fine`: the payments from the pool hold plain entries, and the
callbacks receive close-shares data on the call's graph. -/

section FineRunner

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)

variable {n K k : ℕ}

/-- The callbacks of the fine runner keep the invariant on close-shares data of the call's graph. -/
structure CbNRF (inp : EnclosedLevelInput n K k) (cb : FineCb n K k) : Prop where
  cal : ∀ D : SmallEData k, D.acct.G_div = inp.G → Leaves GraphNoRefund (cb.runCal D)
  aux : ∀ (D : SmallEData k) (u : Fin k), D.acct.G_div = inp.G →
    Leaves GraphNoRefund (cb.runAux D u)

lemma acctNR_poolAcctOf (D : SmallEData k) : AcctNR (poolAcctOf D) := by
  refine acctNR_of_zero fun e he l => ?_
  obtain ⟨S, _, rfl⟩ := List.mem_map.mp he
  rfl

variable {inp : EnclosedLevelInput n K k}

lemma leaves_payOnPool (hk : 0 < k) (acct : EnclosedAccount k) (hA : AcctNR acct)
    (run other : CakeSlot) : Leaves GraphNoRefund (payOnPool inp hk acct run other) := by
  classical
  unfold payOnPool
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => ?_
  split_ifs
  · exact leaves_payLayoutNarrow inp _ _ hA
  · exact .pure trivial

lemma leaves_fitExit (D : SmallEData k) : Leaves GraphNoRefund (fitExit inp D) := by
  unfold fitExit
  split_ifs with hk
  · rcases hC : D.C with _ | C0
    · dsimp only
      exact .pure trivial
    · dsimp only
      exact leaves_payOnPool hk _ (acctNR_poolAcctOf D) _ _
  · exact .pure trivial

lemma leaves_exchExitF (r : OracleDensePrelimV2.PrelimV2Ready n K k) (D : SmallEData k) (u : Fin k)
    (w : ExtraWit k) (zR : Fin k → ℝ) :
    Leaves GraphNoRefund (OracleDenseFinePayExits.exchExit inp r D u w zR) := by
  classical
  unfold OracleDenseFinePayExits.exchExit
  split_ifs with hk
  all_goals first
    | (refine .pure ?_; trivial)
    | (split
       · first
          | (refine (leaves_runPlacementOrd_gnr (inp := inp) _ (acctNR_poolAcctOf D) _).map
              fun o ho => ?_
             cases o with
             | done out => exact ho out rfl
             | declined => trivial)
          | (refine .pure ?_; trivial)
       · refine .pure ?_; trivial)

lemma leaves_smallEF (r : OracleDensePrelimV2.PrelimV2Ready n K k) {cb : FineCb n K k}
    (hcb : CbNRF inp cb) (dem : Fin k → ℝ) (u : Fin k) (sig : Option (ExtraWit k × (Fin k → ℝ)))
    (d : F5Data k) (cV : Fin k → ℝ) (acct : EnclosedAccount k)
    (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot) (R : CakeSlot)
    (hacct : acct.G_div = inp.G) :
    Leaves GraphNoRefund (smallEF inp r cb dem u sig d cV acct held C R) := by
  classical
  unfold smallEF
  refine (Leaves.triv _).bind fun fR _ => ?_
  by_cases h1 : ∃ i, ypow k 996 * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i
  · rw [ite_eq_left h1]; exact .pure trivial
  rw [ite_eq_right h1]
  by_cases h2 : ¬ (0 < dem u ∧ ypow k 85 * cV u ≤ fR (inp.reader u))
  · rw [ite_eq_left h2]; exact hcb.cal _ hacct
  rw [ite_eq_right h2]
  cases sig with
  | some p =>
      obtain ⟨w, zR⟩ := p
      exact leaves_exchExitF r _ u w zR
  | none =>
      dsimp only
      split_ifs
      · exact hcb.aux _ _ hacct
      · exact leaves_fitExit _

variable (hel : inp.G.IsElementary)
include hel

lemma leaves_afterMarksF (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    {cb : FineCb n K k} (hcb : CbNRF inp cb) (dem : Fin k → ℝ) (hk : 1 ≤ k) (marks : Fin k → ℝ)
    (dst : Fin 2) (u : Fin k) (sig : Option (ExtraWit k × (Fin k → ℝ))) :
    Leaves GraphNoRefund (afterMarksF inp r steps recut cb dem hk marks dst u sig) := by
  classical
  unfold afterMarksF
  split_ifs
  · refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      (leaves_f5Rest_gnr hel _ _).bind fun o ho => ?_
    cases o with
    | done out => exact .pure ho
    | smallCrops _ _ _ => exact .pure trivial
    | sharesClose acct held C R => exact leaves_smallEF r hcb _ _ _ _ _ _ _ _ _ ho
  · exact .pure trivial

lemma leaves_afterProbeF (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) {cb : FineCb n K k} (hcb : CbNRF inp cb)
    (res : RecutProbeRes k) :
    Leaves GraphNoRefund (afterProbeF inp r st steps recut cb res) := by
  classical
  unfold afterProbeF
  split_ifs with hk
  · refine (Leaves.triv _).bind fun marks _ => ?_
    split_ifs
    · unfold signedStage
      refine (Leaves.triv _).bind fun fX _ => (Leaves.triv _).bind fun fY _ => ?_
      split_ifs
      · refine .pure ?_
        unfold OracleDenseFinePayExits.excDisc
        split_ifs <;> trivial
      · exact (Leaves.triv _).bind fun _ _ => leaves_afterMarksF hel r steps recut hcb _ hk _ _ _ _
    · exact leaves_afterMarksF hel r steps recut hcb _ hk _ _ _ _
  · exact .pure trivial

/-- **Every leaf of the fine runner with built-in payments satisfies the invariant**, when the
call's graph is elementary and the callbacks keep it on close-shares data. -/
theorem leaves_runProbeAndF5Fine (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    {cb : FineCb n K k} (hcb : CbNRF inp cb) :
    Leaves GraphNoRefund (runProbeAndF5Fine inp r st ext steps recut cb) := by
  unfold runProbeAndF5Fine
  refine (leaves_runF5RecutProbe inp _ _ _ _ _).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr res => exact leaves_afterProbeF hel r st steps recut hcb res

end FineRunner

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv classSizeInv_root)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV)

/-! ## Part 15: The root one-piece tail -/

section RootOP

open LeanCubic.UpperBound.OracleDenseFineRootOPF5
open LeanCubic.UpperBound.OracleDenseFineRootOP
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb nilF runProbeAndF5Fine)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost runDenseF1Core)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- **The callbacks of the one-piece runner keep the invariant.** The funded exit pays from the
account on the anchor, which holds the anchor as a plain slot, and the calibrated exit is never
reached. -/
lemma cbNRF_opCbF (r : OracleDenseFinePrelim.FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : CbNRF inp (opCbF inp r s₀ J) := by
  refine ⟨fun _ _ => .pure trivial, fun D u _ => ?_⟩
  show Leaves GraphNoRefund (opExit inp r s₀ J D u)
  unfold opExit runOPPubExit
  split_ifs with hk
  · have hA : AcctNR (opPubPlacement inp r s₀ J
        (opBaseOf r s₀ J (OracleDenseFineRootOP.opHead inp J) (anchOf inp D).grants)
        (anchD inp D) hk).acct := by
      refine acctNR_of_zero fun e he l => ?_
      rw [show (opPubPlacement inp r s₀ J
          (opBaseOf r s₀ J (OracleDenseFineRootOP.opHead inp J) (anchOf inp D).grants)
          (anchD inp D) hk).acct.E = [OracleDenseProp334.tailEntry D.R] from rfl,
        List.mem_singleton] at he
      subst he
      rfl
    refine (leaves_runPlacementOrd_gnr (inp := inp) _ hA _).map fun o ho => ?_
    cases o with
    | done out => exact ho out rfl
    | declined => trivial
  · exact .pure trivial

/-- **The root one-piece tail returns no refunds on a graph division**, as
`runRootOPComplete_spec`, when the children return `MasterPostV4`. -/
theorem rootOP_graphNoRefund {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hCw : C_w_root_op_complete ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {r : OracleDenseFinePrelim.FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (hreg : OracleDenseFineRootComplete.OPReg inp r s₀ J)
    (hbig : ¬ OracleDenseFineRootComplete.AuxAllBig r s₀) :
    SpecDep V (fun out q => ((q : ℝ) ≤ (26 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) ∧ GraphNoRefund out)
      (runRootOPComplete rec blk inp r s₀ J) := by
  have hel := hinp.elementary
  have hspec := runRootOPComplete_spec hCw hinp hdense hroot hedges href rec blk hBb hb hcontig
    (hrec_masterPost hrec) hr hfine hreg hbig
  refine OracleDenseMasterV3.specDep_and_leavesV hspec ?_
  have hCw' : C_w_f5_probe ≤ C_w := by
    unfold C_w_f5_probe; unfold C_w_root_op_complete at hCw; exact hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hCw7 : (10 : ℝ) ^ 7 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hcs : ClassSizeInv K inp := classSizeInv_root hinp hroot.symm
  unfold runRootOPComplete
  refine (leavesV_of_specDep (rootOPTrial_specOP hCw7 hinp hdense hr hreg)).bind
    fun o ⟨_, _, hdisc, hX⟩ => ?_
  rcases o with out | X
  · obtain ⟨D, i₁, i₂, rfl, -⟩ := hdisc _ rfl
    exact .pure trivial
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hT := hX X rfl hk
  show LeavesV V _ (if hk : 1 ≤ k then _ else _)
  rw [dite_eq_left hk]
  refine (LeavesV.of_spec (OracleDenseNarrowPay.spec_and_leaves
    (zeroMErrStage_spec (C_w := C_w) blk hinp hT.ready hT.zhyp)
    (leaves_zeroMErrStage inp _))).bind fun z ⟨hz0, hzl⟩ => ?_
  rcases z with out | ⟨st, ext⟩
  · exact .pure (hzl out rfl)
  have hZ := zOKO_of_post hinp hT.ready hroot hz0
  have hloopI : ∀ a, LoopI K (st.layout a).child := hZ.loopI fun a => hT.trial.children hcs a
  refine (leavesV_of_specDep (childrenOK_graphNoRefund hCw4 rec hinp hdense blk hBb hrec
    hZ.st_valid (fun a => (hloopI a).1) (fun a => (hloopI a).2))).bind
    fun L ⟨_, _, _, hg⟩ => LeavesV.of_leaves ?_
  refine (runDenseF1Core_graphNoRefund hel _ blk hg).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr recut => exact leaves_runProbeAndF5Fine hel _ st ext _ recut (cbNRF_opCbF r s₀ J)

end RootOP

end LeanCubic.UpperBound.OracleDenseMasterV4

namespace LeanCubic.UpperBound.OracleDenseMasterV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV)

/-! ## Part 16: The root witness tail

The runner of the root tails keeps the default layout at its calibrated exit, and otherwise is
the fine runner of Part 14. The pipeline of a tail runs the refinement, the children, the audit
core, a middle stage and the runner. -/

section RootWit

open LeanCubic.UpperBound.OracleDenseFineRootWit
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost runDenseF1Core)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (finePipe TailOf)
open LeanCubic.UpperBound.OracleDenseFineRootTail (MidStage)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

section Runner

variable (hel : inp.G.IsElementary)
include hel

/-- Every leaf of the root runner satisfies the invariant. -/
lemma leaves_runFineRootF5L (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    {cb : FineCb n K k} (hcb : CbNRF inp cb) :
    Leaves GraphNoRefund (runFineRootF5L inp r st ext steps recut cb) := by
  classical
  unfold runFineRootF5L
  refine (leaves_runF5RecutProbe inp _ _ _ _ _).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr res =>
      show Leaves GraphNoRefund (afterProbeL inp r st steps recut cb res)
      unfold afterProbeL
      split_ifs with hk
      · refine (Leaves.triv _).bind fun marks _ => ?_
        split_ifs
        · unfold signedStageL
          refine (Leaves.triv _).bind fun fX _ => (Leaves.triv _).bind fun fY _ => ?_
          split_ifs
          · refine .pure ?_
            unfold OracleDenseFinePayExits.excDisc
            split_ifs <;> trivial
          · exact (Leaves.triv _).bind fun _ _ =>
              leaves_afterMarksF hel r steps recut hcb _ hk _ _ _ _
        · exact leaves_afterMarksF hel r steps recut hcb _ hk _ _ _ _
      · exact .pure trivial

/-- **The runner of the root tails returns no refunds on a graph division**, when the call's
graph is elementary and its two exits keep the invariant on close-shares data of the call's
graph. -/
theorem fineF5RunnerL_graphNoRefund (r : OracleDensePrelimV2.PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (aux_p extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2)
    (wit : Fin k → OracleDenseFineRootFinish.ExtraWit k) (dst : Fin 2)
    {runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)}
    {runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)}
    (haux : ∀ (D : SmallEData k) (u : Fin k), D.acct.G_div = inp.G →
      Leaves GraphNoRefund (runAux D u))
    (hcal : ∀ D : SmallEData k, D.acct.G_div = inp.G → Leaves GraphNoRefund (runCal D)) :
    Leaves GraphNoRefund
      (fineF5RunnerL.run inp r st ext steps recut aux_p extraD extraLay wit dst runAux runCal) :=
  leaves_runFineRootF5L hel r st ext steps recut (cb := cbOf aux_p extraD extraLay wit dst runAux
    runCal) ⟨hcal, haux⟩

/-- **The calibrated exit on the default layout returns no refunds on a graph division.** It pays
from `C_0` on the account of the default layout, whose graph is the call's graph. -/
theorem runFineNomCalExit_graphNoRefund (r : OracleDenseFinePrelim.FinePrelimReady n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    Leaves GraphNoRefund (runFineNomCalExit inp r steps recut) := by
  classical
  unfold runFineNomCalExit runFixedCalExit
  refine Leaves.map (P := PlNR) ?_ fun o ho => ?_
  · split_ifs with hk
    · exact leaves_runPlacementOrd_gnr _ (acctNR_of_elem hel) _
    · exact .pure fun _ h => nomatch h
  · cases o with
    | done out => exact ho out rfl
    | declined => trivial

end Runner

/-- **The pipeline of a root tail returns no refunds on a graph division** along legal replies,
when the children return `MasterPostV4`, and the middle stage and the tail keep the invariant. -/
theorem finePipe_graphNoRefund {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {r : OracleDenseFinePrelim.FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    {α : Type} (mid : MidStage n K k α) (tail : TailOf n K k α)
    (hmid : ∀ st ext steps recut,
      Leaves (fun o => ∀ out, o = .inl out → GraphNoRefund out) (mid st ext steps recut))
    (htail : ∀ x st ext steps recut, Leaves GraphNoRefund (tail x st ext steps recut)) :
    LeavesV V GraphNoRefund (finePipe rec blk inp r mid tail) := by
  have hel := hinp.elementary
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  unfold finePipe
  refine (LeavesV.of_spec (OracleDenseNarrowPay.spec_and_leaves
    (OracleDenseSmallEPay.zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2 hz)
    (leaves_zeroMErrStage inp r.v2))).bind fun z ⟨hz0, hzl⟩ => ?_
  rcases z with out | ⟨st, ext⟩
  · exact .pure (hzl out rfl)
  have hZ := OracleDenseFineRootTail.zOK_of_post hinp hr hroot hz0
  refine (leavesV_of_specDep (childrenOK_graphNoRefund hCw4 rec hinp hdense blk hBb hrec
    hZ.st_valid (fun a => (hZ.loopI hcls a).1) (fun a => (hZ.loopI hcls a).2))).bind
    fun L ⟨_, _, _, hg⟩ => LeavesV.of_leaves ?_
  refine (runDenseF1Core_graphNoRefund hel _ blk hg).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr recut =>
      refine (hmid st ext _ recut).bind fun m hm => ?_
      cases m with
      | inl out => exact .pure (hm out rfl)
      | inr x => exact htail x st ext _ recut

/-- **The root witness tail returns no refunds on a graph division**, as
`runRootWitComplete_spec`, when the children return `MasterPostV4`. -/
theorem rootWit_graphNoRefund {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hCw : C_w_f5_probe ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {r : OracleDenseFinePrelim.FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st) {w : Fin k}
    (hw : w ∈ OracleDenseFineRootComplete.refBuyers inp) {XS YS : CakeSlot}
    (hX : XS.toSet ⊆ (OracleDenseFineRootComplete.W0 r).toSet) (hY : YS.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref XS.toSet = inp.mval V inp.r_ref YS.toSet)
    (hgap : OracleDenseFineCycleStage.eIn k * OracleDenseFineRootNonNeutral.resC r w / 8 ≤
      inp.mval V w XS.toSet - inp.mval V w YS.toSet)
    (hfit : OracleDenseF1Transfer.KtaxF k * |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤
      OracleDenseAuditF5.Fm k / (200 * k) * r.v2.full.sv w) :
    SpecDep V (fun out q => ((q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) ∧ GraphNoRefund out)
      (runRootWitComplete rec blk inp r w XS YS) := by
  have hel := hinp.elementary
  have hspec := runRootWitComplete_spec hCw hinp hdense hroot hedges rec blk hBb hb hcontig
    (hrec_masterPost hrec) hr hfine hres hpos hret hz hcls hlink hw hX hY heq hgap hfit
  refine OracleDenseMasterV3.specDep_and_leavesV hspec ?_
  unfold runRootWitComplete
  refine finePipe_graphNoRefund hCw hinp hdense hroot rec blk hBb hrec hr hz hcls _ _
    (fun st ext steps recut => ?_) fun x st ext steps recut =>
      fineF5RunnerL_graphNoRefund hel _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => .pure trivial)
        fun _ _ => .pure trivial
  unfold OracleDenseFineRootTail.witMid
  exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ out h => nomatch h

end RootWit

end LeanCubic.UpperBound.OracleDenseMasterV4
