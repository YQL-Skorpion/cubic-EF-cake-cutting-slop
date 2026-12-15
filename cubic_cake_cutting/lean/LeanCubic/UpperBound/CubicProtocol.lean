import LeanCubic.UpperBound.OracleDenseMasterV4
import LeanCubic.UpperBound.OracleDenseFineNeutralSettle610
import LeanCubic.UpperBound.OracleDenseFineRootPassTail

/-!
# The cubic protocol: one dense level in every regime, and the `O(n^3)` upper bound

`OracleDenseMasterV4` reduces the `O(n^3)` upper bound to one dense level that may assume
`MasterPostV4` of its children and must return it itself (`DenseLevelStepRunnerV4`). The regimes of
a dense level are done in three modules, each from a ready hand-off of the fine preliminary stage:
the equal, comparable, null and failed-calibration regimes (`OracleDenseEqualCompComplete`), the
neutral fine regime (`OracleDenseFineNeutralSettle610`), and the root nonneutral fine regime
(`OracleDenseFineRootPassTail`). This module joins them into one dense level
(`denseLevelStepRunnerV4`) and proves the bound (`cubic_upper_bound_proof`).

## The level

1. *The preliminary stage* with one site rule for all regimes (`masterSites`): the neutral sites
   in the neutral regime, and the sites of Appendix E at range `η` otherwise. A ready hand-off
   records the rule's sites, so the comparable regime gets its sites of Appendix E
   (`sitesReady_of_master`), and the neutral regime gets the neutral sites
   (`rule_neutral_of_master`).
2. *The dispatch* on the ready hand-off (`runReady`):
   * equal or comparable stock, a row with no reserve, or a failed calibration go to
     `runEqualCompComplete`;
   * otherwise the stock is fine, and in the neutral regime we run `runNeutralFineComplete`;
   * otherwise the call is the genuine root (`root_of_not_regime`), since every enclosed call is in
     the neutral regime. The calibration passed, and fewer than a quarter of the pairs have a
     neutral back (`hfew_of`), so we run `runRootFineNonNeutralComplete`.

## No refunds on a graph division at the root

`runRootFineNonNeutralComplete_spec` gives the guarantee of the audit, but not `GraphNoRefund`. We
run its children through `recG`, whose every leaf holds no refunds on a graph division, and follow
every leaf of the step (`leavesV_rootNN`). The low window, the verdicts and the nominations return
discrepancies, the preliminary stage of the oriented trial divides only on its entry account, the
pipelines of the tails keep the invariant when their children do, and the one-piece tail keeps it
along legal replies (`rootOP_graphNoRefund`).
-/

namespace LeanCubic.UpperBound.OracleDenseStepRunnerV4

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV RuleSiteFact ruleExt ruleExt_eq)
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund MasterPostV4 DenseLevelStepRunnerV4)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDensePrelimV2 (SiteRule CalFailed stockOrder)
open LeanCubic.UpperBound.OracleDenseFineNeutral (NeutralRegime RegimeR nSites nsCore neutralSites
  nbSet)

/-! ## Part 1: The site rule of the level -/

section Sites

variable {n K k : ℕ}

open Classical in
/-- **The sites of a dense level**: the neutral sites in the neutral regime, and the sites of
Appendix E at range `η` otherwise. -/
noncomputable def masterSites : SiteRule n K k :=
  fun inp hk S sv fg zc =>
    if NeutralRegime inp S sv fg zc then nSites inp hk S sv fg
    else OracleDenseCompCalExit.appESitesC inp hk S sv fg zc

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- In the neutral regime, the rule of the level is the neutral rule. -/
lemma ruleExt_master_neutral {hk : 1 ≤ k} {P : StockParams (Fin k) (Fin k)}
    (hP : P = OracleDenseC2Prelim.stockP inp hk) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (hreg : NeutralRegime inp S sv fg zc) :
    ruleExt masterSites inp hk S sv fg zc = ruleExt neutralSites inp hk S sv fg zc := by
  subst hP
  rw [ruleExt_eq, ruleExt_eq]
  simp only [masterSites, neutralSites, nsCore, hreg, ite_true]

/-- In comparable stock, the rule of the level places the pairs at the sites of Appendix E at
range `η`. -/
lemma ruleExt_master_comp (hinp : inp.Valid j₀ V) {hk : 1 ≤ k} {P : StockParams (Fin k) (Fin k)}
    (hP : P = OracleDenseC2Prelim.stockP inp hk) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (hkind : S.kind = .comparable) (hne : ¬ (S.kind = .equal ∨ CalFailed S zc))
    (hg : OracleDensePrelimV2.RangeOK (OracleDensePrelimV2.zPre S sv fg) (OracleDenseC2Prelim.ηS k)) :
    @OracleDenseCompCalExit.SiteFacts n K k ⟨⟨0, hk⟩⟩ inp _ (OracleDensePrelimV2.zPre S sv fg)
      (ruleExt masterSites inp hk S sv fg zc) := by
  subst hP
  rw [ruleExt_eq]
  have hnr : ¬ NeutralRegime inp S sv fg zc := fun h => by
    have h1 := h.1
    rw [hkind] at h1
    cases h1
  have e : masterSites inp hk S sv fg zc = OracleDenseCompCalExit.appESitesC inp hk S sv fg zc := by
    simp only [masterSites, hnr, ite_false]
  rw [e]
  exact OracleDenseCompCalExit.appESitesC_spec hinp hk S sv fg zc hne hg

/-- **A comparable ready hand-off records the sites of Appendix E**, as `runEqualCompComplete_spec`
asks. -/
theorem sitesReady_of_master (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k}
    (hsite : RuleSiteFact masterSites inp r) (hkind : r.v2.lay.S.kind = .comparable) :
    OracleDenseCompCalExit.SitesReady inp r.v2 := by
  intro hk hne hg
  obtain ⟨hP, hs⟩ := hsite hk
  rw [hs]
  exact ruleExt_master_comp hinp hP _ _ _ _ hkind hne hg

/-- **A neutral ready hand-off records the neutral sites**, as `runNeutralFineComplete_spec`
asks. -/
theorem rule_neutral_of_master {r : FinePrelimReady n K k} (hsite : RuleSiteFact masterSites inp r)
    (hreg : RegimeR inp r) : RuleSiteFact neutralSites inp r := fun hk => by
  obtain ⟨hP, hs⟩ := hsite hk
  exact ⟨hP, hs.trans (ruleExt_master_neutral hP _ _ _ _ hreg)⟩

end Sites

/-! ## Part 2: The root nonneutral regime

Outside the four regimes of `OracleDenseEqualCompComplete` and the neutral regime, the stock is
fine, every reserve is positive and the calibration did not fail. We want the facts that
`runRootFineNonNeutralComplete_spec` asks for. -/

section RootFacts

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **Outside the neutral regime the call is the genuine root**, since every enclosed call with
fine stock, a calibration that did not fail and positive reserves is in the neutral regime. -/
theorem root_of_not_regime (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) (hcal : ¬ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal))
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) (hnot : ¬ RegimeR inp r) : j₀ = inp.j := by
  by_contra hne
  exact hnot (OracleDenseFineNeutral.enclosed_regime hinp hr (lt_of_le_of_ne hinp.j₀_le hne) hfine
    hcal hpos)

/-- **The calibration ran at the root**, since the reference buyer lies in its component. -/
theorem cal_some_root (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) :
    ∃ res, r.v2.cal = some res := by
  obtain ⟨-, hne, -⟩ := hr.v2.cal_fine hfine
  have hmem : inp.r_ref ∈ OracleDenseC2Prelim.calPart inp r.v2.lay.S :=
    Finset.mem_filter.mpr ⟨OracleDenseFineRootComplete.comp_of_heavyBuyer href
      OracleDenseFineRootComplete.ref_mem_refBuyers, hpos _⟩
  exact Option.isSome_iff_exists.mp (hne ⟨_, hmem⟩)

/-- A calibration that did not fail passed. -/
lemma passed_of {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hfine : r.v2.lay.S.kind = .fine) (hcal : ¬ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) :
    res.passed = true := by
  cases hp : res.passed
  · exact absurd ⟨hfine, res, Option.mem_def.mpr hres, hp⟩ hcal
  · rfl

/-- **Fewer than a quarter of the pairs have a neutral back among the candidates.** A neutral back
among the candidates is a neutral back of the neutral rule, since both read the pair's difference
against `y^747 c_i`. So, outside the neutral regime, the bound of the neutral regime fails for
them too. -/
theorem hfew_of (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hcal : ¬ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hnot : ¬ RegimeR inp r) :
    4 * (inp.G.neutralBackPairs (OracleDenseFineRootNonNeutral.pairD r)
      (OracleDenseFineRootNonNeutral.resC r) (OracleDenseFineCycleStage.eOut k)
      (OracleDenseFineRootComplete.rootCand inp) Finset.univ).card < r.v2.lay.S.numForeground := by
  classical
  have hlt : 4 * (nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead).card <
      r.v2.lay.S.numForeground := by
    by_contra h
    exact hnot ⟨hfine, hcal, hpos, by omega⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Finset.card_le_card fun s hs => ?_)) hlt
  obtain ⟨-, l, -, hl⟩ := BipOpenGraph.mem_neutralBackPairs.mp hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, fun i hi => ?_⟩
  have h := hl i hi
  have hc : OracleDenseFineNeutral.cRow r.v2.lay.S r.v2.full.sv i =
      OracleDenseFineRootNonNeutral.resC r i := by
    unfold OracleDenseFineNeutral.cRow OracleDenseFineRootNonNeutral.resC
    rw [hr.v2.c0_eq, hr.v2.sv_eq]
  show |OracleDenseFineNeutral.dN r.v2.lay.S r.v2.fgRead s i| ≤
    OracleDenseFineNeutral.eBack k * OracleDenseFineNeutral.cRow r.v2.lay.S r.v2.full.sv i
  rw [hc, OracleDenseFineNeutral.dN, OracleDenseFineNeutral.abs_dO]
  exact h

end RootFacts

/-! ## Part 3: No refunds on a graph division at the root

We follow every leaf of the root nonneutral step with its children run through `recG`. -/

section RootLeaves

open LeanCubic.UpperBound.OracleDenseFineCycleStage (LowOut HighOut classify pickBig lowStage
  highStage)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (signedPick opPick)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (rootLow fgBad fgPick CycleSites)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut MidStage)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (finePipe TailOf)
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady PassOut nomStageP)
open LeanCubic.UpperBound.OracleDenseFineRootPassTail (passTail witBranch layTail refineTree pipeZ
  passF5Z)
open LeanCubic.UpperBound.OracleDenseFineNeutralSettle610 (leaves_runChildLoops)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- The leaf fact of the low window: a returned outcome holds no refunds on a graph division. -/
def LowNR {c' : ℕ} : LowOut c' k → Prop
  | .disc o => GraphNoRefund o
  | .wit _ _ _ => True
  | .pass _ _ => True

lemma gnr_signedPick (X Y : CakeSlot) (w : Fin k) (xw yw xr yr : ℝ) :
    GraphNoRefund (signedPick inp X Y w xw yw xr yr) := by
  unfold signedPick
  split_ifs <;> trivial

lemma gnr_pickBig (sv : Fin k → ℝ) (X Y : CakeSlot) (xv yv : Fin k → ℝ) :
    ∀ d, pickBig inp sv X Y xv yv = some d → GraphNoRefund d := by
  unfold pickBig
  split_ifs
  · intro d hd
    cases hd
    exact gnr_signedPick _ _ _ _ _ _ _
  · intro d hd
    cases hd

/-- A verdict is a discrepancy. -/
lemma leaves_classify (sv : Fin k → ℝ) (X Y : CakeSlot) :
    Leaves (fun o => ∀ d, o = some d → GraphNoRefund d) (classify inp sv X Y) := by
  unfold classify
  exact (Leaves.triv _).bind fun xv _ => (Leaves.triv _).map fun yv _ => gnr_pickBig sv X Y xv yv

lemma leaves_lowStage (sv : Fin k → ℝ) (W Z : CakeSlot) (wW : Fin k → ℝ) {c' : ℕ}
    (w : Fin c' → Fin k) (tA tB : Fin c' → ℝ) (u : ℝ) :
    Leaves LowNR (lowStage inp sv W Z wW w tA tB u) := by
  classical
  unfold lowStage
  refine (Leaves.triv _).bind fun mk _ => (Leaves.triv _).bind fun hZ _ => ?_
  split_ifs with h
  · refine (Leaves.triv _).bind fun XY _ => (leaves_classify sv _ _).map fun o ho => ?_
    cases o with
    | some d => exact ho d rfl
    | none => trivial
  · exact .pure trivial

lemma gnr_fgBad (r : FinePrelimReady n K k) : GraphNoRefund (fgBad inp r) := by
  classical
  unfold fgBad
  split_ifs
  · unfold fgPick
    split_ifs <;> trivial
  · trivial

/-- **The low window of the root returns only discrepancies.** -/
lemma leaves_rootLow (r : FinePrelimReady n K k) (Z : CakeSlot) {c' : ℕ} (w : Fin c' → Fin k)
    (s : Fin c' → Fin r.v2.lay.S.numForeground) : Leaves LowNR (rootLow inp r Z w s) := by
  classical
  unfold rootLow
  split_ifs
  · exact (Leaves.triv _).bind fun _ _ => leaves_lowStage _ _ _ _ _ _ _ _
  · exact .pure (gnr_fgBad r)

lemma gnr_opPick (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    GraphNoRefund (opPick inp r s₀ i) := by
  unfold opPick
  split_ifs <;> trivial

lemma leaves_highStage (sv : Fin k → ℝ) (i : Fin k) (W Zhost spare Z : CakeSlot)
    (Lr Rr : List CakeSlot) (lam : ℝ) :
    Leaves (fun h => ∀ d, h = HighOut.disc d → GraphNoRefund d)
      (highStage inp sv i W Zhost spare Z Lr Rr lam) := by
  unfold highStage
  refine (Leaves.triv _).bind fun XY _ => (leaves_classify sv _ _).map fun o ho => ?_
  cases o with
  | some d => intro d' e; cases e; exact ho d rfl
  | none => intro d' e; cases e

/-- **The nominations return only discrepancies.** -/
lemma leaves_nomStageP (res : CalibrationPrefixResult (Fin k)) (o : OrientedReady inp)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    Leaves (fun x => ∀ out, x = PassOut.disc out → GraphNoRefund out)
      (nomStageP inp res o steps recut) := by
  classical
  unfold nomStageP
  refine (Leaves.triv _).bind fun zr _ => (Leaves.triv _).bind fun tbl _ =>
    (Leaves.triv _).bind fun dv _ => ?_
  unfold OracleDenseFineRootPass.nominate
  split_ifs
  · refine (Leaves.triv _).bind fun g _ => ?_
    unfold OracleDenseFineRootPass.checkStage
    split_ifs
    · refine (leaves_highStage _ _ _ _ _ _ _ _ _).bind fun h hh => ?_
      cases h with
      | disc d =>
          unfold OracleDenseFineRootPass.afterHigh
          exact .pure fun out e => by cases e; exact hh d rfl
      | wit X Y =>
          unfold OracleDenseFineRootPass.afterHigh
          exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ out e => nomatch e
    · exact .pure fun out e => nomatch e
  · exact .pure fun out e => nomatch e

/-- **The preliminary stage of the oriented trial divides only on its entry account.** -/
lemma leaves_layTail (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (D : CycleSites k r.v2.lay.S.numForeground) (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot))
    (ε : Fin D.c₂ → Bool) :
    Leaves (fun o => ∀ out, o = .inl out → GraphNoRefund out) (layTail inp r hk D bd ε) := by
  unfold layTail
  refine (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure fun out h => by cases h; trivial
  | none =>
      refine (Leaves.triv _).bind fun vWs _ =>
        (OracleDenseMasterV4.leaves_afterTestsV2_done inp hk _ _ _ _ _ _ _ _ _).map fun o ho => ?_
      have h2 := OracleDenseMasterV4.finePost_done inp ho
      intro out hout
      cases hfp : OracleDenseFinePrelim.finePost inp o with
      | done out' =>
          rw [hfp] at hout h2
          cases hout
          exact h2
      | ready r' =>
          rw [hfp] at hout
          cases hout

/-- The refinement returns only discrepancies. -/
lemma leaves_refineTree (r : FinePrelimReady n K k) (D : CycleSites k r.v2.lay.S.numForeground)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (ε : Fin D.c₂ → Bool) (rε : FinePrelimReady n K k) :
    Leaves (fun o => ∀ out, o = .inl out → GraphNoRefund out)
      (refineTree inp r D nav wv cp ε rε) := by
  classical
  unfold refineTree
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => ?_
  split_ifs
  · intro out h
    cases h
    trivial
  · intro out h
    cases h

variable (hel : inp.G.IsElementary)
include hel

/-- **The pipeline of a root tail holds no refunds on a graph division**, leaf by leaf, when every
leaf of the children's runner holds none. -/
theorem leaves_finePipeG {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hlv : ∀ blk' c, Leaves GraphNoRefund (rec blk' c)) (blk : Fin k → β)
    (r : FinePrelimReady n K k) {α : Type} (mid : MidStage n K k α) (tail : TailOf n K k α)
    (hmid : ∀ st ext steps recut,
      Leaves (fun o => ∀ out, o = .inl out → GraphNoRefund out) (mid st ext steps recut))
    (htail : ∀ x st ext steps recut, Leaves GraphNoRefund (tail x st ext steps recut)) :
    Leaves GraphNoRefund (finePipe rec blk inp r mid tail) := by
  unfold finePipe
  refine (OracleDenseMasterV4.leaves_zeroMErrStage inp r.v2).bind fun z hz => ?_
  rcases z with out | ⟨st, ext⟩
  · exact .pure (hz out rfl)
  refine (leaves_runChildLoops rec hlv blk inp st).bind fun L hg => ?_
  refine (OracleDenseMasterV4.runDenseF1Core_graphNoRefund hel _ blk hg).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr recut =>
      refine (hmid st ext _ recut).bind fun m hm => ?_
      cases m with
      | inl out => exact .pure (hm out rfl)
      | inr x => exact htail x st ext _ recut

/-- The low-window tail holds no refunds on a graph division, leaf by leaf. -/
theorem leaves_rootWitG {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hlv : ∀ blk' c, Leaves GraphNoRefund (rec blk' c)) (blk : Fin k → β)
    (r : FinePrelimReady n K k) (w : Fin k) (XS YS : CakeSlot) :
    Leaves GraphNoRefund (OracleDenseFineRootWit.runRootWitComplete rec blk inp r w XS YS) := by
  unfold OracleDenseFineRootWit.runRootWitComplete
  refine leaves_finePipeG hel rec hlv blk r _ _ (fun st ext steps recut => ?_)
    fun x st ext steps recut =>
      OracleDenseMasterV4.fineF5RunnerL_graphNoRefund hel _ _ _ _ _ _ _ _ _ _
        (fun _ _ _ => .pure trivial) fun _ _ => .pure trivial
  unfold OracleDenseFineRootTail.witMid
  exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ out h => nomatch h

/-- The branch of a witness interval below the threshold. -/
theorem leaves_witBranch {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hlv : ∀ blk' c, Leaves GraphNoRefund (rec blk' c)) (blk : Fin k → β)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ)
    (x : Fin D.c₂) : Leaves GraphNoRefund (witBranch rec blk inp r res D cp x) := by
  unfold witBranch
  refine (Leaves.triv _).bind fun XY _ => (leaves_classify _ _ _).bind fun o ho => ?_
  cases o with
  | some d => exact .pure (ho d rfl)
  | none => exact leaves_rootWitG hel rec hlv blk r _ _ _

/-- Section F.5 after the nominations. -/
theorem leaves_passF5Z (rε : FinePrelimReady n K k) (st : DensePrelimState n K k)
    (ext : OracleDenseAuditG3.DenseAuditExtData n K k) (o : OrientedReady inp)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (x : PassOut k o.c₃) (hx : ∀ out, x = PassOut.disc out → GraphNoRefund out) :
    Leaves GraphNoRefund (passF5Z inp rε st ext o steps recut x) := by
  cases x with
  | disc out => exact .pure (hx out rfl)
  | big =>
      exact OracleDenseMasterV4.fineF5RunnerL_graphNoRefund hel _ _ _ _ _ _ _ _ _ _
        (fun _ _ _ => .pure trivial) fun _ _ =>
          OracleDenseMasterV4.runFineNomCalExit_graphNoRefund hel rε _ _
  | pass nom g =>
      exact OracleDenseMasterV4.fineF5RunnerL_graphNoRefund hel _ _ _ _ _ _ _ _ _ _
        (fun _ _ _ => .pure trivial) fun _ _ =>
          OracleDenseMasterV4.runFineNomCalExit_graphNoRefund hel rε _ _
  | fail i X Y vX vY =>
      exact OracleDenseMasterV4.fineF5RunnerL_graphNoRefund hel _ _ _ _ _ _ _ _ _ _
        (fun _ _ _ => .pure trivial) fun _ _ => .pure trivial

/-- The passed tail after the refinement. -/
theorem leaves_pipeZ {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hlv : ∀ blk' c, Leaves GraphNoRefund (rec blk' c)) (blk : Fin k → β)
    (res : CalibrationPrefixResult (Fin k)) (rε : FinePrelimReady n K k)
    (st : DensePrelimState n K k) (ext : OracleDenseAuditG3.DenseAuditExtData n K k) (c₃ : ℕ)
    (cyc : Fin c₃ → OracleDenseFineRootPass.RefCyc inp) :
    Leaves GraphNoRefund (pipeZ rec blk inp res rε st ext c₃ cyc) := by
  unfold pipeZ
  refine (leaves_runChildLoops rec hlv blk inp st).bind fun L hg => ?_
  refine (OracleDenseMasterV4.runDenseF1Core_graphNoRefund hel _ blk hg).bind fun o ho => ?_
  cases o with
  | inl out => exact .pure (ho out rfl)
  | inr recut =>
      exact (leaves_nomStageP _ _ _ _).bind fun x hx => leaves_passF5Z hel rε st ext _ _ recut x hx

/-- **The passed tail holds no refunds on a graph division**, leaf by leaf. -/
theorem leaves_passTail {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hlv : ∀ blk' c, Leaves GraphNoRefund (rec blk' c)) (blk : Fin k → β)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) :
    Leaves GraphNoRefund (passTail rec blk inp r res D) := by
  classical
  unfold passTail
  split_ifs with hk hfg
  · refine (Leaves.triv _).bind fun bd _ => (Leaves.triv _).bind fun rd _ =>
      (Leaves.triv _).bind fun cp _ => (Leaves.triv _).bind fun rf _ => ?_
    split_ifs with hx
    · exact leaves_witBranch hel rec hlv blk r res D cp _
    · refine (leaves_layTail r hk D bd _).bind fun o ho => ?_
      cases o with
      | inl out => exact .pure (ho out rfl)
      | inr rε =>
          refine (leaves_refineTree r D _ _ cp _ rε).bind fun z hz => ?_
          cases z with
          | inl out => exact .pure (hz out rfl)
          | inr p => exact leaves_pipeZ hel rec hlv blk res rε p.1 p.2 _ _
  · exact .pure (gnr_fgBad r)
  · exact .pure trivial

end RootLeaves

section RootStep

open LeanCubic.UpperBound.OracleDenseFineRootPassTail (runRootFineNonNeutralComplete
  runRootFineNonNeutralComplete_spec C_w_root_nonneutral_complete)
open LeanCubic.UpperBound.OracleDenseFineNeutralSettle610 (recG recG_spec leaves_recG)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k}

/-- **Every leaf of the root nonneutral step reached by legal replies holds no refunds on a graph
division**, with the children run through `recG`. -/
theorem leavesV_rootNN (hCw : C_w_root_nonneutral_complete ≤ C_w)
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
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (res : CalibrationPrefixResult (Fin k)) :
    LeavesV V GraphNoRefund (runRootFineNonNeutralComplete (recG rec) blk inp r res) := by
  classical
  have hel := hinp.elementary
  have hlv : ∀ blk' c, Leaves GraphNoRefund (recG rec blk' c) := leaves_recG rec
  have hCo : OracleDenseFineRootOPF5.C_w_root_op_complete ≤ C_w := le_trans (le_max_right _ _) hCw
  unfold runRootFineNonNeutralComplete
  split_ifs with h h2 hbig
  · refine LeavesV.of_leaves ((leaves_rootLow r res.Z _ _).bind fun lo hlo => ?_)
    cases lo with
    | disc o => exact .pure hlo
    | wit x X Y => exact leaves_rootWitG hel (recG rec) hlv blk r _ X Y
    | pass mk hZ => exact leaves_passTail hel (recG rec) hlv blk r res _
  · exact .pure (gnr_opPick _ _ _)
  · exact (OracleDenseMasterV4.leavesV_of_specDep (OracleDenseMasterV4.rootOP_graphNoRefund hCo hinp
      hdense hroot hedges href (recG rec) blk hBb hb hcontig
      (fun blk' c h1 h2 h3 h4 h5 => recG_spec (hrec blk' c h1 h2 h3 h4 h5)) hr hfine
      h2.choose_spec.choose_spec hbig)).mono fun out ⟨_, hq⟩ => hq.2
  · exact .pure trivial

/-- **The root nonneutral step returns no refunds on a graph division**, with the guarantee of
`runRootFineNonNeutralComplete_spec`, when its children run through `recG` and meet
`MasterPostV4`. -/
theorem rootNN_spec (hCw : C_w_root_nonneutral_complete ≤ C_w)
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
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpass : res.passed = true) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hfew : 4 * (inp.G.neutralBackPairs (OracleDenseFineRootNonNeutral.pairD r)
      (OracleDenseFineRootNonNeutral.resC r) (OracleDenseFineCycleStage.eOut k)
      (OracleDenseFineRootComplete.rootCand inp) Finset.univ).card < r.v2.lay.S.numForeground)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ChildLink inp r.v2.st) :
    SpecDep V (fun out q => ((q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) ∧ GraphNoRefund out)
      (runRootFineNonNeutralComplete (recG rec) blk inp r res) :=
  OracleDenseMasterV3.specDep_and_leavesV
    (runRootFineNonNeutralComplete_spec hCw hinp hdense hroot hedges href (recG rec) blk hBb hb
      hcontig (OracleDenseMasterV4.hrec_masterPost
        (fun blk' c h1 h2 h3 h4 h5 => recG_spec (hrec blk' c h1 h2 h3 h4 h5)))
      hr hfine hres hpass hpos hfew hz hcls hlink)
    (leavesV_rootNN hCw hinp hdense hroot hedges href rec blk hBb hb hcontig hrec hr hfine res)

end RootStep

/-! ## Part 4: The dense level -/

section Step

open LeanCubic.UpperBound.OracleDenseEqualCompComplete (runEqualCompComplete ChildLink
  C_w_eqc_complete)
open LeanCubic.UpperBound.OracleDenseFineNeutralSettle610 (runNeutralFineComplete recG
  C_w_neutral_complete)
open LeanCubic.UpperBound.OracleDenseFineRootPassTail (runRootFineNonNeutralComplete
  C_w_root_nonneutral_complete)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)

variable {n K k : ℕ}

open Classical in
/-- **A dense level after a ready hand-off**: the four regimes of `OracleDenseEqualCompComplete`,
the neutral fine regime, and the root nonneutral fine regime. -/
noncomputable def runReady {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨ (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨
      CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal) then
    runEqualCompComplete rec blk inp r
  else if RegimeR inp r then runNeutralFineComplete rec blk inp r
  else match r.v2.cal with
    | some res => runRootFineNonNeutralComplete (recG rec) blk inp r res
    | none => .pure (nilOut inp)

/-- **One dense level**: the preliminary stage with the sites `masterSites`, then `runReady` on a
ready hand-off. -/
noncomputable def runDenseLevelStepV4 {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (OracleDenseMasterV3.runDenseFinePrelimR inp masterSites).bind fun o =>
    match o with
    | .done out => .pure out
    | .ready r => runReady rec blk inp r

/-- The constant of the level: that of each regime and of the preliminary stage. -/
noncomputable def C_w_master : ℝ :=
  max C_w_eqc_complete (max C_w_neutral_complete
    (max C_w_root_nonneutral_complete OracleDenseFinePrelim.C_w_fine_prelim))

lemma C_w_master_pos : 0 < C_w_master :=
  lt_of_lt_of_le OracleDenseEqualCompComplete.C_w_eqc_complete_pos (le_max_left _ _)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **A dense level after a ready hand-off returns an outcome with the guarantee of the audit
within `33/64` of the level budget, with no refunds on a graph division.** -/
theorem runReady_spec (hCw : C_w_master ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hsp : j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (href : j₀ = inp.j → inp.r_ref = OracleDensePrelim.heavyBuyer inp)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hsite : RuleSiteFact masterSites inp r)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ChildLink inp r.v2.st) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out ∧ GraphNoRefund out) (runReady rec blk inp r) := by
  classical
  have hCe : C_w_eqc_complete ≤ C_w := (le_max_left _ _).trans hCw
  have hCn : C_w_neutral_complete ≤ C_w := ((le_max_left _ _).trans (le_max_right _ _)).trans hCw
  have hCr : C_w_root_nonneutral_complete ≤ C_w :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hCw
  have hCw0 : 0 ≤ C_w := le_trans C_w_master_pos.le hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runReady
  by_cases h1 : r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨
      (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)
  · rw [ite_eq_left h1]
    exact (OracleDenseMasterV4.equalComp_graphNoRefund hCe hinp hdense hpub hsp rec blk hBb hb
      hcontig hrec hr hz hcls hlink (sitesReady_of_master hinp hsite) h1).mono
      fun out q ⟨⟨hq, ha⟩, hg⟩ => ⟨by linarith, ha, hg⟩
  rw [ite_eq_right h1]
  by_cases h2 : RegimeR inp r
  · rw [ite_eq_left h2]
    exact OracleDenseFineNeutralSettle610.runNeutralFineComplete_spec hCn hinp hdense hpub hsp rec
      blk hBb hb hcontig hrec hr h2 (rule_neutral_of_master hsite h2) hz hcls hlink
  rw [ite_eq_right h2]
  have hnE : r.v2.lay.S.kind ≠ .equal := fun h => h1 (Or.inl h)
  have hnC : r.v2.lay.S.kind ≠ .comparable := fun h => h1 (Or.inr (Or.inl h))
  have hpos : ∀ i, 0 < r.v2.lay.S.bVal i := fun i => by
    by_contra h
    exact h1 (Or.inr (Or.inr (Or.inl ⟨i, h⟩)))
  have hcal : ¬ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal) := fun h =>
    h1 (Or.inr (Or.inr (Or.inr h)))
  have hfine : r.v2.lay.S.kind = .fine := by
    cases hk : r.v2.lay.S.kind with
    | equal => exact absurd hk hnE
    | comparable => exact absurd hk hnC
    | fine => rfl
  have hroot := root_of_not_regime hinp hr hfine hcal hpos h2
  obtain ⟨res, hres⟩ := cal_some_root hr hfine (href hroot) hpos
  rw [hres]
  exact (rootNN_spec hCr hinp hdense hroot (hsp hroot) (href hroot) rec blk hBb hb hcontig hrec hr
    hfine hres (passed_of hres hfine hcal) hpos (hfew_of hr hfine hcal hpos h2) hz hcls
    hlink).mono fun out q ⟨⟨hq, ha⟩, hg⟩ => ⟨by linarith, ha, hg⟩

/-- **One dense level meets `MasterPostV4`**, as `DenseLevelStepRunnerV4` asks. The preliminary
stage fits `30/64` of the level budget, and the level after a ready hand-off fits `33/64`. -/
theorem runDenseLevelStepV4_spec (hCw : C_w_master ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hcs : ClassSizeInv K inp)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hsp : j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (href : j₀ = inp.j → inp.r_ref = OracleDensePrelim.heavyBuyer inp)
    {β : Type} [DecidableEq β] (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c)) :
    SpecDep V (MasterPostV4 C_w V inp blk) (runDenseLevelStepV4 rec blk inp) := by
  have hCf : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hCw
  have hCw0 : 0 ≤ C_w := le_trans C_w_master_pos.le hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K :=
    hBb.trans (OracleDenseH1Recut.pow_le_Bmax hb)
  unfold runDenseLevelStepV4
  refine (OracleDenseFinePrelim.specDep_and_leaves
    (OracleDenseEqualCompComplete.runDenseFinePrelim_ready_extra_link hCf masterSites hinp hdense
      hcs blk hB hcontig)
    (OracleDenseMasterV4.leaves_runDenseFinePrelimR_done inp masterSites)).bind
    fun o q₁ ⟨⟨hq₁, hext, hlink⟩, hdone⟩ => ?_
  cases o with
  | done out =>
      have ha : AuditPost C_w V inp blk out := hext
      have hg : GraphNoRefund out := hdone
      refine .pure ⟨⟨⟨?_, ha.1⟩, ha.2.1, ha.2.2⟩, hg⟩
      push_cast
      linarith
  | ready r =>
      have hR : OracleDenseMasterV3.ReadyExtra j₀ V inp masterSites r := hext
      have hl : ChildLink inp r.v2.st := hlink
      refine (runReady_spec hCw hinp hdense hpub hsp href rec blk hBb hb hcontig hrec hR.valid
        hR.site hR.zero (fun a => ⟨hR.child_cls a, hR.child_pub a⟩) hl).mono
        fun out q₂ ⟨hq₂, ha, hg⟩ => ⟨⟨⟨?_, ha.1⟩, ha.2.1, ha.2.2⟩, hg⟩
      push_cast
      linarith

/-- **The dense level of the recursion of version 4, in every regime.** -/
noncomputable def denseLevelStepRunnerV4 : DenseLevelStepRunnerV4 where
  C_w_step := C_w_master
  C_w_step_pos := C_w_master_pos
  run := fun rec blk inp => runDenseLevelStepV4 rec blk inp
  spec := by
    intro C_w hCw n K k V j₀ inp hinp hdense hcs hpub hsp _ href β _ blk b hBb hb hcontig rec hrec
    exact runDenseLevelStepV4_spec hCw hinp hdense hcs hpub hsp href blk hBb hb hcontig rec hrec

end Step

end LeanCubic.UpperBound.OracleDenseStepRunnerV4

namespace LeanCubic.UpperBound

/-- **The `O(n^3)` upper bound.** There is a constant `C` such that for every `n ≥ 1` some
Robertson–Webb protocol on `n` buyers runs within `C n^3` queries. -/
theorem cubic_upper_bound_proof :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  OracleDenseMasterV4.cubic_upper_bound_of_v4_step
    OracleDenseStepRunnerV4.denseLevelStepRunnerV4

end LeanCubic.UpperBound
