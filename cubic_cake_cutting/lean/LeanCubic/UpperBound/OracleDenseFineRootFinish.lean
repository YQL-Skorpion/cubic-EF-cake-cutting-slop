import LeanCubic.UpperBound.OracleDenseFineRootTail
import LeanCubic.UpperBound.OracleDenseMasterV3

/-!
# The root nonneutral fine step with one runner of Section F.5

`OracleDenseFineRootTail` carries the root nonneutral fine regime through the trial, the recut,
the probe and Section F.5, but it leaves three exits as callbacks: the funded exchange, the funded
one-piece exit and the passed nomination stage. This module puts the probe, Section F.5, the
private-price payment and the exchange behind one runner (`FineF5Runner`). We want each tail of the
regime to need only this runner and the exits that are specific to it. We close the low-window
tail and the calibrated exit of the one-piece tail, and we prove what the funded one-piece exit
learns from the trial. The funded one-piece exit and the passed cycle tail stay callbacks, for the
reasons given below.

## The runner of Section F.5

A tail hands the runner its auxiliary demand, its extra transfer demand with a witness, and two
exits, namely the exit of a funded auxiliary demand and the calibrated exit. The runner works with
the precision of Section G.4, `t = N^{-83}` and `e_* = N^{-996}`. The exits receive the context of
the probe after close shares on these callbacks (`fineCb`), the rebalancing of the retained account
(`RebOK`), and either the funding of the attaining auxiliary demand (`AuxCtx`) or that every demand
is unfunded (`CalCtx`). The runner fits `16/64` of the level budget when the auxiliary exit fits
`3/64` and the calibrated exit `5/64`.

## What the module proves

1. *The pipeline of a tail* (Part 2). The stages of `OracleDenseFineRootTail.rootPipe` up to the
   middle stage, followed by the tail's call of the runner, fit `20/64` of the level budget
   (`finePipe_spec`).
2. *The low-window tail* (Part 3). The witness's separation of the signed pair becomes her extra
   demand. Its witness is the reference buyer with the hosts `W_0` and the calibration host, and the
   witness is linked to the reference buyer, since both lie in a retained component (`reach_ref`,
   `witWit_ok`). The tail needs no callback besides the runner (`rootWitF5_spec`).
3. *Proposition 3.3.5 from a head of `J`* (Part 4). When the moved piece starts at a candidate head
   `h₀ ∈ J`, the gains need bounds only at the readers of `J` (`onePiece_pays_J`).
4. *The one-piece tail* (Part 5). As on line 2801 of the paper, the auxiliary demand lives on the
   readers of `J` (`opAuxJ`). The calibrated exit is out of reach (`opJ_cal_absurd`). At the funded
   exit, the attaining row reads a head of `J`, which is the hypothesis `hatt` of
   `OracleDenseFineRootComplete.rootOnePiece_done`. The anchor funds every reader of a head, and the
   bank ratio of equation (2942) holds in every row (`opFacts_of_ctx`, `bank_ratio_of_wit`). With
   these facts, every one-piece placement from a head of `J` pays once its backups are near `Q` and
   its saved table has an affordable matching (`opPaysJ`).
5. *The sites of the cycle pairs* (Part 6). If the preliminary stage chose its sites by
   `rootCycleSites`, the layout places the pair of every cycle of the regime at its head and its back
   title (`site_of_rule`).
6. *The assembly* (Part 7). `runRootFineComplete_spec` proves the `32/64` bound with `AuditPost`,
   given the runner, the funded one-piece exit and the passed tail.

## What stays open, and why

* *The funded one-piece exit* (`RootOPExit`). The paper places `P` at a head `h₀ ∈ J` and a public
  near-stock backup `D_h` at every other head, `10 d_j - 1` of them. In the layouts of
  `OracleDensePrelimV2`, the only whole stock pieces at a title other than the depot are its two
  home backups and the arms placed there. The stock has only `m = ⌈K / T_j⌉ ≤ d_j + 1` pairs, so the
  near arms `Q_s` cannot serve as all the backups. The stock bounds a home backup only for the
  readers of its title and of the depot (`hHomeBackupBound`), so home backups serve only with `h₀`
  the depot. Then the readers of the depot need bounded gains as well, so their demands must be
  checked too, and the attaining row may read the depot alone, where Proposition 3.3.5 has no gain
  at a head. So, the exit needs a layout that holds near-stock backups at the heads. Once it has
  one, `opPaysJ` gives the payment.
* *The passed cycle tail* (`RootPassTail`). The paper orients the cycles before the trials
  (line 2716). The face debits of a witness at her head depend on which arm sits there, so the
  trial must run on children whose tables carry these debits, and layout `0` must place the
  oriented pairs. Such a state places other pieces than the ready hand-off, so the probe's
  hypothesis `SamePhys` with the ready hand-off fails, and the state needs its own validity and audit
  extension. This is a new preliminary stage, not a stage after the ready hand-off.

## Where this departs from the prompt

* *No new site rule for the one-piece regime.* The prompt's injection of `J \ {h₀}` into the pairs
  other than `s₀` does not exist. Fine stock has `numForeground = stockM K j = ⌈K / T_j⌉`, while
  `J.card = 10 cutoffD K j = 10 ⌊K / T_j⌋`, so `J.card > numForeground` for `cutoffD K j ≥ 1`.
* *The exits of the runner* receive the raw facts of the probe (`PFunded`, the attaining auxiliary
  demand, the unfunded demands), from which the prompt's derived bounds follow.
* *The passed tail is one callback.* The prompt's plan runs a new oriented trial, so the pipeline
  of the other tails does not apply to it. The callback receives the runner of Section F.5, the
  passed marks and the sites of the cycle pairs.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootFinish

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The runner of Section F.5 at the fine root

We want the three tails of the root regime to share one runner for the probe and Section F.5. The
runner receives the demands that a tail adds, namely an auxiliary demand and an extra transfer
demand with its witness, and two exits that the tail supplies: the exit of a funded auxiliary
demand and the calibrated exit. Everything else that Section F.5 does stays inside the runner: the
probe, the marks of the anchor, the share stage, the private-price payment of Lemma D.1 and the
exchange of Proposition 3.3.4. The tails call the runner with the precision of Section G.4, so we
fix this precision in the callbacks that the contexts of the exits refer to (`fineCb`). -/

section F5Runner

open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp ProbeCallbacks PSmallECtx PFunded demP)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm RebalOK)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom depot₀)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut)

variable {n K k : ℕ}

/-- The witness of an extra demand of a row: a buyer `r_other`, two special slots `s₁`, `s₂` of
the stock, and two slots `X ⊆ s₁`, `Y ⊆ s₂`. -/
structure ExtraWit (k : ℕ) where
  r_other : Fin k
  s₁ : Fin 8
  s₂ : Fin 8
  X : CakeSlot
  Y : CakeSlot

/-- **The witnesses of the extra demands.** Every positive extra demand of row `i` is at most `N^5`
times row `i`'s separation of `X` and `Y`. Here `X` and `Y` lie in two different special slots,
whole at the depot of the layout opposite to the extra demand's layout, and a buyer linked to `i`
values them equally. -/
def ExtraWitOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2)
    (wit : Fin k → ExtraWit k) : Prop :=
  ∀ i, 0 < extraD i → (wit i).s₁ ≠ (wit i).s₂ ∧
    (wit i).X.toSet ⊆ (atom r.lay.S (.sp (wit i).s₁)).toSet ∧
    (wit i).Y.toSet ⊆ (atom r.lay.S (.sp (wit i).s₂)).toSet ∧
    atom r.lay.S (.sp (wit i).s₁) ∈ (r.st.layout (extraLay i).rev).placed (depot₀ inp) ∧
    atom r.lay.S (.sp (wit i).s₂) ∈ (r.st.layout (extraLay i).rev).placed (depot₀ inp) ∧
    inp.mval V (wit i).r_other (wit i).X.toSet = inp.mval V (wit i).r_other (wit i).Y.toSet ∧
    (OracleDensePrelim.linkGraph inp).Reachable i (wit i).r_other ∧
    extraD i ≤ N_prec k ^ 5 * |inp.mval V i (wit i).X.toSet - inp.mval V i (wit i).Y.toSet|

/-- The demands of a tail are nonnegative and fit the anchor. -/
def DemOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (aux_p extraD : Fin k → ℝ) :
    Prop :=
  (∀ i, 0 ≤ aux_p i) ∧
    (∀ i, KtaxF k * aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)) ∧
    (∀ i, 0 ≤ extraD i) ∧
    (∀ i, KtaxF k * extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))

/-- **The callbacks of the fine root** with the precision of Section G.4, `t = N^{-83}` and
`e_* = N^{-996}`, the demands of a tail and its default retained layout. The contexts of the exits
refer to them, and their own exits are never run. -/
noncomputable def fineCb (inp : EnclosedLevelInput n K k) (aux_p extraD : Fin k → ℝ)
    (extraLay : Fin k → Fin 2) (dst : Fin 2) : ProbeCallbacks n K k where
  mode_t := ypow k 83
  mode_eStar := ypow k 996
  aux_p := aux_p
  extraD := extraD
  extraLay := extraLay
  defaultDst := dst
  runAux := fun _ _ => .pure (nilOut inp)
  runFit := fun _ _ => .pure (nilOut inp)
  runExch := fun _ _ => .pure (nilOut inp)
  runCal := fun _ => .pure (nilOut inp)

/-- The close-shares outcome holds the retained account after a passed rebalancing, with the
anchor cut at the mark `xR`. -/
def RebOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (D : SmallEData k) : Prop :=
  ∃ G' xR, RebalOK V inp D.d G' xR ∧ D.acct = D.d.retAcct inp.G G' xR 0 0 0 ∧ D.R = D.d.anchor xR

/-- **What the exit of a funded auxiliary demand knows**: the context of the probe after close
shares, the funding of row `u`'s demand, the auxiliary demand attaining it, and the rebalancing. -/
structure AuxCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (aux_p extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2) (dst : Fin 2)
    (res : OracleDenseF5Probe.RecutProbeRes k) (u : Fin k) (D : SmallEData k) : Prop where
  ctx : PSmallECtx C_w j₀ V inp r st ext steps recut (fineCb inp aux_p extraD extraLay dst) res u D
  funded : PFunded V inp st (fineCb inp aux_p extraD extraLay dst) res u D
  attain : aux_p u = demP st res (fineCb inp aux_p extraD extraLay dst) u
  reb : RebOK V inp D

/-- **What the calibrated exit knows**: the context of the probe after close shares, every demand
unfunded at the trigger `t = N^{-83}`, and the rebalancing. -/
structure CalCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (aux_p extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2) (dst : Fin 2)
    (res : OracleDenseF5Probe.RecutProbeRes k) (u : Fin k) (D : SmallEData k) : Prop where
  ctx : PSmallECtx C_w j₀ V inp r st ext steps recut (fineCb inp aux_p extraD extraLay dst) res u D
  unfunded : ∀ a, KtaxF k * demP st res (fineCb inp aux_p extraD extraLay dst) a <
    ypow k 83 * D.cV a
  reb : RebOK V inp D

/-- **The runner of Section F.5 at the fine root.** On the refined state of a root entrance with
fine stock, given demands that fit the anchor and witnesses of the extra demands, it runs the
probe and Section F.5 within `16/64` of the level budget and returns an outcome with the guarantee
of the audit, whenever the exit of a funded auxiliary demand fits `3/64` and the calibrated exit
fits `5/64` of the level budget. The private-price payment and the exchange are its own. -/
structure FineF5Runner where
  C_w_f5 : ℝ
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → PrelimV2Ready n K k → DensePrelimState n K k →
    DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
    (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → Fin 2) → (Fin k → ExtraWit k) → Fin 2 →
    (SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)) →
    (SmallEData k → RWTree n (EnclosedLevelOutcome k)) → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_f5 ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (aux_p extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2) (wit : Fin k → ExtraWit k)
    (dst : Fin 2) (runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k))
    (runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)),
    j₀ = inp.j → r.lay.S.kind = .fine → RunHyp C_w j₀ V inp blk r st ext steps recut →
    (∀ i, st.bErr i = 0) → DemOK V inp aux_p extraD → ExtraWitOK V inp r extraD extraLay wit →
    (∀ res u D, AuxCtx C_w j₀ V inp r st ext steps recut aux_p extraD extraLay dst res u D →
      SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (runAux D u)) →
    (∀ res u D, CalCtx C_w j₀ V inp r st ext steps recut aux_p extraD extraLay dst res u D →
      SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (runCal D)) →
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (run inp r st ext steps recut aux_p extraD extraLay wit dst runAux runCal)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {aux_p extraD : Fin k → ℝ} {extraLay : Fin k → Fin 2} {dst : Fin 2}
  {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {D : SmallEData k}

/-- No funded auxiliary demand when there is none. -/
lemma AuxCtx.absurd_zero (h : AuxCtx C_w j₀ V inp r st ext steps recut aux_p extraD extraLay dst
    res u D) (h0 : ∀ i, aux_p i = 0) : False :=
  OracleDenseFineRootTail.aux_absurd (cb := fineCb inp aux_p extraD extraLay dst) h0 h.funded
    h.attain

end F5Runner

/-! ## Part 2: The pipeline of a tail

Every tail runs the stages of `OracleDenseFineRootTail.rootPipe` up to its middle stage: the
zero-error refinement, the two layouts on the refined tables, the audit core and the middle stage.
Then it calls the runner of Section F.5 with its own demands and exits (`finePipe`). The
specification is that of `rootPipe_spec`, with the last stage given by the tail
(`finePipe_spec`). -/

section Pipe

open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp zeroMErrStage_spec)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut MidStage stHandOff zOK_of_post
  runDenseF1CoreS_spec frag2_intactS small_stages_le)

variable {n K k : ℕ}

/-- What a tail runs after its middle stage, on the refined state, its records and the recut
grants. -/
abbrev TailOf (n K k : ℕ) (α : Type) : Type :=
  α → DensePrelimState n K k → DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k)

/-- **The pipeline of a tail at the root**: the zero-error refinement, the two layouts, the audit
core, the middle stage, and the tail's last stage. -/
noncomputable def finePipe {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) {α : Type}
    (mid : MidStage n K k α) (tail : TailOf n K k α) : RWTree n (EnclosedLevelOutcome k) :=
  (zeroMErrStage inp r.v2).bind fun z =>
    match z with
    | .inl out => .pure out
    | .inr p =>
      (OracleDenseMasterV2.runChildLoops rec blk inp p.1).bind fun L =>
        (runDenseF1Core inp (stHandOff p.1 p.2 0 fun _ => .pure (nilOut inp)) blk
            (pairSteps L.1 L.2)).bind fun o =>
          match o with
          | .inl out => .pure out
          | .inr recut =>
              (mid p.1 p.2 (pairSteps L.1 L.2) recut).bind fun m =>
                match m with
                | .inl out => .pure out
                | .inr x => tail x p.1 p.2 (pairSteps L.1 L.2) recut

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the pipeline.** As `rootPipe_spec`: if the middle stage fits `1/64` of the
level budget and the last stage fits `16/64` on every state with no compression error that meets
the probe's hypotheses, the pipeline returns an outcome with the guarantee of the audit within
`20/64` of the level budget. -/
theorem finePipe_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    {α : Type} (mid : MidStage n K k α) (tail : TailOf n K k α)
    (P : α → DensePrelimState n K k → DenseAuditExtData n K k →
      (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) → Prop)
    (hmid : ∀ st ext steps recut, RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
      (∀ i, st.bErr i = 0) →
      SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
        (∀ x, o = .inr x → P x st ext steps recut)) (mid st ext steps recut))
    (htail : ∀ x st ext steps recut, RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
      (∀ i, st.bErr i = 0) → P x st ext steps recut →
      SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (tail x st ext steps recut)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (finePipe rec blk inp r mid tail) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := one_le_A hinp
  unfold finePipe
  refine (SpecDep.of_spec (zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2 hz)).bind
    fun z m₀ ⟨hz0, hm₀⟩ => ?_
  have hm₀' : (m₀ : ℝ) ≤ 6 * k := by exact_mod_cast hm₀
  rcases z with out | ⟨st, ext⟩
  · refine .pure ⟨?_, hz0.1⟩
    push_cast; linarith
  have hZ := zOK_of_post hinp hr hroot hz0
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec hZ.st_valid
    (fun a => (hZ.loopI hcls a).1) (fun a => (hZ.loopI hcls a).2)).bind
    fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hr hZ.st_valid hZ.ext_valid hZ.same
    hZ.co 0 (fun _ => .pure (nilOut inp)) hch).bind fun o m₂ ⟨hm₂, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast; linarith
  have hh : RunHyp C_w j₀ V inp blk r.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hZ.same, hZ.st_valid, hZ.ext_valid, hZ.free, hch,
      fun a => (ho a).1, fun a => (ho a).2.1,
      fun a => frag2_intactS hinp hdense hBmax hcontig hr hZ.st_valid hZ.same hZ.co hch a (ho a).1,
      fun a => (ho a).2.2, hZ.co, hBmax, hcontig⟩
  refine (hmid st ext _ recut hh hZ.bErr0).bind fun x m₃ ⟨hm₃, hx1, hx2⟩ => ?_
  rcases x with out | x
  · refine .pure ⟨?_, hx1 out rfl⟩
    push_cast; linarith
  refine (htail x st ext _ recut hh hZ.bErr0 (hx2 x rfl)).mono
    fun out m₄ ⟨hm₄, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end Pipe

/-! ## Part 3: The tail of a signed pair of the low window

The low window returned a signed pair `(X, Y)` of angle `x`: `X` lies in `W_0`, `Y` in the
calibration prefix `Z`, both are worth the same to the reference buyer, and the witness `w = w_x`
separates them by at least `e_in c_w / 8`. As in `OracleDenseFineRootTail.rootWitTail`, the witness
reads both slots once more, and her separation becomes her extra transfer demand of layout `0`. Its
witness is the reference buyer with the hosts `W_0` and the calibration host, the special slots `0`
and `7` (`witWit`). The witness lies in the reference buyer's retained component, so she is linked
to the reference buyer (`reach_ref`). There is no auxiliary demand, and the calibrated exit is out
of reach (`wit_cal_absurd`). So, the runner of Section F.5 does all the work (`rootWitF5`). -/

section WitTail

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost refBuyers root_Z_sub
  inRetained_ref_of_heavyBuyer)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eIn)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom depot₀)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut witMid witMid_spec sp_mem_placed1
  wit_cal_absurd two_le_budget)
open LeanCubic.UpperBound.OracleDensePrelim (linkGraph InRetained heavyBuyer reachable_of_link)

variable {n K k : ℕ}

/-- The extra demand of the low-window tail: the witness's separation `|v_w(X) - v_w(Y)|`. -/
noncomputable def witExtra (w : Fin k) (v : ℝ × ℝ) (i : Fin k) : ℝ :=
  if i = w then |v.1 - v.2| else 0

/-- The witness of the extra demand: the reference buyer, with the hosts `W_0` and the
calibration host. -/
def witWit (inp : EnclosedLevelInput n K k) (XS YS : CakeSlot) (_ : Fin k) : ExtraWit k :=
  ⟨inp.r_ref, 0, 7, XS, YS⟩

/-- **The low-window tail** on the signed pair `(XS, YS)` of the witness `w`. -/
noncomputable def rootWitF5 (F5 : FineF5Runner) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (w : Fin k)
    (XS YS : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  finePipe rec blk inp r (witMid inp w XS YS) fun v st ext steps recut =>
    F5.run inp r.v2 st ext steps recut (fun _ => 0) (witExtra w v) (fun _ => 0) (witWit inp XS YS)
      0 (fun _ _ => .pure (nilOut inp)) fun _ => .pure (nilOut inp)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **A buyer of the reference buyer's component is linked to it**, when the component is
retained. -/
lemma reach_ref (hret : InRetained inp inp.r_ref) {a : Fin k} (ha : a ∈ refBuyers inp) :
    (linkGraph inp).Reachable a inp.r_ref := by
  have hc := BipOpenGraph.mem_compBuyers.mp ha
  have hreach : (GlobalComplexity.heavyGraph inp.G (OracleDensePrelim.dLev inp)).Reachable
      (Sum.inl a) (Sum.inl inp.r_ref) := SimpleGraph.ConnectedComponent.exact hc
  have hretA : InRetained inp a :=
    (GlobalComplexity.isRetainedComp_iff_of_reachable hreach).mpr hret
  exact reachable_of_link inp (Or.inr ⟨hretA, hreach⟩)

/-- The demands of the low-window tail fit the anchor. -/
lemma witDem_ok (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {w : Fin k} {X Y : CakeSlot}
    {v : ℝ × ℝ} (hv : v.1 = inp.mval V w X.toSet ∧ v.2 = inp.mval V w Y.toSet)
    (hfit : KtaxF k * |inp.mval V w X.toSet - inp.mval V w Y.toSet| ≤
      Fm k / (200 * k) * r.v2.full.sv w) :
    DemOK V inp (fun _ => 0) (witExtra w v) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : ∀ i, 0 ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := fun i => by
    have := hinp.mval_pos i
    have := Fm_pos hk
    positivity
  refine ⟨fun _ => le_rfl, fun i => by rw [mul_zero]; exact hpos i, fun i => ?_, fun i => ?_⟩
  · unfold witExtra
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  · unfold witExtra
    split_ifs with h
    · subst h
      rw [hv.1, hv.2]
      rw [hr.v2.sv_eq, div_mul_eq_mul_div] at hfit
      exact hfit
    · rw [mul_zero]; exact hpos i

/-- **The witness of the extra demand** lies in `W_0` and the calibration host, whole at the depot
of layout `1`, and the witness `w` is linked to the reference buyer. -/
lemma witWit_ok (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hret : InRetained inp inp.r_ref) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) {w : Fin k} (hw : w ∈ refBuyers inp) {X Y : CakeSlot}
    (hX : X.toSet ⊆ (W0 r).toSet) (hY : Y.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet) {v : ℝ × ℝ}
    (hv : v.1 = inp.mval V w X.toSet ∧ v.2 = inp.mval V w Y.toSet) :
    ExtraWitOK V inp r.v2 (witExtra w v) (fun _ => 0) (witWit inp X Y) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  intro i hi
  have hiw : i = w := by
    by_contra h
    have : witExtra w v i = 0 := ite_eq_right h
    rw [this] at hi
    exact lt_irrefl 0 hi
  subst hiw
  have hrev : (0 : Fin 2).rev = 1 := rfl
  refine ⟨show (0 : Fin 8) ≠ 7 by decide, hX, hY.trans (root_Z_sub hr hfine hres), ?_, ?_, heq,
    reach_ref hret hw, ?_⟩
  · rw [hrev]; exact sp_mem_placed1 hr (Or.inl rfl)
  · rw [hrev]; exact sp_mem_placed1 hr (Or.inr (Or.inr rfl))
  · show (if i = i then |v.1 - v.2| else 0) ≤ _
    rw [ite_eq_left rfl, hv.1, hv.2]
    have hN : (1 : ℝ) ≤ N_prec k ^ 5 := by
      have : (1 : ℝ) ≤ N_prec k := by
        unfold N_prec
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact one_le_pow₀ this
    have := abs_nonneg (inp.mval V i X.toSet - inp.mval V i Y.toSet)
    show _ ≤ N_prec k ^ 5 * |inp.mval V i X.toSet - inp.mval V i Y.toSet|
    nlinarith

/-- **Specification of the low-window tail.** For a signed pair of the low window whose witness
lies in the reference buyer's retained component, the tail returns an outcome with the guarantee
of the audit within `20/64` of the level budget. -/
theorem rootWitF5_spec (hCw : C_w_f5_probe ≤ C_w) (F5 : FineF5Runner) (hCf : F5.C_w_f5 ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) (hret : InRetained inp inp.r_ref)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child) {w : Fin k}
    (hw : w ∈ refBuyers inp) {XS YS : CakeSlot}
    (hX : XS.toSet ⊆ (W0 r).toSet) (hY : YS.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref XS.toSet = inp.mval V inp.r_ref YS.toSet)
    (hgap : eIn k * resC r w / 8 ≤ inp.mval V w XS.toSet - inp.mval V w YS.toSet)
    (hfit : KtaxF k * |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤
      Fm k / (200 * k) * r.v2.full.sv w) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (rootWitF5 F5 rec blk inp r w XS YS) := by
  have h2 := two_le_budget hCw hinp
  unfold rootWitF5
  refine finePipe_spec hCw hinp hdense hroot rec blk hBb hb hcontig hrec hr hz hcls _ _
    (fun v _ _ _ _ => v.1 = inp.mval V w XS.toSet ∧ v.2 = inp.mval V w YS.toSet)
    (fun st ext steps recut _ _ => (SpecDep.of_spec (witMid_spec inp w XS YS st ext steps recut)).mono
      fun o q ⟨⟨v, hv, h1, h2'⟩, hq⟩ => ⟨?_, ?_, ?_⟩) fun v st ext steps recut hh hb0 hv => ?_
  · exact le_trans (by exact_mod_cast hq) h2
  · intro out h; rw [hv] at h; exact nomatch h
  · intro v' h; rw [hv] at h; cases h; exact ⟨h1, h2'⟩
  have hext : |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤ witExtra w v w := by
    show _ ≤ if w = w then |v.1 - v.2| else 0
    rw [ite_eq_left rfl, hv.1, hv.2]
  refine F5.spec C_w hCf V j₀ inp blk r.v2 st ext steps recut _ _ _ _ _ _ _ hroot hfine hh hb0
    (witDem_ok hinp hr hv hfit) (witWit_ok hinp hr hfine hret hres hw hX hY heq hv)
    (fun res' u D hctx => (hctx.absurd_zero fun _ => rfl).elim) fun res' u D hctx => ?_
  exact (wit_cal_absurd hinp hr hpos hgap hext rfl hctx.ctx hctx.unfunded).elim

end WitTail

/-! ## Part 4: Proposition 3.3.5 when the moved piece starts at a candidate head

In the paper's one-piece placement (Section E.4), `P` starts at a candidate head `h₀ ∈ J`, so every
column that a candidate changes, `h` or `h₀`, lies in `J`. Then a model shift of a candidate is
nonzero only in a column of `J` (`shift_mem_J`), and along an edge of the entrance only a reader of
a head of `J` sees it. So, the gains need to be bounded only at the readers of `J`, and these are
exactly the rows whose demand the trial checks (line 2801 of the paper). We restate
`OracleDenseFineRootNonNeutral.onePiece_pays_rd` with this bound (`onePiece_pays_J`). The proof is
that of `onePiece_pays_rd`, except at the affordable matching. -/

section OnePiecePaysJ

open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **A model shift lives in the columns of `J`** when the moved piece starts at a head of `J`. -/
lemma shift_mem_J (O : OnePiece k) (hh₀ : O.h₀ ∈ O.J) {z : Fin k → ℝ} {h a l : Fin k}
    (hs : O.shift z h a l ≠ 0) : l ∈ O.J := by
  by_contra hl
  apply hs
  unfold OnePiece.shift
  by_cases hJ : h ∈ O.J
  · have h1 : ¬ l = h := fun e => hl (by rw [e]; exact hJ)
    have h2 : ¬ l = O.h₀ := fun e => hl (by rw [e]; exact hh₀)
    rw [ite_eq_left hJ, ite_eq_right h1, ite_eq_right h2, sub_zero]
  · rw [ite_eq_right hJ]

/-- **Proposition 3.3.5 makes the one-piece placement pay, with the gains bounded at the readers of
`J`.** The hypotheses are those of `OracleDenseFineRootNonNeutral.onePiece_pays_rd`, except that
`h₀ ∈ J` and the bound `zmax ≥ 0` on the gains is required only at the readers of the heads of
`J`. -/
theorem onePiece_pays_J (hinp : inp.Valid j₀ V) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} {d : ℕ} (hC_star : 1 ≤ C_star) (hscale : ScaleConditions C_star K d)
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r) (hJcard : 10 * d ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, ((d : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨ inp.G.IsProtectedIncidence d i j)
    (hbridge : Bridge335 inp d)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, (a ∈ inp.G.readers h ∨ a ∈ inp.G.readers O.h₀) →
      |inp.mval V a (TK.slotListSet (O.D h)) -
      inp.mval V a O.Qc.toSet| ≤ e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hh₀ : O.h₀ ∈ O.J)
    (hz : ∀ a ∈ O.J.biUnion inp.G.readers, |opZ V inp (run :: others) O a| ≤ zmax)
    (hzmax : 0 ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    (onePiecePlacement hk acct run others O lam).Pays V inp hM := by
  classical
  set P := onePiecePlacement hk acct run others O lam with hPdef
  set z := opZ V inp (run :: others) O with hz_def
  set T₀ := opBase V inp (run :: others) O with hT₀
  have hbank : ∀ a, 0 < inp.mval V a (TK.slotListSet (run :: others)) := hP.bank_pos
  have hk1 : 1 ≤ k := hk
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hmodel : ∀ h, P.model V inp h = fun a t => T₀ a t + O.shift z h a t := fun h =>
    onePiece_model hk acct run others O lam h
  -- the selection, by Proposition 3.3.5 with zero model error
  have hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c) := by
    set A : Fin k → Fin k → ℝ := fun a t => T₀ a t - (if t = O.h₀ then z a else 0) with hA
    have herr : ∀ j ∈ O.J, ∀ Q ∈ inp.G.perfectMatchings,
        |BipOpenGraph.matchingScore (P.model V inp j) Q -
          (BipOpenGraph.matchingScore A Q + z (Q.symm j) + (0 : ℝ))| ≤ 0 := by
      intro j hj Q _
      have hsh : P.model V inp j = fun a t => T₀ a t + exShift z (some (j, O.h₀)) a t := by
        rw [hmodel]; funext a t; simp [OnePiece.shift, exShift, hj]
      have hA' : BipOpenGraph.matchingScore A Q =
          BipOpenGraph.matchingScore T₀ Q - z (Q.symm O.h₀) := by
        unfold BipOpenGraph.matchingScore
        rw [hA]
        simp only [Finset.sum_sub_distrib, sum_ite_symm]
      rw [hsh, matchingScore_exShift, hA']
      have h0 : BipOpenGraph.matchingScore T₀ Q + z (Q.symm j) - z (Q.symm O.h₀) -
          (BipOpenGraph.matchingScore T₀ Q - z (Q.symm O.h₀) + z (Q.symm j) + 0) = 0 := by ring
      rw [h0, abs_zero]
    have h335 := BipOpenGraph.proposition_3_3_5 inp.G hinp.elementary hC_star hscale
      (Fintype.card_fin k) (Fintype.card_fin k) hk1 hinp.k_le hM r O.J hJ hJcard A z
      (fun _ => 0) (fun j => BipOpenGraph.matchingScore (P.model V inp j)) hg₀ he he_le le_rfl
      (by positivity) herr hmax hneutral hprotected
    dsimp only at h335
    rw [← hlam] at h335
    have hd : 1000 ≤ d := hscale.2.1
    obtain ⟨h, -, halt⟩ := h335
    refine ⟨h, ?_⟩
    have hthr : P.thr h = lam := rfl
    rw [hthr]
    rcases halt with h1 | h1 | h1 | h1
    · exact modelOK_of_split hinp hM h1
    · have hne : (keptGraph inp hM (P.model V inp h) lam).edges ≠ inp.G.edges := by
        obtain ⟨i, j, hprot, hnot⟩ := h1
        intro he
        exact hnot (show (i, j) ∈ (keptGraph inp hM (P.model V inp h) lam).edges by
          rw [he]; exact hprot.1)
      exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inl h1))
    · have hne : (keptGraph inp hM (P.model V inp h) lam).edges ≠ inp.G.edges := by
        intro he
        have h2 : d / 100 ≤ inp.G.edges.card - (keptGraph inp hM (P.model V inp h) lam).edges.card :=
          h1
        rw [he, Nat.sub_self] at h2
        have : 1 ≤ d / 100 := (Nat.one_le_div_iff (by norm_num)).mpr (by omega)
        omega
      exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inr h1))
    · exact modelOK_of_cert hinp hM hlam_pos h1
  -- each actual table is within `ε h` of its model
  set ε : Fin k → ℝ := fun h => if h ∈ O.J ∧ h ≠ O.h₀ then e_D else 0 with hε
  have hε0 : ∀ h, 0 ≤ ε h := by intro h; simp only [hε]; split_ifs <;> linarith
  have hεle : ∀ h, ε h ≤ e_D := by intro h; simp only [hε]; split_ifs <;> linarith
  refine pays_of_close hinp hM hrun hsel ε (fun _ => t₀ + 2 * zmax) ?_ ?_ ?_ ?_ ?_
  · intro h a l hal
    have hhold0 : P.hold O.h₀ = OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) := rfl
    have hg : ∀ h', gTable V inp (P.hold h') a l =
        inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold h' l)) := by
      intro h'; unfold gTable; rw [ite_eq_left hal]; rfl
    by_cases hmv : h ∈ O.J ∧ h ≠ O.h₀
    · have hεc : ε h = e_D := by simp only [hε]; rw [ite_eq_left hmv]
      rw [hεc, hmodel]
      set B := (V (inp.reader a)).val (TK.slotListSet (run :: others)) with hBdef
      set A := inp.A_mod a l with hAdef
      set v₀ := (V (inp.reader a)).val (TK.slotListSet
        (OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) l)) with hv₀
      set v₁ := (V (inp.reader a)).val (TK.slotListSet
        (OracleLastStep2.ownedHold O.base O.piece (O.own h) l)) with hv₁
      set p := (V (inp.reader a)).val O.Pc.toSet with hp
      set q := (V (inp.reader a)).val O.Qc.toSet with hq
      set dh := (V (inp.reader a)).val (TK.slotListSet (O.D h)) with hdh
      set s : ℝ := (if h = l then 1 else 0) - (if O.h₀ = l then 1 else 0) with hs
      have hB : 0 < B := hbank a
      have hdiff : v₁ - v₀ = (p - dh) * s := O.val_diff hP.pieces (V (inp.reader a)) hmv.1 hmv.2 l
      have hs1 : |s| ≤ 1 := by
        rw [hs]
        by_cases h1 : h = l <;> by_cases h2 : O.h₀ = l
        · exact absurd (h1.trans h2.symm) hmv.2
        all_goals simp [h1, h2]
      have hsh' : O.shift z h a l = s * z a := by
        unfold OnePiece.shift
        rw [ite_eq_left hmv.1, hs]
        by_cases h1 : h = l <;> by_cases h2 : O.h₀ = l
        · exact absurd (h1.trans h2.symm) hmv.2
        · have h1' : l = h := h1.symm
          have h2' : ¬ l = O.h₀ := fun e => h2 e.symm
          rw [ite_eq_left h1', ite_eq_right h2', ite_eq_left h1, ite_eq_right h2]; ring
        · have h1' : ¬ l = h := fun e => h1 e.symm
          have h2' : l = O.h₀ := h2.symm
          rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h1, ite_eq_left h2]; ring
        · have h1' : ¬ l = h := fun e => h1 e.symm
          have h2' : ¬ l = O.h₀ := fun e => h2 e.symm
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1, ite_eq_right h2]; ring
      have hg1 : gTable V inp (P.hold h) a l = A + v₁ := by
        unfold gTable; rw [ite_eq_left hal]; rfl
      have hT : T₀ a l = (A + v₀) / B := by
        rw [hT₀]; unfold opBase gTable; rw [ite_eq_left hal]; rfl
      have hzv : z a = (p - q) / B := rfl
      show |T₀ a l + O.shift z h a l - gTable V inp (P.hold h) a l / B| ≤ e_D
      rw [hT, hsh', hzv, hg1]
      have hX : (A + v₀) / B + s * ((p - q) / B) - (A + v₁) / B = s * ((dh - q) / B) := by
        have : v₁ = v₀ + (p - dh) * s := by linarith
        rw [this]; field_simp; ring
      rw [hX, abs_mul, abs_div, abs_of_pos hB]
      by_cases hl : h = l ∨ O.h₀ = l
      · have ha : a ∈ inp.G.readers h ∨ a ∈ inp.G.readers O.h₀ := by
          rcases hl with hl | hl
          · left; rw [BipOpenGraph.mem_readers, hl]; exact hal
          · right; rw [BipOpenGraph.mem_readers, hl]; exact hal
        have hQ : |dh - q| ≤ e_D * B := hDQ h hmv.1 hmv.2 a ha
        have hQ' : |dh - q| / B ≤ e_D := by rw [div_le_iff₀ hB]; exact hQ
        have hnn : 0 ≤ |dh - q| / B := by positivity
        calc |s| * (|dh - q| / B) ≤ 1 * (|dh - q| / B) := mul_le_mul_of_nonneg_right hs1 hnn
          _ ≤ e_D := by rw [one_mul]; exact hQ'
      · push Not at hl
        have hs0 : s = 0 := by rw [hs, ite_eq_right hl.1, ite_eq_right hl.2, sub_zero]
        rw [hs0, abs_zero, zero_mul]
        exact he_D
    · have hεc : ε h = 0 := by simp only [hε]; rw [ite_eq_right hmv]
      have hhold : P.hold h = P.hold O.h₀ := by
        show OracleLastStep2.ownedHold O.base O.piece (O.own h) = _
        rw [O.own_stay hmv]; rfl
      have hsh : O.shift z h a l = 0 := by
        unfold OnePiece.shift
        by_cases hJh : h ∈ O.J
        · rw [ite_eq_left hJh]
          have hh : h = O.h₀ := by by_contra hh; exact hmv ⟨hJh, hh⟩
          rw [hh, sub_self]
        · rw [ite_eq_right hJh]
      rw [hεc, hmodel]
      show |T₀ a l + O.shift z h a l -
        gTable V inp (P.hold h) a l / inp.mval V a (TK.slotListSet (run :: others))| ≤ 0
      rw [hsh, add_zero, hhold, hT₀, opBase, ← hhold0, sub_self, abs_zero]
  · intro h
    show (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * ε h
    have := hεle h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · intro h
    refine ⟨M₀, hM₀, fun a => ?_⟩
    have hcl : ∀ a l, (a, l) ∈ inp.G.edges → |T₀ a l - P.model V inp h a l| ≤ zmax := by
      intro a l hal
      rw [hmodel]
      simp only [sub_add_cancel_left, abs_neg]
      by_cases hs : O.shift z h a l = 0
      · rw [hs, abs_zero]; exact hzmax
      · have ha : a ∈ O.J.biUnion inp.G.readers := Finset.mem_biUnion.mpr
          ⟨l, shift_mem_J O hh₀ hs, BipOpenGraph.mem_readers.mpr hal⟩
        exact (O.abs_shift_le z h a l).trans (hz a ha)
    have := rowShortfall_le_of_close hcl hM₀ a
    linarith [ht₀ a]
  · intro h
    have := hε0 h
    linarith
  · intro h
    have h1 := hεle h
    have hk2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by positivity
    have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * ε h) ≤
        8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) :=
      mul_le_mul_of_nonneg_left (by linarith) hk2
    linarith



end OnePiecePaysJ

/-! ## Part 5: The one-piece tail

As the paper does on line 2801, the auxiliary demand of row `i` is its arm difference
`|v_i(P) - v_i(Q)|` on the pair `s₀` when `i` reads a head of `J`, and `0` elsewhere (`opAuxJ`).
The demand check of the regime passed in every row, so these demands fit the anchor
(`opAuxJ_dem`). At the calibrated exit, every demand is below `t_F` times the reserve, which the
regime's witness exceeds, since she reads a head of `J` (`opJ_cal_absurd`). So, the only exit that
the tail must supply is the exit of a funded auxiliary demand.

There we want the facts that Proposition 3.3.5 asks of the trial (Section E.4). Since the attaining
row's demand is positive, she reads a head of `J`, and the anchor holds exactly `K_tax` times her
arm difference (`OPFacts.att`, `OPFacts.att_RV`). This is the hypothesis `hatt` of
`OracleDenseFineRootComplete.rootOnePiece_done`, which the demand of every row in
`OracleDenseFineRootTail` could not give. The anchor funds the arm difference of every reader of a
head (`OPFacts.fund`), which bounds the gain `z_i` there by `N^{-1245}`, and the bank ratio of
equation (2942) still holds in every row, since the regime's witness reads a head
(`bank_ratio_of_wit`, `opFacts_of_ctx`). -/

section OnePieceTail

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC opAux opAux_mul)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (onePiece_unfunded_absurd_G4 eOut bankRatio)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp ProbeCallbacks PSmallECtx PFunded demP)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti ypow_add' ypow_succ_le
  ypow_one_le gGap optSet effVal_zeroStat Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut aux_le_demP fund_all cV_eq_resC cV_le_c0
  unfunded_le_tF bank_ratio_arith opCb_ok)

variable {n K k : ℕ}

/-- **The auxiliary demand of the one-piece tail**: the arm difference on the pair `s₀` of every
reader of a head of `J`, and `0` elsewhere. -/
noncomputable def opAuxJ (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (i : Fin k) : ℝ :=
  if i ∈ J.biUnion inp.G.readers then |pairD r s₀ i| else 0

/-- The callbacks of the one-piece tail. -/
noncomputable abbrev opCbJ (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : ProbeCallbacks n K k :=
  fineCb inp (opAuxJ inp r s₀ J) (fun _ => 0) (fun _ => 0) 0

/-- **What the funded one-piece exit learns from the trial** (Section E.4): the attaining row `u`
reads a head of `J`, the anchor holds `K_tax` times her arm difference, it funds the arm difference
of every reader of a head, the retained reserve is the recorded one, and every row's reserve is at
most `(N^{-498} + N^{-3652})` times her value of the anchor. -/
structure OPFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k))
    (u : Fin k) (D : SmallEData k) : Prop where
  att : ∃ h ∈ J, u ∈ inp.G.readers h
  att_RV : D.RV u = KtaxF k * |pairD r s₀ u|
  fund : ∀ a ∈ J.biUnion inp.G.readers, KtaxF k * |pairD r s₀ a| ≤ D.RV a
  cV : ∀ a, D.cV a = resC r a
  ratio : ∀ a, resC r a ≤ bankRatio k * D.RV a

/-- **The funded one-piece exit at the root** (Sections E.4 and F.5): a funded auxiliary demand of
the one-piece regime on the pair `s₀` and the heads `J`. It receives the context of the runner of
Section F.5 and the facts of the trial, and returns an outcome with the guarantee of the audit
within `3/64` of the level budget. -/
structure RootOPExit where
  C_w_op : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
    (r : FinePrelimReady n K k) → Fin r.v2.lay.S.numForeground → Finset (Fin k) →
    DensePrelimState n K k → DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_op ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k))
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (res : OracleDenseF5Probe.RecutProbeRes k) (u : Fin k) (D : SmallEData k),
    j₀ = inp.j → inp.j ≤ GlobalComplexity.levelsH K →
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) →
    inp.r_ref = OracleDensePrelim.heavyBuyer inp →
    r.Valid j₀ V inp → r.v2.lay.S.kind = .fine → OPReg inp r s₀ J → ¬ AuxAllBig r s₀ →
    RunHyp C_w j₀ V inp blk r.v2 st ext steps recut → (∀ i, st.bErr i = 0) →
    AuxCtx C_w j₀ V inp r.v2 st ext steps recut (opAuxJ inp r s₀ J) (fun _ => 0) (fun _ => 0) 0
      res u D →
    OPFacts V inp r s₀ J u D →
    SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (run blk inp r s₀ J st ext steps recut D u)

/-- The witness of the absent extra demand. -/
def noWit (inp : EnclosedLevelInput n K k) (_ : Fin k) : ExtraWit k :=
  ⟨inp.r_ref, 0, 0, inp.W_slot, inp.W_slot⟩

/-- **The one-piece tail**: the pipeline with no middle stage, and the runner of Section F.5 with
the auxiliary demand on the readers of `J` and the funded one-piece exit. -/
noncomputable def rootOpF5 (F5 : FineF5Runner) (A : RootOPExit) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  finePipe rec blk inp r (α := Unit) (fun _ _ _ _ => .pure (.inr ())) fun _ st ext steps recut =>
    F5.run inp r.v2 st ext steps recut (opAuxJ inp r s₀ J) (fun _ => 0) (fun _ => 0) (noWit inp) 0
      (fun D u => A.run blk inp r s₀ J st ext steps recut D u) fun _ => .pure (nilOut inp)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

lemma opAuxJ_of_mem {i : Fin k} (hi : i ∈ J.biUnion inp.G.readers) :
    opAuxJ inp r s₀ J i = |pairD r s₀ i| := ite_eq_left hi

lemma opAuxJ_of_not_mem {i : Fin k} (hi : i ∉ J.biUnion inp.G.readers) :
    opAuxJ inp r s₀ J i = 0 := ite_eq_right hi

lemma opAuxJ_nonneg (i : Fin k) : 0 ≤ opAuxJ inp r s₀ J i := by
  unfold opAuxJ; split_ifs
  · exact abs_nonneg _
  · exact le_rfl

lemma opAuxJ_le (i : Fin k) : opAuxJ inp r s₀ J i ≤ |pairD r s₀ i| := by
  unfold opAuxJ; split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- **The demands of the one-piece tail fit the anchor** when no row's demand is large. -/
lemma opAuxJ_dem (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hbig : ¬ AuxAllBig r s₀) :
    DemOK V inp (opAuxJ inp r s₀ J) (fun _ => 0) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  have hok := opCb_ok hinp hr hbig
  refine ⟨opAuxJ_nonneg, fun i => ?_, fun _ => le_rfl, fun i => hok.extra_le i⟩
  exact (mul_le_mul_of_nonneg_left (opAuxJ_le i) hK.le).trans (hok.aux_le i)

/-- The heads of the regime are nonempty: there are `10 d_j ≥ 10⁴` of them. -/
lemma opReg_nonempty (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hreg : OPReg inp r s₀ J) : J.Nonempty := by
  rw [← Finset.card_pos, hreg.card]
  have := OracleDenseFineRootComplete.thousand_le_dLev hinp hdense
  unfold OracleDensePrelim.dLev at this
  omega

/-- **The one-piece regime is out of reach of the calibrated exit of the tail.** At that exit
every demand is below `t_F` times the reserve value, while some reader of a head reads a
difference above `e_out` times it. -/
theorem opJ_cal_absurd (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hreg : OPReg inp r s₀ J) {res : OracleDenseF5Probe.RecutProbeRes k}
    {u : Fin k} {D : SmallEData k}
    (h : CalCtx C_w j₀ V inp r.v2 st ext steps recut (opAuxJ inp r s₀ J) (fun _ => 0) (fun _ => 0)
      0 res u D) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  refine onePiece_unfunded_absurd_G4 hinp hr hreg (opReg_nonempty hinp hdense hreg) fun i => ?_
  have hle : opAuxJ inp r s₀ J i ≤ demP st res (opCbJ inp r s₀ J) i :=
    aux_le_demP (cb := opCbJ inp r s₀ J) res i
  have h1 : KtaxF k * opAuxJ inp r s₀ J i < ypow k 83 * D.cV i :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hK.le) (h.unfunded i)
  have h2 := unfunded_le_tF hk (cV_le_c0 hr.v2 h.ctx i) h1
  have h3 : opAux inp r s₀ J i * r.v2.full.sv i ≤ opAuxJ inp r s₀ J i := by
    by_cases hi : i ∈ J.biUnion inp.G.readers
    · rw [opAux_mul hinp hr hi, opAuxJ_of_mem hi]
    · unfold opAux; rw [ite_eq_right hi, opAuxJ_of_not_mem hi, zero_mul]
  have h4 := opAuxJ_nonneg (inp := inp) (r := r) (s₀ := s₀) (J := J) i
  show _ ≤ 2 * OracleDenseFineNeutral.tF k * r.v2.st.c0 i
  nlinarith

end OnePieceTail

/-! ### The facts of the funded one-piece exit

The bank ratio of `OracleDenseFineRootTail.op_bank_ratio` needs only that the anchor funds the arm
difference of the regime's witness. So we restate it with this funding as a hypothesis
(`bank_ratio_of_wit`; the proof is that of `op_bank_ratio`). In the one-piece tail the witness
reads a head of `J`, so the anchor funds her, and all facts of `OPFacts` follow from the context of
the exit (`opFacts_of_ctx`). -/

section OnePieceFacts

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eOut bankRatio)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp ProbeCallbacks PSmallECtx PFunded demP)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti ypow_add' ypow_succ_le
  ypow_one_le gGap optSet effVal_zeroStat)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseFineRootTail (aux_le_demP fund_all cV_eq_resC
  bank_ratio_arith)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k} {st : DensePrelimState n K k}
  {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The bank ratio from one funded witness** (equation (2942) of the paper): if the anchor funds
the arm difference of a row `w` that reads more than `e_out c_w`, every row's reserve is at most
`(N^{-498} + N^{-3652})` times her value of the anchor. -/
theorem bank_ratio_of_wit (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {s₀ : Fin r.v2.lay.S.numForeground} {cb : ProbeCallbacks n K k}
    (hes : cb.mode_eStar = ypow k 996) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D)
    {w : Fin k} (hw : eOut k * resC r w < |pairD r s₀ w|)
    (hfw : KtaxF k * |pairD r s₀ w| ≤ D.RV w) (i : Fin k) : resC r i ≤ bankRatio k * D.RV i := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  -- the anchor exceeds `c_w / N^{498}` in her row
  have hcw : D.cV w < ypow k 498 * D.RV w := by
    rw [cV_eq_resC hinp hr hfine hctx w]
    have e1 : eOut k = ypow k 747 := (OracleDensePrelimV2.ypow_eq_yp k 747).symm
    have e2 : ypow k 1245 = ypow k 747 * ypow k 498 := ypow_add' k (by norm_num)
    have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
    rw [e1] at hw
    rw [hK] at hfw
    have hy7 := ypow_pos hk 747
    have hy4 := ypow_pos hk 498
    have h1 : |pairD r s₀ w| ≤ ypow k 1245 * D.RV w := by
      rw [inv_mul_le_iff₀ (ypow_pos hk 1245)] at hfw; exact hfw
    rw [e2] at h1
    have h2 : ypow k 747 * resC r w < ypow k 747 * (ypow k 498 * D.RV w) := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hy7.le
  -- the shares and the account
  obtain ⟨_, _, _, _, hd⟩ := hctx.data
  obtain ⟨G', xR, -, -, hheld, hC, hR, -⟩ := hctx.extra
  obtain ⟨hE, -, hpos, hsh⟩ := hctx.sem
  have hU := OracleDenseCompCalExit.effVal_sharesClose (V := V) (inp := inp) hE
  have hs : ∀ a, TK.wslotEffVal (V (inp.reader a)) D.held ≤ ypow k 996 * D.acct.effVal V inp a := by
    intro a
    rw [hheld, effVal_zeroStat, ← hes]
    exact hctx.smallE a
  have hci : ∀ a, inp.mval V a (optSet D.C) = D.cV a := fun a => (hctx.cV_eq a).symm
  have hRi : ∀ a, inp.mval V a D.R.toSet = D.RV a := fun a => (hctx.RV_eq a).symm
  obtain ⟨-, hshC, hshR⟩ := hsh i w
  rw [hci, hci] at hshC
  rw [hRi, hRi] at hshR
  have hU' : ∀ a, D.acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) D.held + D.cV a +
      D.RV a := fun a => by rw [hU a, hci a, hRi a]
  have hmain := bank_ratio_arith (ypow_pos hk 498).le
    ((ypow_anti hk (show 1 ≤ 498 by norm_num)).trans (ypow_one_le hk))
    ((ypow_anti hk (show 1 ≤ 996 by norm_num)).trans (ypow_one_le hk))
    (ypow_pos hk 19000).le ((ypow_anti hk (show 1 ≤ 19000 by norm_num)).trans (ypow_one_le hk))
    (hpos i) (hpos w) (hU' i) (hs i) hcw hshC hshR
  rw [← cV_eq_resC hinp hr hfine hctx i]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold bankRatio
    rw [← OracleDensePrelimV2.ypow_eq_yp, ← OracleDensePrelimV2.ypow_eq_yp]
    have h1 : 4 * ypow k 19000 ≤ ypow k 3652 := by
      have := (ypow_anti hk (show 3653 ≤ 19000 by norm_num)).trans (ypow_succ_le hk 3652)
      have := (ypow_pos hk 3652).le
      linarith
    show ypow k 498 + 4 * gGap k ≤ _
    unfold gGap
    linarith
  · have := hmain
    have hc0 : 0 ≤ D.cV i := by rw [← hci]; exact (V _).val_nonneg _
    by_contra hneg
    push Not at hneg
    have : (ypow k 498 + 4 * ypow k 19000) * D.RV i < 0 :=
      mul_neg_of_pos_of_neg (by have := ypow_pos hk 498; have := ypow_pos hk 19000; linarith) hneg
    linarith

/-- **The facts of the funded one-piece exit follow from its context.** -/
theorem opFacts_of_ctx (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) {s₀ : Fin r.v2.lay.S.numForeground}
    {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J) {res : OracleDenseF5Probe.RecutProbeRes k}
    {u : Fin k} {D : SmallEData k}
    (h : AuxCtx C_w j₀ V inp r.v2 st ext steps recut (opAuxJ inp r s₀ J) (fun _ => 0) (fun _ => 0)
      0 res u D) :
    OPFacts V inp r s₀ J u D := by
  have hfund : ∀ a ∈ J.biUnion inp.G.readers, KtaxF k * |pairD r s₀ a| ≤ D.RV a := by
    intro a ha
    have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
    have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
    have hle : opAuxJ inp r s₀ J a ≤ demP st res (opCbJ inp r s₀ J) a :=
      aux_le_demP (cb := opCbJ inp r s₀ J) res a
    rw [opAuxJ_of_mem ha] at hle
    exact (mul_le_mul_of_nonneg_left hle hK.le).trans (fund_all h.ctx a)
  have hmem : u ∈ J.biUnion inp.G.readers := by
    by_contra hn
    have h0 := h.funded.1
    have h1 : opAuxJ inp r s₀ J u = demP st res (opCbJ inp r s₀ J) u := h.attain
    rw [opAuxJ_of_not_mem hn] at h1
    rw [← h1] at h0
    exact lt_irrefl 0 h0
  obtain ⟨hh, hhJ⟩ := opReg_nonempty hinp hdense hreg
  obtain ⟨w, hwr, hwgt⟩ := hreg.large hh hhJ
  have hwJ : w ∈ J.biUnion inp.G.readers := Finset.mem_biUnion.mpr ⟨hh, hhJ, hwr⟩
  refine ⟨?_, ?_, hfund, cV_eq_resC hinp hr hfine h.ctx, fun a =>
    bank_ratio_of_wit hinp hr hfine rfl h.ctx hwgt (hfund w hwJ) a⟩
  · obtain ⟨l, hl, hu⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨l, hl, hu⟩
  · have h1 : opAuxJ inp r s₀ J u = demP st res (opCbJ inp r s₀ J) u := h.attain
    rw [opAuxJ_of_mem hmem] at h1
    rw [h.funded.2.1, ← h1]

/-- **The attaining row reads a head of `J` and the anchor holds `K_tax` times her arm
difference**: the hypothesis `hatt` of `OracleDenseFineRootComplete.rootOnePiece_done`, in the
units of the anchor. -/
lemma OPFacts.hatt {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} {u : Fin k}
    {D : SmallEData k} (h : OPFacts V inp r s₀ J u D) :
    ∃ l ∈ J, ∃ a ∈ inp.G.readers l, D.RV a ≤ KtaxF k * |pairD r s₀ a| := by
  obtain ⟨l, hl, hu⟩ := h.att
  exact ⟨l, hl, u, hu, h.att_RV.le⟩

end OnePieceFacts

/-! ### When the one-piece placement pays

We want to know what is left for the funded one-piece exit once the trial has supplied `OPFacts`.
Take any one-piece placement that moves `P = P_{s₀}` from a head `h₀ ∈ J` and compares with
`Q = Q_{s₀}`, paid from the anchor alone. In the units of the anchor, the gain of row `i` is
`z_i = (v_i(P) - v_i(Q)) / v_i(R)`. The attaining row has `|z_u| = N^{-1245} ≥ g₀`, every reader
of a head has `|z_i| ≤ N^{-1245}`, and the bank ratio puts every nonpendant reader of a head below
`g₀ / 1000`. So, the placement pays as soon as each backup is within `6 η c_a` of `Q` in the readers
of the two changed columns and the saved table has a matching with shortfall at most
`1 / (16 k²)` (`opPaysJ`). These two facts are about the physical placement, which is all that the
exit must still build. -/

section OnePiecePaysRoot

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC pairD_eq)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg rootCand afford_numeric)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (gOP gOP_pos bankRatio bankRatio_le_one eIn
  eIn_pos eIn_bank_le floor_G4 scaleConditions_inp)
open LeanCubic.UpperBound.OracleDenseProp334 (OnePiece onePiecePlacement opZ opBase Placement)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos ηS)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- The candidate heads are heavy neighbors of the reference buyer. -/
lemma rootCand_sub (inp : EnclosedLevelInput n K k) :
    rootCand inp ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
  classical
  unfold rootCand
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact Finset.empty_subset _

/-- **A one-piece placement from a head of `J` pays**, given the facts of the trial, the backup
bound of Section C.2 at the readers of the two changed columns, and an affordable matching of the
saved table. -/
theorem opPaysJ (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hr : r.Valid j₀ V inp) {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (hreg : OPReg inp r s₀ J) {u : Fin k} {D : SmallEData k} (hF : OPFacts V inp r s₀ J u D)
    (hRV : ∀ a, D.RV a = inp.mval V a D.R.toSet)
    (hk : 0 < k) {acct : EnclosedAccount k} {O : OnePiece k} (hOJ : O.J = J) (hh₀ : O.h₀ ∈ J)
    (hPc : O.Pc = r.v2.lay.S.fgLeft s₀) (hQc : O.Qc = r.v2.lay.S.fgRight s₀)
    (hPl : (onePiecePlacement hk acct D.R [] O (gOP k / (10000 * (k : ℝ)))).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hDQ : ∀ h ∈ J, h ≠ O.h₀ → ∀ a, (a ∈ inp.G.readers h ∨ a ∈ inp.G.readers O.h₀) →
      |inp.mval V a (TK.slotListSet (O.D h)) - inp.mval V a O.Qc.toSet| ≤
        6 * r.v2.P.η * resC r a)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp [D.R] O) M₀ a ≤ t₀) (ht0 : 0 ≤ t₀)
    (hsmall : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1) :
    (onePiecePlacement hk acct D.R [] O (gOP k / (10000 * (k : ℝ)))).Pays V inp hM := by
  classical
  set d := GlobalComplexity.cutoffD K inp.j
  have hk1 : 1 ≤ k := hk
  have hJh : J ⊆ inp.G.heavyNbrs d inp.r_ref := hreg.sub.trans (rootCand_sub inp)
  have hbank : ∀ a, 0 < inp.mval V a D.R.toSet := fun a => by
    have := hPl.bank_pos a
    unfold Placement.bankTrue at this
    rw [show (onePiecePlacement hk acct D.R [] O (gOP k / (10000 * (k : ℝ)))).pool = [D.R] from rfl,
      TK.slotListSet_singleton] at this
    exact this
  have hz_eq : ∀ i, opZ V inp [D.R] O i = pairD r s₀ i / inp.mval V i D.R.toSet := fun i => by
    unfold opZ
    rw [pairD_eq hr, TK.slotListSet_singleton, hPc, hQc]
  have hratio : ∀ i, resC r i ≤ bankRatio k * inp.mval V i D.R.toSet := fun i => by
    rw [← hRV]; exact hF.ratio i
  have hKy : KtaxF k = (yp k 1245)⁻¹ := by
    rw [show KtaxF k = (ypow k 1245)⁻¹ from rfl, OracleDensePrelimV2.ypow_eq_yp]
  -- the nonpendant readers of the heads are neutral in the units of the anchor
  have hnp : ∀ h ∈ J, ∀ i ∈ inp.G.readers h, inp.G.heavyBuyerDeg d i ≠ 1 →
      |opZ V inp [D.R] O i| ≤ gOP k / 1000 := by
    intro h hh i hi hnp
    rw [hz_eq, abs_div, abs_of_pos (hbank i), div_le_iff₀ (hbank i)]
    refine (hreg.small h hh i hi hnp).trans ?_
    calc eIn k * resC r i ≤ eIn k * (bankRatio k * inp.mval V i D.R.toSet) :=
          mul_le_mul_of_nonneg_left (hratio i) (eIn_pos hk1).le
      _ = (eIn k * bankRatio k) * inp.mval V i D.R.toSet := by ring
      _ ≤ gOP k / 1000 * inp.mval V i D.R.toSet :=
          mul_le_mul_of_nonneg_right (eIn_bank_le hk1) (hbank i).le
  obtain ⟨hJn, hneutral, hprotected⟩ := OracleDensePlacements.onePiece_hyps hJh hreg.nonp hnp
  -- the gain at the attaining row
  have hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, gOP k ≤ |opZ V inp [D.R] O i| := by
    obtain ⟨l, hl, hu⟩ := hF.att
    refine ⟨l, by rw [hOJ]; exact hl, u, hu, ?_⟩
    rw [hz_eq, abs_div, abs_of_pos (hbank u), le_div_iff₀ (hbank u), ← hRV, hF.att_RV]
    have hK : gOP k * KtaxF k = 1 / 2 := by
      unfold gOP; rw [hKy]
      have := yp_pos hk1 1245
      field_simp
    have hp := abs_nonneg (pairD r s₀ u)
    calc gOP k * (KtaxF k * |pairD r s₀ u|) = (gOP k * KtaxF k) * |pairD r s₀ u| := by ring
      _ = |pairD r s₀ u| / 2 := by rw [hK]; ring
      _ ≤ |pairD r s₀ u| := by linarith
  -- the gains of the readers of the heads
  have hzJ : ∀ a ∈ O.J.biUnion inp.G.readers, |opZ V inp [D.R] O a| ≤ yp k 1245 := by
    intro a ha
    rw [hOJ] at ha
    rw [hz_eq, abs_div, abs_of_pos (hbank a), div_le_iff₀ (hbank a)]
    have h := hF.fund a ha
    rw [hRV, hKy, inv_mul_le_iff₀ (yp_pos hk1 1245)] at h
    exact h
  have hscale := scaleConditions_inp hinp hdense
  have hC : (1 : ℝ) ≤ TK.C_star_trial := by unfold TK.C_star_trial; norm_num
  have hη : r.v2.P.η = ηS k := hr.v2.P_prec.2.1
  have hηS : 0 ≤ ηS k := by rw [← hη]; exact r.v2.P.hη_pos.le
  refine onePiece_pays_J hinp hk hPl hM ?_ hC hscale (r := inp.r_ref) (by rw [hOJ]; exact hJn)
    (by rw [hOJ, hreg.card]) (gOP_pos hk1) (div_nonneg (gOP_pos hk1).le (by norm_num)) le_rfl rfl
    hmax (by rw [hOJ]; exact hneutral) (by rw [hOJ]; exact hprotected)
    (OracleDensePlacements.bridge335_root hinp hdense hedges (by have := hscale.2.1; omega))
    (e_D := 6 * ηS k) (by positivity) ?_ (floor_G4 hk1) hM₀ ht₀ (by rw [hOJ]; exact hh₀) hzJ
    (yp_pos hk1 1245).le ht0 (afford_numeric hk1 hsmall)
  · rw [TK.slotListSet_singleton]
    have h0 : 0 ≤ inp.mval V inp.r_ref D.R.toSet := (V _).val_nonneg _
    have h1 := OracleDenseAuditF5.ypow_le_one hk1 40
    nlinarith
  · intro h hh hne a ha
    rw [hOJ] at hh
    rw [TK.slotListSet_singleton, ← hη]
    have hc := hratio a
    have hb1 := bankRatio_le_one hk1
    have hR0 := (hbank a).le
    have hc' : resC r a ≤ inp.mval V a D.R.toSet := by nlinarith
    have hη0 : 0 ≤ 6 * r.v2.P.η := by have := r.v2.P.hη_pos; linarith
    exact (hDQ h hh hne a ha).trans (mul_le_mul_of_nonneg_left hc' hη0)

end OnePiecePaysRoot

section OnePieceSpec

open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k}

/-- **Specification of the one-piece tail.** In the one-piece regime with no large demand, the tail
returns an outcome with the guarantee of the audit within `20/64` of the level budget, when the
funded one-piece exit meets its obligation. -/
theorem rootOpF5_spec (hCw : C_w_f5_probe ≤ C_w) (F5 : FineF5Runner) (hCf : F5.C_w_f5 ≤ C_w)
    (A : RootOPExit) (hCa : A.C_w_op ≤ C_w)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J)
    (hbig : ¬ AuxAllBig r s₀) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (rootOpF5 F5 A rec blk inp r s₀ J) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold rootOpF5
  refine finePipe_spec hCw hinp hdense hroot rec blk hBb hb hcontig hrec hr hz hcls _ _
    (fun _ _ _ _ _ => True) (fun st ext steps recut _ _ => .pure ⟨?_, (fun out h => nomatch h),
      fun _ _ => trivial⟩) fun x st ext steps recut hh hb0 _ => ?_
  · simp only [Nat.cast_zero]; positivity
  refine F5.spec C_w hCf V j₀ inp blk r.v2 st ext steps recut _ _ _ _ _ _ _ hroot hfine hh hb0
    (opAuxJ_dem hinp hr hbig) (fun i hi => absurd hi (lt_irrefl 0)) (fun res u D hctx => ?_)
    fun res u D hctx => (opJ_cal_absurd hinp hdense hr hreg hctx).elim
  exact A.spec C_w hCa V j₀ inp blk r s₀ J st ext steps recut res u D hroot hdense hedges href hr
    hfine hreg hbig hh hb0 hctx (opFacts_of_ctx hinp hdense hr hfine hreg hctx)

end OnePieceSpec

/-! ## Part 6: The passed cycle tail and the sites of the cycle pairs

When every interval passes the low window, the paper orients the cycles before the trials
(line 2716 of the paper). The face debits of each witness at her head depend on which arm sits
there, so the trial must run on children whose tables carry these debits, and layout `0` must
place the oriented pairs. Such a trial state places other pieces than the ready hand-off, so it is
a new preliminary state, with its own validity and audit extension. The passed tail is therefore a
callback (`RootPassTail`), which may use the runner of Section F.5.

The orientation flips the pair of a cycle between its head and its back title, which is what the
averaging of Section E.3 needs (`OracleDenseFineRootComplete.cycleSites_orient`). We hand the tail
this fact. When the preliminary stage chose its sites by `rootCycleSites`, the layout places the
pair of every cycle of the regime at its head and back title (`site_of_rule`). -/

section PassTail

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites rootCycleSites)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ stockP)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact ruleExt ruleExt_eq)

variable {n K k : ℕ}

/-- **The passed cycle tail** (Sections E.1, F.4 and F.5): the trial with the oriented cycle pairs
and their face debits, the nominations on the restored scores, the high window of a failed
nomination, and the calibrated exit. It receives the runner of Section F.5, the passed marks of
the low window and the sites of the cycle pairs, and returns an outcome with the guarantee of the
audit within `31/64` of the level budget. -/
structure RootPassTail where
  C_w_pass : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], FineF5Runner →
    ((Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) →
    (Fin k → β) → EnclosedLevelInput n K k → (r : FinePrelimReady n K k) →
    CalibrationPrefixResult (Fin k) → (D : CycleSites k r.v2.lay.S.numForeground) →
    (Fin D.c₂ → ℝ × ℝ × ℝ) → ℝ → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_pass ≤ C_w → ∀ (F5 : FineF5Runner), F5.C_w_f5 ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ},
    (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b →
    b ≤ GlobalComplexity.levelsH K + 1 →
    OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm) →
    (∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c)) →
    ∀ (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
      (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ),
    ZeroMErrHyp V inp r.v2 → (∀ a, LoopI K (r.v2.st.layout a).child) →
    PassCtx C_w j₀ V inp r res D mk hZ → r.v2.lay.site = D.site (depot₀ inp) →
    SpecDep V (fun out q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (run F5 rec blk inp r res D mk hZ)

/-- Two proofs of existence for equal predicates choose the same witness. -/
lemma choose_congr {α : Sort*} {p q : α → Prop} (e : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    hp.choose = hq.choose := by
  subst e; rfl

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

open Classical in
/-- The site rule of the cycle regime, on a stock with the parameters that it reads. -/
lemma ruleExt_rootCycleSites (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (hP : P = stockP inp hk)
    (sv : Fin k → ℝ) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    ruleExt rootCycleSites inp hk S sv fg zc =
      if h : ∃ D : CycleSites k S.numForeground,
          D.Good inp (fun s i => (fg i s).1 - (fg i s).2) (fun i => S.bVal i * sv i) then
        h.choose.site (depot₀ inp)
      else fun _ _ => depot₀ inp := by
  subst hP
  rw [ruleExt_eq]
  rfl

/-- **The layout places the pairs of the regime's cycles at their heads and back titles** when the
preliminary stage chose its sites by `rootCycleSites`. -/
theorem site_of_rule (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : RuleSiteFact rootCycleSites inp r)
    (h : ∃ D : CycleSites k r.v2.lay.S.numForeground, D.Good inp (pairD r) (resC r)) :
    r.v2.lay.site = h.choose.site (depot₀ inp) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hP, hs⟩ := hsite hk
  rw [hs, ruleExt_rootCycleSites inp hk r.v2.lay.S hP]
  have e : (fun D : CycleSites k r.v2.lay.S.numForeground =>
      D.Good inp (fun s i => (r.v2.fgRead i s).1 - (r.v2.fgRead i s).2)
        (fun i => r.v2.lay.S.bVal i * r.v2.full.sv i)) =
      fun D => D.Good inp (pairD r) (resC r) := by
    have ec : (fun i => r.v2.lay.S.bVal i * r.v2.full.sv i) = resC r := by
      funext i
      show _ = r.v2.st.c0 i
      rw [hr.v2.c0_eq, hr.v2.sv_eq]
    rw [ec]
    rfl
  have h' : ∃ D : CycleSites k r.v2.lay.S.numForeground,
      D.Good inp (fun s i => (r.v2.fgRead i s).1 - (r.v2.fgRead i s).2)
        (fun i => r.v2.lay.S.bVal i * r.v2.full.sv i) := by
    rw [e]; exact h
  rw [dite_eq_left h', choose_congr e h' h]

end PassTail

/-! ## Part 7: The root nonneutral fine step, assembled

The cycle tail dispatches on the low window's outcome: a discrepancy is returned, a signed pair
goes to the low-window tail, and passed marks go to the passed tail (`rootCycF5`). With the
one-piece tail, the regime of `OracleDenseFineRootComplete` is complete (`runRootFineComplete`).
We follow the proof of `runRootFineNonNeutral_spec`, since the passed tail needs to know that its
cycle data are those that the site rule used (`site_of_rule`). The low window fits `1/64` of the
level budget, and each tail fits `31/64`, so the step fits `32/64` (`runRootFineComplete_spec`). -/

section Assembly

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open LeanCubic.UpperBound.OracleDenseFineCycleStage
open LeanCubic.UpperBound.OracleDenseFineRootComplete
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact)

variable {n K k : ℕ}

/-- **The cycle tail at the root.** -/
noncomputable def rootCycF5 (F5 : FineF5Runner) (Pt : RootPassTail) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground) :
    LowOut D.c₂ k → RWTree n (EnclosedLevelOutcome k)
  | .disc o => .pure o
  | .wit x XS YS => rootWitF5 F5 rec blk inp r (D.wt x) XS YS
  | .pass mk hZ => Pt.run F5 rec blk inp r res D mk hZ

/-- **The root nonneutral fine step**: the regime of `OracleDenseFineRootComplete` with its three
tails. -/
noncomputable def runRootFineComplete (F5 : FineF5Runner) (A : RootOPExit) (Pt : RootPassTail)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  runRootFineNonNeutral inp r res (rootCycF5 F5 Pt rec blk inp r res) (rootOpF5 F5 A rec blk inp r)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The root nonneutral fine step meets its budget** (Sections E.3, E.4, F.4 and F.5). At the
genuine root of a dense level with fine stock, `heavyBuyer inp` as the reference buyer, a passed
calibration, positive reserves, fewer than `m / 4` pairs with a neutral back, and the sites of
`rootCycleSites`, suppose that the children meet `MasterPost` at level `j + 1`, that the refinement
of the matched entries and the loop invariant of the children hold, and that the runner of
Section F.5, the funded one-piece exit and the passed cycle tail meet their obligations. Then the
step returns an outcome with the guarantee of the audit within `32/64` of the level budget. -/
theorem runRootFineComplete_spec (hCw : C_w_f5_probe ≤ C_w) (F5 : FineF5Runner)
    (hCf : F5.C_w_f5 ≤ C_w) (A : RootOPExit) (hCa : A.C_w_op ≤ C_w) (Pt : RootPassTail)
    (hCp : Pt.C_w_pass ≤ C_w)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpass : res.passed = true) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hfew : 4 * (inp.G.neutralBackPairs (pairD r) (resC r) (eOut k) (rootCand inp)
      Finset.univ).card < r.v2.lay.S.numForeground)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hsite : RuleSiteFact rootCycleSites inp r) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootFineComplete F5 A Pt rec blk inp r res) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCf' : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
    rw [href]; exact rootHeavyDeg_of_heavyBuyer hinp hdense
  have hcomp := fun i (hi : i ∈ refBuyers inp) => comp_of_heavyBuyer href hi
  have hret := inRetained_ref_of_heavyBuyer hinp hdense href
  unfold runRootFineComplete runRootFineNonNeutral
  split_ifs with h h2 hbig
  · set D := h.choose with hDdef
    have hD : D.Good inp (pairD r) (resC r) := h.choose_spec
    have hsD : r.v2.lay.site = D.site (OracleDenseC2Prelim.depot₀ inp) :=
      site_of_rule hinp hr hsite h
    obtain ⟨hc₂, hw, hgap⟩ := hD.facts
    have hlow := rootLow_spec C_w hinp hr hfine hres hpass hpos hcomp hw hgap
    have hcost := rootLow_cost_le hCf' hinp hc₂
    refine (SpecDep.of_spec hlow).bind fun lo m₁ ⟨hpost, hm₁⟩ => ?_
    have hm₁' : (m₁ : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
      le_trans (by exact_mod_cast hm₁) hcost
    cases lo with
    | disc o =>
        refine .pure ⟨?_, rootLow_disc_post blk hpost⟩
        push_cast; linarith
    | wit x X Y =>
        obtain ⟨hX, hY, -, heq, hgap', hfit⟩ := hpost
        refine (rootWitF5_spec hCw F5 hCf hinp hdense hroot rec blk hBb hb hcontig hrec hr hfine
          hres hpos hret hz hcls (hw x) hX hY heq hgap' (hfit (D.wt x))).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
    | pass mk hZ =>
        refine (Pt.spec C_w hCp F5 hCf V j₀ inp rec blk hBb hb hcontig hrec r res D mk hZ hz hcls
          ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, hpost⟩ hsD).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
  · refine .pure ⟨by simp only [Nat.cast_zero]; linarith, ?_⟩
    have hs := auxAllPick_sem (C_w := C_w) hinp hr hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r h2.choose hbig.choose
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · exact (rootOpF5_spec hCw F5 hCf A hCa hinp hdense hroot hedges href rec blk hBb hb hcontig hrec
      hr hfine hz hcls h2.choose_spec.choose_spec hbig).mono fun out q ⟨hq, hp⟩ =>
        ⟨by linarith, hp⟩
  · exfalso
    obtain ⟨hcard, hheads, hnonp⟩ := rootCand_spec hinp hdeg
    rcases root_nonneutral_dichotomy hinp hr hfine hcard hheads hnonp (eIn_pos hk1).le hfew with
      ⟨q, pairOf, head, wit, hA⟩ | ⟨s₀, J, hreg⟩
    · exact h (exists_good_sites hinp hdense hA)
    · exact h2 ⟨s₀, J, hreg⟩

end Assembly

end LeanCubic.UpperBound.OracleDenseFineRootFinish
