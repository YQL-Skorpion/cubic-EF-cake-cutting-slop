import LeanCubic.UpperBound.OracleDenseFineNeutralComplete
import LeanCubic.UpperBound.OracleDenseF5ProbeBridge
import LeanCubic.UpperBound.OracleDenseSmallEPay

/-!
# The hand-off of a failed packet test, and the neutral dense level around it

`OracleDenseFineNeutralComplete` leaves the neutral dense level with one open input: the hand-off
on the recut grants of each outcome of the neutral stage, i.e. the probe, Section F.5 and its exits
(`HandOffSpec`). This module builds this hand-off after a failed packet test (`PayOutcome.miss`)
and proves its guarantee, and the level that uses it meets `MasterPost` within the level budget
(`runPostedLevel_spec`). Two inputs remain open. The funded payments of Lemma D.1 and
Proposition 3.3.4 enter as callbacks, and they only run after a failed measurement, which leaves
every row's reserve below `N^{-411}` of its account. The hand-off of passed packets
(`PayOutcome.packets`) and of the other regimes enters as a hypothesis, as in
`OracleDenseFineNeutralComplete`.

## The idea

After a failed packet test, both layouts keep the whole reserve `C_0`, and row `i` misvalues a
packet `I_s ⊆ C_0` against the reference buyer by more than `κ_S c_i`. We want every exit after
close shares on a small held chart to end in a verified outcome. Each such exit holds an account
whose chart is the held chart `E`, the reserve `C_0` and the anchor `R` (Section F.5), so `I_s` is
a slot of the chart. Lemma F.2 on the indicator of `I_s` is then a measured division between row
`i` and the reference buyer, as soon as their shares of `I_s` in the chart differ enough. So the
exit needs neither an account on `C_0` alone nor a payment.

## The protocol

1. *The hand-off* (`missHandOff`) runs `runProbeAndF5` on the ready state itself, with the
   precision mode `t = N^{-83}`, `e_* = N^{-996}`, and no auxiliary or extra demands (`missCb`).
2. *Every exit* reads rows `i` and `r_ref` on the chart and measures `I_s` if their shares are far
   enough apart (`measExit`). Otherwise the funded exits run the funded payments (`FundedExits`).
   The calibrated exit always measures, and the auxiliary exit never runs.
3. *The level* (`runPostedLevel`) is `runNeutralLevel` with this hand-off at a failed packet test.

## What the module proves

* *The runner with the anchor at the calibrated exit* (Part 1). `runProbeAndF5` reads the anchor
  before it calls its calibrated exit and finds it below `min(1/4, t/4)` of the attaining row's
  account. We hand this reading to the exit (`CbValidA`) and prove the runner's guarantee for it
  (`runProbeAndF5_specA`, `(16/64)` of the level budget).
* *The measurement exit* (Part 2). Within `2 |E|` queries, `measExit` returns the measured division
  of Lemma F.2 on the grants of the account with three times its held slots, or runs its fallback,
  which then knows that the measurement failed (`measExit_spec`, `MeasFails`).
* *The gap* (Part 3). At the calibrated exit, the reserve holds at least `2/3` of the account in
  every row, and the chart's slots add at most `N^{-912}` of the account to its value. So the two
  shares of `I_s` differ by at least `κ_S / 2`, and the measurement succeeds (`share_gap`,
  `not_measFails_of_cal`). Conversely, a failed measurement at any exit leaves every row's reserve
  below `N^{-411}` of its account (`share_core`, `reserve_tiny_of_measFails`).
* *The hand-off* (Part 4). The audit's facts give the probe's hypotheses on the ready state
  (`missRunHyp`). Every exit holds the retained account of the audit data, whose grants satisfy the
  extended invariant (`exit_shape`, `exit_frag`), and has the facts of the reserve (`MissFacts`).
  So the exits are valid (`missCb_valid`), and the hand-off returns an outcome with `AuditPost`
  within `(16/64)` of the level budget (`missHandOff_spec`), given `FundedExits.Valid`.
* *The level* (Part 5). For `C_w ≥ C_w_f5_probe` the audit's stages fit `(1/64)` of the level
  budget (`core_fits_probe`), so the hand-off may take `(16/64)` (`HandOffSpecB`,
  `runDenseF1CompleteV2_specB`, `afterReady_specB`). The level meets `MasterPost` within `31/64`
  for the stage, `2/64` and the tail readings for the layouts and the audit's stages, and `16/64`
  for the hand-off (`runPostedLevel_spec`).
* *The constants of the packet exit* (Part 6). The two bounds that the packet exit draws from its
  posted shortfall, and the allowance of its account, hold at `t₀ ≤ N^{-510}`
  (`small_le_α_510`, `short_const_510`, `short_le_N22_510`).

## Where this departs from the prompt

* *A measurement in place of the account on `C_0`.* The prompt asked to restore an unrebalanced
  account `X` on `C_0` at the calibrated exit and to call
  `OracleDenseFineNeutralComplete.neutralExit_miss_done`. `CalExitIn.Valid'` needs an account whose
  held chart is exactly `C_0`, so the held chart and the anchor would be granted, and the account's
  shortfall would have to be proved anew in units of `c_i` alone. The measurement needs neither,
  and it also serves the funded exits whenever the reserve is not negligible.
* *The calibrated exit needs the anchor's reading.* `ProbeCallbacks.Valid.cal_spec` keeps only
  that no demand is funded, which does not bound the anchor from above, so the reserve's share of
  the account would be unknown. `CbValidA` passes the reading on, and Part 1 restates the runner's
  proof for it.
* *No matched-debit refinement.* The prompt asked to run `zeroMErrStage` first. Its refined state
  breaks `PrelimV2Ready.Valid.matched_free`, while the audit's stages and the probe's context need
  the ready state. The probe's debit-free title of every row is already the matched title of the
  ready state (`matched_free`), so the hand-off runs on the ready state, and the stage is not
  needed.
* *The significance threshold* is `e_* = N^{-996}`, the smallest that `ProbeCallbacks.Valid`
  allows, as the prompt itself corrects.
* *The budget.* The level keeps the layouts and the audit of `OracleDenseFineNeutralComplete`. With
  `C_w ≥ C_w_f5_probe` the audit's stages fit `1/64` of the budget, so the hand-off fits beside
  them, and the whole level takes at most `51/64` of its budget.
* *The funded exits stay callbacks*, as the prompt allowed. They now run only after a failed
  measurement, and then they know that every row values `C_0` at most `N^{-411}` of its account.
  Their payments are blocked as `OracleDenseF5ProbeBridge` records.

## What the module does not build

* *The hand-off of passed packets.* The packet exit needs the stopped matching's shortfall on the
  posted table (`NeutralExitHyp.posted`), hence children that ran on the posted table. The
  prompt's route posts the debits into a new preliminary state, runs the children and the audit on
  it, restores the installed holdings with a reserve of several slots, probes the posted scores,
  and runs Section F.5 with that reserve. Each step restates an existing module. The probe needs
  `DenseAuditExtValid`, whose `placedVal_eq` ties the children's tables to the physical pieces, so a
  posted state needs its own extension and a probe proved on it. The restoration of Appendix G.3
  and the data of Section F.5 hold a reserve of at most one slot (`layReserve`, `F5Data.C`). The
  prompt's argument that the posted shift keeps the private fit is about the debit construction of
  `OracleDenseStockPrelim`, since `fitC` fits the normalized old table (`normTable`). So
  `runPostedLevel_spec` takes the hand-off of passed packets, like that of the other regimes, as
  `HandOffSpecB (16/64)`.
* *The packet exit at `t₀ ≤ N^{-510}`.* `PkExitIn.Valid` fixes `t₀ ≤ N^{-1000}`, so a relaxed exit
  needs its own copy of Parts 8 and 9 of `OracleDenseFineNeutralPay`, with the constants of Part 6.
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralPosted

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The runner of the probe and Section F.5, with the anchor at the calibrated exit

`OracleDenseF5ProbeBridge.runProbeAndF5` calls its calibrated exit after it has read the anchor
`R` and found it below `min(1/4, t/4)` of the attaining row's account. The exit's obligation
`ProbeCallbacks.Valid.cal_spec` keeps only the consequence that no demand is funded. We need the
reading itself: an exit that measures inside the account wants the reserve to hold most of the
account in every row, and the anchor's reading is what tells it so. So we restate the validity of
the exits with this reading handed to the calibrated exit (`CbValidA`), and prove the runner's
guarantee for it (`runProbeAndF5_specA`). The runner is the same, and so is the proof, up to the
one line that calls the calibrated exit. -/

section RunnerA

open Classical

variable {n K k : ℕ}

/-- **The validity of the exits**, as `ProbeCallbacks.Valid`, except that the calibrated exit also
learns the anchor's reading in the attaining row `u`: it is below `min(1/4, t/4)` of `u`'s
account. -/
structure CbValidA (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ProbeCallbacks n K k) : Prop where
  mode_t_ge : ypow k 83 ≤ cb.mode_t
  eStar_ge : ypow k 996 ≤ cb.mode_eStar
  eStar_le : cb.mode_eStar ≤ 1 / 8
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  aux_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    PFunded V inp st cb res u D → cb.aux_p u = demP st res cb u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runAux D u)
  fit_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    PFunded V inp st cb res u D → cb.aux_p u ≠ demP st res cb u →
    st.bErr u = demP st res cb u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runFit D u)
  exch_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    PFunded V inp st cb res u D → cb.aux_p u ≠ demP st res cb u →
    st.bErr u ≠ demP st res cb u → DtOf res cb.extraD u = demP st res cb u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runExch D u)
  /-- The calibrated exit, with the anchor's reading in the attaining row `u`. -/
  cal_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    (∀ a, KtaxF k * demP st res cb a < cb.mode_t * D.cV a) →
    D.RV u < min (1 / 4) (cb.mode_t / 4) * (D.d.sRec u + D.cV u + D.RV u) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runCal D)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {cb : ProbeCallbacks n K k}

/-- The demands are nonnegative, fit the threshold, and fit the anchor host
(`demP_facts` for `CbValidA`). -/
lemma demP_factsA (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : CbValidA C_w j₀ V inp blk r st ext steps recut cb) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    (∀ a, 0 ≤ DtOf res cb.extraD a) ∧
    (∀ a, KtaxF k * DtOf res cb.extraD a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k)) ∧
    (∀ a, 0 ≤ demP st res cb a) ∧
    (∀ a, KtaxF k * demP st res cb a ≤ inp.mval V a r.st.anchorHost.toSet) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  refine ⟨hDt0, hDtfit, fun a => (hDt0 a).trans (le_demOf_D a), fun a => ?_⟩
  have hfit : KtaxF k * demP st res cb a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    show KtaxF k * max (max (DtOf res cb.extraD a) (st.bErr a)) (cb.aux_p a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (max_le (hDtfit a) (hh.same.bErr_fit' hr a)) (hcb.aux_le a)
  have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
      99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact hfit.trans (this.trans hA)

/-- **Section F.5 on the marks** (`afterMarks_spec` for `CbValidA`). -/
theorem afterMarks_specA (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : CbValidA C_w j₀ V inp blk r st ext steps recut cb) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demP st res cb) a (marks a)) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarks inp r st steps recut cb (demP st res cb) hk marks
        (chooseDst cb res (demP st res cb) (topOf hk (demP st res cb) marks))) := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  obtain ⟨hDt0, hDtfit, hdem0, -⟩ := demP_factsA hh hcb hres
  set dem := demP st res cb with hdem_def
  set u := topOf hk dem marks with hu_def
  set dst := chooseDst cb res dem u with hdst_def
  have hP := OracleDenseF5Recut.shellByPos_part hr hk dst
  unfold afterMarks
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  have hElen := hh.children.Elen
  have hH₁ := hc.recHeld_len hElen dst
  have hH₂ := hc.recHeld_len hElen dst.rev
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (layReserve r.st dst) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev) (fun _ => [])
    (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  set c0 : Fin k → ℝ := fun a => oR.fC (inp.reader a) with hc0_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  have hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)) := fun a => hoR.2.1 a
  set d := dataP inp r hk dst steps recut hP oR oS dem with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc
    ((ProbeShort.of_probe hk hres).mono fun i => le_max_left _ _) hDt0 hDtfit hcb.aux_le hk dst hP
    hsR hsS hc0
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = u := rfl
  refine (SpecDep.of_spec (f5Rest_spec C_w hCw0 hF hinp hdense hmd)).bind
    fun o m₃ ⟨⟨⟨hosem, hoext⟩, hleaf⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := OracleDenseF5Recut.f5Recut_cost_le hCw hinp hdense (m₃ := k + m₃)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 h5
    have e : k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) = m₁ + (m₂ + ((k + m₃) + (m₄ + m₅))) := by omega
    rw [e]; exact h
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hh.fragOK dst hk hP sR sS c0 _ out hoext hosem,
        fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (hlenC dst) (hlenC dst.rev)
          acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false_probe hc hres (fun i => le_max_left _ _) hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEStageP
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hRtop : R = d.anchor (marks u) := hleaf acct held C R rfl
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hpos := hosem.2.2.1
      have hshare := hosem.2.2.2
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          cb.mode_eStar * acct.effVal V inp i),
          PSmallECtx C_w j₀ V inp r st ext steps recut cb res u
            (mkSE d acct held C R c0 fun a => fR (inp.reader a)) := fun hsmall =>
        { ctx := hc
          probe := hres
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := hext
          cV_eq := fun a => by
            show c0 a = inp.mval V a (optSet C)
            rw [hc0 a, hC]; rfl
          RV_eq := hfR
          smallE := hsmall }
      have hk1 : 1 ≤ k := hk
      split_ifs with hsig hcal hAux hFit
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_probe hc hres (fun i => le_max_left _ _) hk dst hP
          hcb.eStar_ge (hcb.eStar_le.trans (by norm_num)) hosem hext ⟨i, ?_⟩
        show cb.mode_eStar * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
        rw [hU i, ← hF.sRec i]
        exact hi
      · -- the calibrated exit, with the anchor's reading
        push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        have ht : 0 < cb.mode_t := lt_of_lt_of_le (ypow_pos hk 83) hcb.mode_t_ge
        obtain ⟨hg4, hg8⟩ := gGap_le_t hk hcb.mode_t_ge
        have hcalb : ∀ a, KtaxF k * dem a < cb.mode_t * c0 a := by
          intro a
          have hRa : KtaxF k * dem a ≤ fR (inp.reader a) := by
            rw [hfR a]; exact hRdem a
          have hsh := (hshare a u).2.2
          rw [← hfR a, ← hfR u, hU a, hU u] at hsh
          have hsa : d.sRec a ≤ cb.mode_eStar * (d.sRec a + c0 a + fR (inp.reader a)) := hsig a
          have hUa := hpos a
          have hUu := hpos u
          rw [hU a] at hUa
          rw [hU u] at hUu
          exact cal_bound hUa hUu ht hcb.eStar_le rfl hg4 hg8 rfl hsa hRa hsh hcal
        exact (hcb.cal_spec res u _ (hctx hsmall) hcalb hcal).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      all_goals
        push Not at hsig hcal
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        have ht : 0 < cb.mode_t := lt_of_lt_of_le (ypow_pos hk 83) hcb.mode_t_ge
        have hmin : 0 < min (1 / 4 : ℝ) (cb.mode_t / 4) := lt_min (by norm_num) (by positivity)
        have hUu : 0 < d.sRec u + c0 u + fR (inp.reader u) := by rw [← hU u]; exact hpos u
        have hRpos : 0 < fR (inp.reader u) := lt_of_lt_of_le (mul_pos hmin hUu) hcal
        obtain ⟨-, hupos, hnone⟩ := anchor_facts hF hmd
        rw [htop] at hupos hnone
        have hex : ∃ a, 0 < d.demand a := by
          by_contra hno
          have hx := hnone hno
          have : fR (inp.reader u) = 0 := by
            rw [hfR u, hRtop, hx]; exact mval_anchor_left d u
          linarith
        obtain ⟨hdu, hRu⟩ := hupos hex
        have hfund : PFunded V inp st cb res u (mkSE d acct held C R c0 fun a => fR (inp.reader a)) := by
          refine ⟨hdu, ?_, ?_⟩
          · show fR (inp.reader u) = KtaxF k * dem u
            rw [hfR u, hRtop]; exact hRu
          · show min (1 / 4) (cb.mode_t / 4) * acct.effVal V inp u ≤ fR (inp.reader u)
            rw [hU u]; exact hcal
      · exact (hcb.aux_spec res u _ (hctx hsmall) hfund hAux).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · exact (hcb.fit_spec res u _ (hctx hsmall) hfund hAux hFit).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · have hDt : DtOf res cb.extraD u = dem u := by
          rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u with
            h | h | h
          · exact absurd h.symm hAux
          · exact absurd h.symm hFit
          · exact h.symm
        exact (hcb.exch_spec res u _ (hctx hsmall) hfund hAux hFit hDt).mono
          fun out m₅ ⟨h5, hpost⟩ => ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

/-- **Section F.5 after the probe** (`afterProbe_spec` for `CbValidA`). -/
theorem afterProbe_specA (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : CbValidA C_w j₀ V inp blk r st ext steps recut cb) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbe inp r st steps recut cb res) := by
  have hinp := hh.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨-, -, hdem0, hhost⟩ := demP_factsA hh hcb hres
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  unfold afterProbe
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  refine (SpecDep.of_spec (markDem_spec V inp r.st.anchorHost hKpos.le hdem0 hhost)).bind
    fun marks m₀ ⟨hm, hm₀⟩ => ?_
  refine (afterMarks_specA hCw hh hcb hres hk hm).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
  have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
  exact this.trans hq

/-- **The probe and Section F.5 on the recut grants** (`runProbeAndF5_spec` for `CbValidA`):
within `(16/64)` of the level budget, every outcome has `AuditPost`. -/
theorem runProbeAndF5_specA (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : CbValidA C_w j₀ V inp blk r st ext steps recut cb) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runProbeAndF5 inp r st ext steps recut cb) := by
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
  unfold runProbeAndF5
  refine (runF5RecutProbe_spec hCw hh.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbe_specA hCw' hh hcb hpost).mono fun out q ⟨hq, hout⟩ => ⟨?_, hout⟩
      push_cast
      linarith

end RunnerA

/-! ## Part 2: A measurement inside the account of an exit

Lemma F.2 refines a valid held chart on the indicator of one of its slots `I`, and the refined
account separates two rows whose shares of `I` differ by `g` with `N^{-84} g / 2 ≥ N^{-19000}`
(`OracleDenseFineNeutralPay.measAcct_sem`). The midpoint of the refinement is the average of the two
shares, so an exit that wants to measure must know both shares exactly. We know the two values of
`I` from the packet stage, and we read the two values of the held chart, one query per slot and row
(`measExit`). If the shares turn out too close, the exit hands over to a fallback, which then knows
that the measurement failed (`MeasFails`). -/

section Measure

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (measAcct chartShare chart_pos measAcct_sem)

variable {n K k : ℕ}

/-- The readers of row `i` and of the reference buyer. -/
def measReaders (inp : EnclosedLevelInput n K k) (i : Fin k) : Finset (Fin n) :=
  {inp.reader i, inp.reader inp.r_ref}

/-- **The measurement exit.** Read rows `i` and `r_ref` on the held chart of `acct`. If their shares
of `I`, whose values are `vi` and `vref`, are far enough apart, return the measured division on the
indicator of `I`. Otherwise run the fallback `fb`. -/
noncomputable def measExit (inp : EnclosedLevelInput n K k) (I : CakeSlot) (i : Fin k)
    (vi vref : ℝ) (acct : EnclosedAccount k) (fb : RWTree n (EnclosedLevelOutcome k)) :
    RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset (acct.E.map TK.WeightedSlot.slot) (measReaders inp i)).bind fun f =>
    if gGap k ≤ ypow k 84 * |vi / f (inp.reader i) - vref / f (inp.reader inp.r_ref)| / 2 then
      .pure (.earlyDivision
        (measAcct acct I ((vi / f (inp.reader i) + vref / f (inp.reader inp.r_ref)) / 2))
        (.measured i inp.r_ref))
    else fb

/-- **The measurement fails**: the shares of `I` in rows `i` and `r_ref` are too close for
Lemma F.2. -/
def MeasFails (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) (I : CakeSlot) (i : Fin k) : Prop :=
  ypow k 84 * |chartShare V inp acct I i - chartShare V inp acct I inp.r_ref| / 2 < gGap k

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

lemma card_measReaders (inp : EnclosedLevelInput n K k) (i : Fin k) :
    (measReaders inp i).card ≤ 2 := by
  unfold measReaders
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- A reading of the held chart is its value. -/
lemma read_chart {acct : EnclosedAccount k} (hacct : acct.Valid V inp) {f : Fin n → ℝ}
    {R : Finset (Fin n)}
    (hf : ∀ x ∈ R, f x = ((acct.E.map TK.WeightedSlot.slot).map fun S => (V x).val S.toSet).sum)
    {a : Fin k} (ha : inp.reader a ∈ R) :
    f (inp.reader a) = inp.mval V a (TK.wslotSet acct.E) := by
  rw [hf _ ha]
  unfold EnclosedLevelInput.mval TK.wslotSet
  rw [TK.val_slotListSet_eq_sum _ _ hacct.cover.rest_pw]

/-- **The measurement exit has the guarantee of the audit.** If the measurement succeeds, the
outcome is the measured division of Lemma F.2, on the grants of `acct`, with three times its held
slots, after at most `2 |E|` queries. Otherwise the fallback runs, knowing that the measurement
failed. -/
theorem measExit_spec (hk : 1 ≤ k) {acct : EnclosedAccount k}
    (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a) {I : CakeSlot}
    (hI : I.toSet ⊆ TK.wslotSet acct.E) {i : Fin k} {vi vref : ℝ}
    (hvi : inp.mval V i I.toSet = vi) (hvref : inp.mval V inp.r_ref I.toSet = vref)
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants)
    (hlen : 3 * acct.E.length ≤ divSlotCap K inp.j)
    {B : ℝ} (hB : 0 ≤ B) {fb : RWTree n (EnclosedLevelOutcome k)}
    (hfb : MeasFails V inp acct I i →
      SpecDep V (fun out q => (q : ℝ) ≤ B ∧ AuditPost C_w V inp blk out) fb) :
    SpecDep V (fun out q => (q : ℝ) ≤ 2 * acct.E.length + B ∧ AuditPost C_w V inp blk out)
      (measExit inp I i vi vref acct fb) := by
  unfold measExit
  refine (SpecDep.of_spec (TK.evalSlotListOnFinset_spec V (acct.E.map TK.WeightedSlot.slot)
    (measReaders inp i))).bind fun f m ⟨hf, hm⟩ => ?_
  have hmR : (m : ℝ) ≤ 2 * acct.E.length := by
    have h1 : m ≤ acct.E.length * 2 := by
      rw [List.length_map] at hm
      exact hm.trans (Nat.mul_le_mul_left _ (card_measReaders inp i))
    have h2 : ((acct.E.length * 2 : ℕ) : ℝ) = 2 * acct.E.length := by push_cast; ring
    rw [← h2]; exact_mod_cast h1
  have hfi : f (inp.reader i) = inp.mval V i (TK.wslotSet acct.E) :=
    read_chart hacct hf (by simp [measReaders])
  have hfr : f (inp.reader inp.r_ref) = inp.mval V inp.r_ref (TK.wslotSet acct.E) :=
    read_chart hacct hf (by simp [measReaders])
  have hsi : vi / f (inp.reader i) = chartShare V inp acct I i := by
    rw [hfi, ← hvi]; rfl
  have hsr : vref / f (inp.reader inp.r_ref) = chartShare V inp acct I inp.r_ref := by
    rw [hfr, ← hvref]; rfl
  rw [hsi, hsr]
  split_ifs with hgap
  · have hsem := measAcct_sem (C_w := C_w) hk hacct hpos hI i inp.r_ref hgap
    refine .pure ⟨?_, hsem, ?_, fun acct' kind h => ?_⟩
    · simp only [add_zero]
      linarith
    · show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
      exact hfrag
    · cases h
      show (TK.buildIndicatorUnspent acct.E [I] _ _).length ≤ _
      rw [OracleDenseNarrowPay.length_buildIndicatorUnspent_singleton]
      exact hlen
  · push Not at hgap
    refine (hfb hgap).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    push_cast
    linarith

end Measure

/-! ## Part 3: At the calibrated exit, the failed packet separates its row from the reference buyer

At the calibrated exit after close shares, the account holds the held chart `E`, the reserve `C_0`
and the anchor `R`. The chart is small (at most `e_* = N^{-996}` of the account) and, by the
anchor's reading in the attaining row and the close shares of `R`, the anchor is below a quarter of
the account in every row. So the reserve holds at least `2/3` of the account in every row. A slot
of the held chart is worth at most `N^{84}` times its effective value, so the held chart's slots add
at most `N^{-912}` of the account to the value of the chart's slots. Row `i` misses `y_s c_i` on the
packet `I_s ⊆ C_0` by more than `κ_S c_i`, while the reference buyer values it at exactly
`y_s c_ref`, and the reserve's shares of the account agree up to `g_gap` in all rows. So the two
shares of `I_s` in the chart differ by at least `κ_S / 2`, far above what Lemma F.2 needs
(`not_measFails_of_cal`). -/

section Gap

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (measAcct chartShare chart_pos measAcct_sem κS
  gGap_le_of)

variable {n K k : ℕ}

/-- **The share gap of a misvalued piece of the reserve.** Rows `i` and `r` hold a reserve worth
`c_a ≥ (2/3) U_a` of their accounts `U_a`, whose shares agree up to `g`, and their charts are worth
`S_a ∈ [U_a, (1 + ε) U_a]`. If row `i` misses `y c_i` on a piece `I` by more than `κ c_i`, while row
`r` values it at `y c_r` with `0 ≤ y ≤ 1`, then the two shares of `I` in the charts differ by at
least `κ / 2`, provided `ε ≤ 1/100` and `10 (g + 2 ε) ≤ κ`. -/
lemma share_gap {ci cr Ui Ur Si Sr vi vr y κ g ε : ℝ} (hUi : 0 < Ui) (hUr : 0 < Ur)
    (hUSi : Ui ≤ Si) (hSUi : Si ≤ (1 + ε) * Ui) (hUSr : Ur ≤ Sr) (hSUr : Sr ≤ (1 + ε) * Ur)
    (hci : 2 / 3 * Ui ≤ ci) (hciU : ci ≤ Ui) (hcr0 : 0 ≤ cr) (hcrU : cr ≤ Ur)
    (hclose : |ci / Ui - cr / Ur| < g) (hvi : κ * ci < |vi - y * ci|) (hvr : vr = y * cr)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) (hκ : 10 * (g + 2 * ε) ≤ κ) :
    κ / 2 ≤ |vi / Si - vr / Sr| := by
  have hSi : 0 < Si := lt_of_lt_of_le hUi hUSi
  have hSr : 0 < Sr := lt_of_lt_of_le hUr hUSr
  have hci0 : 0 < ci := by linarith
  -- the split of the difference
  have hsplit : vi / Si - vr / Sr = (vi - y * ci) / Si + y * (ci / Si - cr / Sr) := by
    rw [hvr]; field_simp; ring
  -- the first term
  have hA : κ * (ci / Si) ≤ |(vi - y * ci) / Si| := by
    rw [abs_div, abs_of_pos hSi, mul_div_assoc', div_le_div_iff_of_pos_right hSi]
    exact hvi.le
  have hρ : 66 / 100 ≤ ci / Si := by
    rw [le_div_iff₀ hSi]
    nlinarith
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ g := le_trans (abs_nonneg _) hclose.le
    linarith
  have hA' : 66 / 100 * κ ≤ |(vi - y * ci) / Si| := by nlinarith
  -- the second term
  have hdi : |ci / Si - ci / Ui| ≤ ε := by
    rw [abs_sub_comm, abs_of_nonneg (by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left hci0.le hUi hUSi)]
    rw [div_sub_div _ _ hUi.ne' hSi.ne', div_le_iff₀ (by positivity)]
    nlinarith
  have hdr : |cr / Ur - cr / Sr| ≤ ε := by
    rw [abs_of_nonneg (by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left hcr0 hUr hUSr)]
    rw [div_sub_div _ _ hUr.ne' hSr.ne', div_le_iff₀ (by positivity)]
    nlinarith
  have hB : |y * (ci / Si - cr / Sr)| ≤ g + 2 * ε := by
    rw [abs_mul, abs_of_nonneg hy0]
    have h3 : |ci / Si - cr / Sr| ≤ |ci / Si - ci / Ui| + |ci / Ui - cr / Ur| + |cr / Ur - cr / Sr| := by
      have e : ci / Si - cr / Sr = (ci / Si - ci / Ui) + (ci / Ui - cr / Ur) + (cr / Ur - cr / Sr) := by
        ring
      rw [e]
      have h5 := abs_add_le (ci / Si - ci / Ui + (ci / Ui - cr / Ur)) (cr / Ur - cr / Sr)
      have h6 := abs_add_le (ci / Si - ci / Ui) (ci / Ui - cr / Ur)
      linarith
    have h4 : |ci / Si - cr / Sr| ≤ g + 2 * ε := by linarith
    nlinarith [abs_nonneg (ci / Si - cr / Sr)]
  rw [hsplit]
  have := abs_sub_abs_le_abs_add ((vi - y * ci) / Si) (y * (ci / Si - cr / Sr))
  linarith

/-- `10 (g_gap + 2 N^{-912}) ≤ κ_S`. -/
lemma κS_ge (hk : 1 ≤ k) : 10 * (gGap k + 2 * ypow k 912) ≤ κS k := by
  have hq : OracleDenseC2Prelim.qS k = ypow k 498 := by
    unfold OracleDenseC2Prelim.qS; rw [OracleDenseC2Prelim.yp_def, ypow_def]
  have hg : gGap k ≤ ypow k 912 := by unfold gGap; exact ypow_anti hk (by norm_num)
  have e912 : ypow k 912 = ypow k 498 * ypow k 2 * ypow k 412 := by
    rw [← ypow_add' k (rfl : 498 + 2 = 500), ← ypow_add' k (rfl : 500 + 412 = 912)]
  have hw : ypow k 412 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hz : (k : ℝ) ^ 2 * ypow k 2 = 1 / 1000000 := by
    rw [← ypow_def, ← mul_pow, k_mul_y hk]; norm_num
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY := ypow_pos hk 498
  have hz0 := ypow_pos hk 2
  have hw0 := (ypow_pos hk 412).le
  unfold κS OracleDenseFineNeutral.αN
  rw [hq]
  generalize ypow k 912 = t at hg e912 ⊢
  generalize gGap k = g at hg
  generalize ypow k 498 = Y at hY e912 ⊢
  generalize ypow k 2 = z at hz hz0 e912
  generalize ypow k 412 = w at hw hw0 e912
  rw [div_div, le_div_iff₀ (by positivity)]
  have hYz : Y * z * w ≤ Y * z / 1000 := by
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ Y * z)
    linarith
  have hkk : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hzk : ((k : ℝ) + 1) ^ 2 * z ≤ 4 / 1000000 := by nlinarith
  have hlhs : 10 * (g + 2 * t) ≤ 30 * (Y * z / 1000) := by nlinarith
  have : 30 * (Y * z / 1000) * (30 * ((k : ℝ) + 1) * (100 * ((k : ℝ) + 1))) ≤ Y := by
    have e : 30 * (Y * z / 1000) * (30 * ((k : ℝ) + 1) * (100 * ((k : ℝ) + 1))) =
        90 * Y * (((k : ℝ) + 1) ^ 2 * z) := by ring
    rw [e]
    nlinarith
  have hpos : 0 ≤ 30 * ((k : ℝ) + 1) * (100 * ((k : ℝ) + 1)) := by positivity
  nlinarith

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The value of a chart whose slots are those of `E`, then `C` and `R`. -/
lemma chart_val {acct : EnclosedAccount k} (hacct : acct.Valid V inp)
    {E : List (TK.WeightedSlot (Fin k))} {C R : CakeSlot}
    (hE : acct.E.map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot ++ [C, R]) (a : Fin k) :
    inp.mval V a (TK.wslotSet acct.E) =
      inp.mval V a (TK.wslotSet E) + inp.mval V a C.toSet + inp.mval V a R.toSet := by
  have hpw := hacct.cover.rest_pw
  rw [hE] at hpw
  have hpwE := (List.pairwise_append.mp hpw).1
  unfold EnclosedLevelInput.mval TK.wslotSet
  rw [hE, TK.val_slotListSet_eq_sum _ _ hpw, TK.val_slotListSet_eq_sum _ _ hpwE]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  ring

/-- **At the calibrated exit, the measurement on the failed packet succeeds.** The account holds a
held chart `E` worth at most `N^{-996}` of the account, the reserve `C_0` and the anchor `R`. Some
row reads the anchor below a quarter of its account, the shares of the reserve and of the anchor
agree up to `g_gap`, and row `i` misses `y c_i` on a piece `I ⊆ C_0` by more than `κ_S c_i`, while
the reference buyer values `I` at `y c_ref`. Then the shares of `I` in rows `i` and `r_ref` are far
enough apart for Lemma F.2. -/
theorem not_measFails_of_cal (hk : 1 ≤ k) {acct : EnclosedAccount k}
    (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a)
    {E : List (TK.WeightedSlot (Fin k))} {C R I : CakeSlot}
    (hE : acct.E.map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot ++ [C, R])
    (hheld : HeldOK K inp.j E)
    (hU : ∀ a, acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) E + inp.mval V a C.toSet +
      inp.mval V a R.toSet)
    (hsmall : ∀ a, TK.wslotEffVal (V (inp.reader a)) E ≤ ypow k 996 * acct.effVal V inp a)
    {u : Fin k} (hRu : inp.mval V u R.toSet < 1 / 4 * acct.effVal V inp u)
    (hshC : ∀ a b, |inp.mval V a C.toSet / acct.effVal V inp a -
      inp.mval V b C.toSet / acct.effVal V inp b| < gGap k)
    (hshR : ∀ a b, |inp.mval V a R.toSet / acct.effVal V inp a -
      inp.mval V b R.toSet / acct.effVal V inp b| < gGap k)
    (hIC : I.toSet ⊆ C.toSet) {i : Fin k} {y : ℝ}
    (hbad : κS k * inp.mval V i C.toSet < |inp.mval V i I.toSet - y * inp.mval V i C.toSet|)
    (href : inp.mval V inp.r_ref I.toSet = y * inp.mval V inp.r_ref C.toSet) :
    ¬ OracleDenseFineNeutralPosted.MeasFails V inp acct I i := by
  have hpwE : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    have hpw := hacct.cover.rest_pw
    rw [hE] at hpw
    exact (List.pairwise_append.mp hpw).1
  have hres_hi : ∀ e ∈ E, TK.wslotResidual e ≤ 1 :=
    fun e he => OracleDenseProp334.residual_le_one (hheld.refund_nonneg e he)
  have hres_lo : ∀ e ∈ E, ypow k 84 ≤ TK.wslotResidual e := fun e he => by
    rw [← floor_eq]; exact hheld.residual_floor e he
  -- the facts of every row
  have hrow : ∀ a, 2 / 3 * acct.effVal V inp a ≤ inp.mval V a C.toSet ∧
      inp.mval V a C.toSet ≤ acct.effVal V inp a ∧
      acct.effVal V inp a ≤ inp.mval V a (TK.wslotSet acct.E) ∧
      inp.mval V a (TK.wslotSet acct.E) ≤ (1 + ypow k 912) * acct.effVal V inp a := by
    intro a
    have hUa := hpos a
    obtain ⟨hb1, hb2⟩ := TK.wslotEffVal_bounds (V (inp.reader a)) hpwE hres_lo hres_hi
    have hval := chart_val hacct hE a
    have hUeq := hU a
    have hsm := hsmall a
    set U := acct.effVal V inp a
    set c := inp.mval V a C.toSet
    set Rv := inp.mval V a R.toSet
    set h := TK.wslotEffVal (V (inp.reader a)) E
    set hv := inp.mval V a (TK.wslotSet E)
    have hhv : hv = (V (inp.reader a)).val (TK.wslotSet E) := rfl
    rw [← hhv] at hb1 hb2
    have hR0 : 0 ≤ Rv := (V _).val_nonneg _
    have hc0 : 0 ≤ c := (V _).val_nonneg _
    have h0 : 0 ≤ h := le_trans (mul_nonneg (ypow_pos hk 84).le ((V _).val_nonneg _)) hb1
    -- the anchor's share is below `1/4 + g_gap`
    have hRa : Rv < (1 / 4 + gGap k) * U := by
      have hsh := hshR a u
      have hUu := hpos u
      have h1 : inp.mval V u R.toSet / acct.effVal V inp u < 1 / 4 := by
        rw [div_lt_iff₀ hUu]; linarith
      have h2 : Rv / U < 1 / 4 + gGap k := by
        have := (abs_lt.mp hsh).2
        linarith
      rwa [div_lt_iff₀ hUa] at h2
    have hgs : gGap k ≤ 1 / 1000 := by
      unfold gGap; exact (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have he : ypow k 996 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hhU : h ≤ U / 1000 := by nlinarith
    -- the slots of the held chart are worth at most `N^{-912}` of the account
    have e996 : ypow k 996 = ypow k 84 * ypow k 912 := ypow_add' k (by norm_num)
    have hp84 := ypow_pos hk 84
    have hhv' : hv ≤ ypow k 912 * U := by
      have h1 : ypow k 84 * hv ≤ ypow k 84 * (ypow k 912 * U) := by
        calc ypow k 84 * hv ≤ h := hb1
          _ ≤ ypow k 996 * U := hsm
          _ = ypow k 84 * (ypow k 912 * U) := by rw [e996]; ring
      exact le_of_mul_le_mul_left h1 hp84
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · linarith
    · rw [hval]; linarith
    · rw [hval]; nlinarith
  -- the reference buyer's piece
  obtain ⟨hci, hciU, hUSi, hSUi⟩ := hrow i
  obtain ⟨hcr, hcrU, hUSr, hSUr⟩ := hrow inp.r_ref
  have hUi := hpos i
  have hUr := hpos inp.r_ref
  have hcr0 : 0 < inp.mval V inp.r_ref C.toSet := by linarith
  have hy0 : 0 ≤ y := by
    have h := (V (inp.reader inp.r_ref)).val_nonneg I.toSet
    change 0 ≤ inp.mval V inp.r_ref I.toSet at h
    rw [href] at h
    exact nonneg_of_mul_nonneg_left h hcr0
  have hy1 : y ≤ 1 := by
    have h := (V (inp.reader inp.r_ref)).val_mono hIC
    change inp.mval V inp.r_ref I.toSet ≤ inp.mval V inp.r_ref C.toSet at h
    rw [href] at h
    nlinarith
  have hε : ypow k 912 ≤ 1 / 100 :=
    (ypow_anti hk (by norm_num)).trans ((ypow_one_le hk).trans (by norm_num))
  have hgap := share_gap hUi hUr hUSi hSUi hUSr hSUr hci hciU hcr0.le hcrU (hshC i inp.r_ref) hbad
    href hy0 hy1 (ypow_pos hk 912).le hε (κS_ge hk)
  -- Lemma F.2 needs `κ_S / 2`
  have hF2 := gGap_le_of hk (g := |chartShare V inp acct I i - chartShare V inp acct I inp.r_ref|)
    (by
      refine le_trans (le_of_eq ?_) hgap
      unfold κS OracleDenseFineNeutral.αN OracleDenseC2Prelim.qS
      field_simp
      ring)
  unfold OracleDenseFineNeutralPosted.MeasFails
  exact not_lt.mpr hF2

end Gap

/-! ### A failed measurement leaves a negligible reserve

The same computation, read the other way, says when the measurement can fail at all. If it fails
at an exit whose held chart is small, the reserve's share of the account is below `N^{-411}` in
every row (`reserve_tiny_of_measFails`). So the funded payments only ever run on an account that is
essentially the held chart and the anchor. -/

section Tiny

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (chartShare κS)

variable {n K k : ℕ}

/-- **The share gap bounds the misvalued row's reserve share**: with charts `S_a ∈ [U_a, (1+ε)U_a]`
and reserve shares within `g`, `κ c_i / U_i ≤ (1 + ε) (|Δ| + g + 2 ε)`, where `Δ` is the difference
of the two shares of the misvalued piece. -/
lemma share_core {ci cr Ui Ur Si Sr vi vr y κ g ε : ℝ} (hUi : 0 < Ui) (hUr : 0 < Ur)
    (hUSi : Ui ≤ Si) (hSUi : Si ≤ (1 + ε) * Ui) (hUSr : Ur ≤ Sr) (hSUr : Sr ≤ (1 + ε) * Ur)
    (hci0 : 0 ≤ ci) (hciU : ci ≤ Ui) (hcr0 : 0 ≤ cr) (hcrU : cr ≤ Ur)
    (hclose : |ci / Ui - cr / Ur| < g) (hvi : κ * ci ≤ |vi - y * ci|) (hvr : vr = y * cr)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hε0 : 0 ≤ ε) (hκ0 : 0 ≤ κ) :
    κ * (ci / Ui) ≤ (1 + ε) * (|vi / Si - vr / Sr| + g + 2 * ε) := by
  have hSi : 0 < Si := lt_of_lt_of_le hUi hUSi
  have hSr : 0 < Sr := lt_of_lt_of_le hUr hUSr
  have hsplit : vi / Si - vr / Sr = (vi - y * ci) / Si + y * (ci / Si - cr / Sr) := by
    rw [hvr]; field_simp; ring
  have hA : κ * (ci / Si) ≤ |(vi - y * ci) / Si| := by
    rw [abs_div, abs_of_pos hSi, mul_div_assoc', div_le_div_iff_of_pos_right hSi]
    exact hvi
  have hdi : |ci / Si - ci / Ui| ≤ ε := by
    rw [abs_sub_comm, abs_of_nonneg (by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left hci0 hUi hUSi)]
    rw [div_sub_div _ _ hUi.ne' hSi.ne', div_le_iff₀ (by positivity)]
    nlinarith
  have hdr : |cr / Ur - cr / Sr| ≤ ε := by
    rw [abs_of_nonneg (by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left hcr0 hUr hUSr)]
    rw [div_sub_div _ _ hUr.ne' hSr.ne', div_le_iff₀ (by positivity)]
    nlinarith
  have hB : |y * (ci / Si - cr / Sr)| ≤ g + 2 * ε := by
    rw [abs_mul, abs_of_nonneg hy0]
    have h3 : |ci / Si - cr / Sr| ≤ |ci / Si - ci / Ui| + |ci / Ui - cr / Ur| +
        |cr / Ur - cr / Sr| := by
      have e : ci / Si - cr / Sr =
          (ci / Si - ci / Ui) + (ci / Ui - cr / Ur) + (cr / Ur - cr / Sr) := by ring
      rw [e]
      have h5 := abs_add_le (ci / Si - ci / Ui + (ci / Ui - cr / Ur)) (cr / Ur - cr / Sr)
      have h6 := abs_add_le (ci / Si - ci / Ui) (ci / Ui - cr / Ur)
      linarith
    have h4 : |ci / Si - cr / Sr| ≤ g + 2 * ε := by linarith
    nlinarith [abs_nonneg (ci / Si - cr / Sr)]
  have hAB := abs_sub_abs_le_abs_add ((vi - y * ci) / Si) (y * (ci / Si - cr / Sr))
  rw [← hsplit] at hAB
  have hmain : κ * (ci / Si) ≤ |vi / Si - vr / Sr| + g + 2 * ε := by linarith
  have hratio : ci / Ui ≤ (1 + ε) * (ci / Si) := by
    rw [div_le_iff₀ hUi]
    have : (1 + ε) * (ci / Si) * Ui = ci * ((1 + ε) * Ui / Si) := by field_simp
    rw [this]
    have h1 : 1 ≤ (1 + ε) * Ui / Si := by rw [le_div_iff₀ hSi]; linarith
    nlinarith
  calc κ * (ci / Ui) ≤ κ * ((1 + ε) * (ci / Si)) := mul_le_mul_of_nonneg_left hratio hκ0
    _ = (1 + ε) * (κ * (ci / Si)) := by ring
    _ ≤ (1 + ε) * (|vi / Si - vr / Sr| + g + 2 * ε) :=
        mul_le_mul_of_nonneg_left hmain (by linarith)

/-- `N^{-500} ≤ κ_S`. -/
lemma ypow500_le_κS (hk : 1 ≤ k) : ypow k 500 ≤ κS k := by
  have hq : OracleDenseC2Prelim.qS k = ypow k 498 := by
    unfold OracleDenseC2Prelim.qS; rw [OracleDenseC2Prelim.yp_def, ypow_def]
  have e500 : ypow k 500 = ypow k 498 * ypow k 2 := ypow_add' k (by norm_num)
  have hz : (k : ℝ) ^ 2 * ypow k 2 = 1 / 1000000 := by
    rw [← ypow_def, ← mul_pow, k_mul_y hk]; norm_num
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY := ypow_pos hk 498
  have hz0 := ypow_pos hk 2
  unfold κS OracleDenseFineNeutral.αN
  rw [hq, e500]
  generalize ypow k 498 = Y at hY ⊢
  generalize ypow k 2 = z at hz hz0 ⊢
  rw [div_div, le_div_iff₀ (by positivity)]
  have hkk : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hzk : ((k : ℝ) + 1) ^ 2 * z ≤ 4 / 1000000 := by nlinarith
  have e : Y * z * (30 * ((k : ℝ) + 1) * (100 * ((k : ℝ) + 1))) =
      3000 * Y * (((k : ℝ) + 1) ^ 2 * z) := by ring
  rw [e]
  nlinarith

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **A failed measurement leaves a negligible reserve.** At an exit whose held chart `E` is worth
at most `N^{-996}` of the account, whose reserve shares agree up to `g_gap`, and where row `i`
misvalues a piece `I ⊆ C` of a reserve that every row values positively, a failed measurement means that every row values the
reserve at most `N^{-411}` of its account. -/
theorem reserve_tiny_of_measFails (hk : 1 ≤ k) {acct : EnclosedAccount k}
    (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a)
    {E : List (TK.WeightedSlot (Fin k))} {C R I : CakeSlot}
    (hE : acct.E.map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot ++ [C, R])
    (hheld : HeldOK K inp.j E)
    (hU : ∀ a, acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) E + inp.mval V a C.toSet +
      inp.mval V a R.toSet)
    (hsmall : ∀ a, TK.wslotEffVal (V (inp.reader a)) E ≤ ypow k 996 * acct.effVal V inp a)
    (hshC : ∀ a b, |inp.mval V a C.toSet / acct.effVal V inp a -
      inp.mval V b C.toSet / acct.effVal V inp b| < gGap k)
    (hIC : I.toSet ⊆ C.toSet) (hcpos : ∀ a, 0 < inp.mval V a C.toSet) {i : Fin k} {y : ℝ}
    (hbad : κS k * inp.mval V i C.toSet < |inp.mval V i I.toSet - y * inp.mval V i C.toSet|)
    (href : inp.mval V inp.r_ref I.toSet = y * inp.mval V inp.r_ref C.toSet)
    (hfail : OracleDenseFineNeutralPosted.MeasFails V inp acct I i) :
    ∀ a, inp.mval V a C.toSet ≤ ypow k 411 * acct.effVal V inp a := by
  have hpwE : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    have hpw := hacct.cover.rest_pw
    rw [hE] at hpw
    exact (List.pairwise_append.mp hpw).1
  have hres_hi : ∀ e ∈ E, TK.wslotResidual e ≤ 1 :=
    fun e he => OracleDenseProp334.residual_le_one (hheld.refund_nonneg e he)
  have hres_lo : ∀ e ∈ E, ypow k 84 ≤ TK.wslotResidual e := fun e he => by
    rw [← floor_eq]; exact hheld.residual_floor e he
  -- every row's chart is within `N^{-912}` of its account
  have hrow : ∀ a, inp.mval V a C.toSet ≤ acct.effVal V inp a ∧
      acct.effVal V inp a ≤ inp.mval V a (TK.wslotSet acct.E) ∧
      inp.mval V a (TK.wslotSet acct.E) ≤ (1 + ypow k 912) * acct.effVal V inp a := by
    intro a
    obtain ⟨hb1, hb2⟩ := TK.wslotEffVal_bounds (V (inp.reader a)) hpwE hres_lo hres_hi
    have hval := chart_val hacct hE a
    have hUeq := hU a
    have hsm := hsmall a
    set U := acct.effVal V inp a
    set c := inp.mval V a C.toSet
    set Rv := inp.mval V a R.toSet
    set h := TK.wslotEffVal (V (inp.reader a)) E
    set hv := inp.mval V a (TK.wslotSet E)
    have hhv : hv = (V (inp.reader a)).val (TK.wslotSet E) := rfl
    rw [← hhv] at hb1 hb2
    have hR0 : 0 ≤ Rv := (V _).val_nonneg _
    have h0 : 0 ≤ h := le_trans (mul_nonneg (ypow_pos hk 84).le ((V _).val_nonneg _)) hb1
    have e996 : ypow k 996 = ypow k 84 * ypow k 912 := ypow_add' k (by norm_num)
    have hp84 := ypow_pos hk 84
    have hhv' : hv ≤ ypow k 912 * U := by
      have h1 : ypow k 84 * hv ≤ ypow k 84 * (ypow k 912 * U) := by
        calc ypow k 84 * hv ≤ h := hb1
          _ ≤ ypow k 996 * U := hsm
          _ = ypow k 84 * (ypow k 912 * U) := by rw [e996]; ring
      exact le_of_mul_le_mul_left h1 hp84
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · rw [hval]; linarith
    · rw [hval]; nlinarith
  obtain ⟨hciU, hUSi, hSUi⟩ := hrow i
  obtain ⟨hcrU, hUSr, hSUr⟩ := hrow inp.r_ref
  have hUi := hpos i
  have hUr := hpos inp.r_ref
  have hci0 : 0 ≤ inp.mval V i C.toSet := (V _).val_nonneg _
  have hcr := hcpos inp.r_ref
  have hκ0 : 0 ≤ κS k := le_trans (ypow_pos hk 500).le (ypow500_le_κS hk)
  have hy0 : 0 ≤ y := by
    have h := (V (inp.reader inp.r_ref)).val_nonneg I.toSet
    change 0 ≤ inp.mval V inp.r_ref I.toSet at h
    rw [href] at h
    exact nonneg_of_mul_nonneg_left h hcr
  have hy1 : y ≤ 1 := by
    have h := (V (inp.reader inp.r_ref)).val_mono hIC
    change inp.mval V inp.r_ref I.toSet ≤ inp.mval V inp.r_ref C.toSet at h
    rw [href] at h
    nlinarith
  have hcore := share_core hUi hUr hUSi hSUi hUSr hSUr hci0 hciU hcr.le hcrU (hshC i inp.r_ref)
    hbad.le href hy0 hy1 (ypow_pos hk 912).le hκ0
  -- the failed measurement bounds the share gap
  have hΔ : |chartShare V inp acct I i - chartShare V inp acct I inp.r_ref| <
      2 * ypow k 18916 := by
    have h := hfail
    unfold OracleDenseFineNeutralPosted.MeasFails at h
    have e : gGap k = ypow k 84 * ypow k 18916 := by unfold gGap; exact ypow_add' k (by norm_num)
    rw [e] at h
    have hp := ypow_pos hk 84
    nlinarith [abs_nonneg (chartShare V inp acct I i - chartShare V inp acct I inp.r_ref)]
  have hΔ' : |inp.mval V i I.toSet / inp.mval V i (TK.wslotSet acct.E) -
      inp.mval V inp.r_ref I.toSet / inp.mval V inp.r_ref (TK.wslotSet acct.E)| <
      2 * ypow k 18916 := hΔ
  have he1 : ypow k 912 ≤ 1 := ypow_le_one hk 912
  have h189 : ypow k 18916 ≤ ypow k 912 := ypow_anti hk (by norm_num)
  have hg : gGap k ≤ ypow k 912 := by unfold gGap; exact ypow_anti hk (by norm_num)
  have e912 : ypow k 912 = ypow k 500 * ypow k 412 := ypow_add' k (by norm_num)
  have hκ := ypow500_le_κS hk
  have h411 : ypow k 412 ≤ ypow k 411 / 1000 := ypow_succ_le hk 411
  have hp500 := ypow_pos hk 500
  have hp412 := ypow_pos hk 412
  -- row `i`'s reserve share is at most `10 N^{-412}`
  have hshare_i : inp.mval V i C.toSet / acct.effVal V inp i ≤ 10 * ypow k 412 := by
    set ρ := inp.mval V i C.toSet / acct.effVal V inp i with hρ
    have hρ0 : 0 ≤ ρ := div_nonneg hci0 hUi.le
    set D := |inp.mval V i I.toSet / inp.mval V i (TK.wslotSet acct.E) -
      inp.mval V inp.r_ref I.toSet / inp.mval V inp.r_ref (TK.wslotSet acct.E)|
    have hg0 : 0 ≤ gGap k := by unfold gGap; exact (ypow_pos hk _).le
    generalize ypow k 18916 = t at hΔ' h189
    generalize gGap k = g at hg hcore hg0
    generalize κS k = κ at hκ hcore hκ0
    generalize ypow k 912 = e at he1 h189 hg e912 hcore
    generalize ypow k 500 = p at e912 hκ hp500
    generalize ypow k 412 = w at e912 hp412 ⊢
    subst e912
    have h1 : (1 + p * w) * (D + g + 2 * (p * w)) ≤ 2 * (5 * (p * w)) := by
      have hD0 : 0 ≤ D := abs_nonneg _
      nlinarith
    have h2 : p * ρ ≤ κ * ρ := mul_le_mul_of_nonneg_right hκ hρ0
    have h3 : p * ρ ≤ p * (10 * w) := by nlinarith
    exact le_of_mul_le_mul_left h3 hp500
  intro a
  have hUa := hpos a
  have hsh := hshC a i
  have h1 : inp.mval V a C.toSet / acct.effVal V inp a ≤ ypow k 411 := by
    have := (abs_lt.mp hsh).2
    have hgw : gGap k ≤ ypow k 412 := by unfold gGap; exact ypow_anti hk (by norm_num)
    linarith
  rwa [div_le_iff₀ hUa] at h1

end Tiny

/-! ## Part 4: The hand-off of a failed packet test

After a failed packet test, both layouts keep the whole reserve `C_0`. The hand-off runs the probe
and Section F.5 on the ready state itself (`runProbeAndF5` on `r.v2.st` and `r.v2.ext`), so the
probe's hypotheses are the audit's facts (`missRunHyp`). Every exit after close shares on a small
held chart then holds an account whose chart is the held chart, `C_0` and the anchor, and the
failed packet `I_s ⊆ C_0` is a slot of it. So every exit first measures `I_s` (`missCb`). At the
calibrated exit the measurement always succeeds (Part 3). At the two funded exits of Lemma D.1 and
Proposition 3.3.4 it succeeds unless the reserve is negligible next to the anchor, and only then do
the funded payments run (`FundedExits`). -/

section MissHandOff

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid measAcct chartShare κS)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)

variable {n K k : ℕ}

/-- **The funded payments** of Lemma D.1 (a funded compression error) and Proposition 3.3.4 (a
funded transfer demand), which run when the measurement on the failed packet fails. -/
structure FundedExits (n K k : ℕ) where
  runFit : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  runExch : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)

/-- The measurement of the failed packet `I_s` of row `i` in the account of an exit. Row `i`'s
value of `I_s` and the reference buyer's value `y_s c_ref` are recorded by the packet stage. -/
noncomputable def missMeas (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) (D : SmallEData k)
    (fb : RWTree n (EnclosedLevelOutcome k)) : RWTree n (EnclosedLevelOutcome k) :=
  measExit inp (pk.I s) i (pk.vals i s)
    (OracleDenseFineNeutral.yR r s * OracleDenseFineNeutral.cR r inp.r_ref) D.acct fb

/-- **The exits of a failed packet test**: every exit measures the failed packet, and the funded
exits fall back to the funded payments. The precision mode is `t = N^{-83}`, `e_* = N^{-996}`, and
there are no auxiliary or extra demands. -/
noncomputable def missCb (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) (fx : FundedExits n K k) : ProbeCallbacks n K k where
  mode_t := ypow k 83
  mode_eStar := ypow k 996
  aux_p := fun _ => 0
  extraD := fun _ => 0
  extraLay := fun _ => 0
  defaultDst := 0
  runAux := fun D _ => missMeas inp r pk i s D (.pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref))
  runFit := fun D u => missMeas inp r pk i s D (fx.runFit D u)
  runExch := fun D u => missMeas inp r pk i s D (fx.runExch D u)
  runCal := fun D => missMeas inp r pk i s D (.pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref))

/-- **The hand-off of a failed packet test**: the probe and Section F.5 on the ready state, with the
exits `missCb`. -/
noncomputable def missHandOff (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) (fx : FundedExits n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  runProbeAndF5 inp r.v2 r.v2.st r.v2.ext steps recut (missCb inp r pk i s fx)

/-- **What the funded payments must do**: when the anchor funds the attaining row's compression
error (Lemma D.1) or transfer demand (Proposition 3.3.4) and the measurement on the failed packet
fails, return an outcome with `AuditPost` within `(3/64)` of the level budget. They may use that
every row then values the reserve `C_0` at most `N^{-411}` of its account
(`reserve_tiny_of_measFails`). -/
structure FundedExits.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (fx : FundedExits n K k) : Prop where
  fit_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut
      (missCb inp r pk i s fx) res u D →
    PFunded V inp r.v2.st (missCb inp r pk i s fx) res u D →
    r.v2.st.bErr u = demP r.v2.st res (missCb inp r pk i s fx) u →
    MeasFails V inp D.acct (pk.I s) i →
    (∀ a, inp.mval V a r.v2.lay.S.C0.toSet ≤ ypow k 411 * D.acct.effVal V inp a) →
    SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (fx.runFit D u)
  exch_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut
      (missCb inp r pk i s fx) res u D →
    PFunded V inp r.v2.st (missCb inp r pk i s fx) res u D →
    r.v2.st.bErr u ≠ demP r.v2.st res (missCb inp r pk i s fx) u →
    DtOf res (missCb inp r pk i s fx).extraD u = demP r.v2.st res (missCb inp r pk i s fx) u →
    MeasFails V inp D.acct (pk.I s) i →
    (∀ a, inp.mval V a r.v2.lay.S.C0.toSet ≤ ypow k 411 * D.acct.effVal V inp a) →
    SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (fx.runExch D u)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The probe's hypotheses on the ready state.** The audit's facts on the recut grants of both
layouts give `RunHyp` for the ready state itself: the matched title carries no debit, and the
intact grants satisfy the extended invariant (`frag2_restore_ready` with no extra pieces). -/
theorem missRunHyp (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) {recut : Fin 2 → Fin k → List CakeSlot}
    (hrec : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
      KeepFails V inp r.v2.st a (steps a) (recut a)) :
    RunHyp C_w j₀ V inp blk r.v2 r.v2.st r.v2.ext steps recut := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hst := hr.v2.st_valid
  refine ⟨hCw, hinp, hdense, hr.v2, samePhys_self hr.v2, hst, hr.v2.ext_valid,
    fun a i => ⟨r.v2.full.M i, OracleDenseSmallEPay.full_M_edge hr.v2 i, hr.v2.matched_free a i⟩,
    hch, fun a => (hrec a).1, fun a => (hrec a).2.1, fun a => ?_, fun a => (hrec a).2.2,
    hr.coarse, hB, hc⟩
  have hok := (hrec a).1
  have hpw := recut_grantsPW hst (hch.record a) hok
  have hfrag := OracleDenseFinePrelim.frag2_restore_ready hinp hdense hB hc hr a
    (OracleDenseFinePrelim.recutCtx_of_audit hr hch a hok) hk (exShape_nil hk (stockOrder k)) hpw
  have e : (fun l => (r.v2.st.layout a).placed l ++ (recut a l ++ ([] : List CakeSlot))) =
      intactGrants r.v2.st a (recut a) := by
    funext l; simp [intactGrants]
  rw [e] at hfrag
  exact hfrag

/-! ### What an exit of the hand-off holds -/

variable {r : FinePrelimReady n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {cb : ProbeCallbacks n K k} {res : RecutProbeRes k}
  {u : Fin k}

/-- In the neutral regime both layouts keep the reserve `C_0`. -/
lemma layReserve_fine (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (a : Fin 2) :
    layReserve r.v2.st a = some r.v2.lay.S.C0 := by
  unfold layReserve
  rw [hr.v2.reserve_eq a, ite_eq_right (by rw [hfine]; decide)]
  rfl

/-- **The account of an exit**: the retained account of the audit data, with the held chart, the
reserve `C_0` and the anchor. -/
lemma exit_shape (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut cb res u D) :
    D.C = some r.v2.lay.S.C0 ∧
    D.acct.E.map TK.WeightedSlot.slot = D.d.E.map TK.WeightedSlot.slot ++ [r.v2.lay.S.C0, D.R] ∧
    (∀ a, D.acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) D.d.E +
      inp.mval V a r.v2.lay.S.C0.toSet + inp.mval V a D.R.toSet) ∧
    D.d.E = recHeld (steps (chooseDst cb res (demP r.v2.st res cb) u)) := by
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, -⟩ := hctx.extra
  obtain ⟨hk, hP, sR, sS, hd⟩ := hctx.data
  have hdC : D.d.C = some r.v2.lay.S.C0 := by
    rw [hd]; exact layReserve_fine hr hfine _
  have hDC : D.C = some r.v2.lay.S.C0 := hC.trans hdC
  refine ⟨hDC, ?_, fun a => ?_, by rw [hd]; rfl⟩
  · rw [hctx.sem.1, hheld, hDC]
    simp [map_slot_zeroStat, map_slot_plain]
  · rw [hacct, D.d.effVal_retAcct G' xR 0 0 0 a, hdC, ← hRR]
    simp [optSet, TK.slotListSet_singleton]

/-- The held slots of an exit's account: at most `divSlotCap K (j + 1) + 5`. -/
lemma exit_len (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut cb res u D) :
    D.acct.E.length ≤ divSlotCap K (inp.j + 1) + 5 := by
  obtain ⟨-, hE, -, hdE⟩ := exit_shape hr hfine hctx
  have h := congrArg List.length hE
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
  have h2 := hctx.ctx.recHeld_len hElen (chooseDst cb res (demP r.v2.st res cb) u)
  rw [← hdE] at h2
  omega

/-- **The grants of an exit's account satisfy the extended invariant**: they are the rebalanced
grants of the retained layout (as for a division of the retained account in
`f5FragOK_of_samePhys`). -/
theorem exit_frag (hr : r.Valid j₀ V inp) (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps)
    (hrok : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut cb res u D) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk D.acct.grants := by
  have hc := hctx.ctx
  have hinp := hc.inp_valid
  have hpw : GrantsPW D.acct.grants :=
    GrantsPW.ofSetCover (SetCover.ofSlotCover hctx.sem.2.1.cover)
  obtain ⟨G', xR, hpart, hacct, -, -, -, -⟩ := hctx.extra
  obtain ⟨hk, hP, sR, sS, hd⟩ := hctx.data
  obtain ⟨d, acct, held, C, R, cV, RV⟩ := D
  dsimp only at hpart hacct hd hpw ⊢
  subst hd
  subst hacct
  set dst := chooseDst cb res (demP r.v2.st res cb) u
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hX := OracleDenseF5Recut.sum_Xret_le hr.v2 dst
    (fun t => G' ((shellTitle (depot₀ inp)).symm t)) (r.v2.st.anchorHost.suffixAt xR)
  exact frag_of_decomp_b hc dst (hch.shrink dst) (hr.coarse dst) blk (hch.frag dst)
    (hrok dst).2.2 hB hcontig hk (OracleDenseF5Recut.rebal_part hr.v2 hpart) ∅ (by simp)
    (fun l => OracleDenseF5Recut.Xret inp r.v2 dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.v2.st.anchorHost.suffixAt xR) l) (by omega) hpw
    (fun l => OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := cV) (dem := demP r.v2.st res cb) hinp hr.v2 G' xR l)

end MissHandOff

/-! ### The exits of the hand-off are valid -/

section MissSpec

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid measAcct chartShare κS)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
  {r : FinePrelimReady n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {cb : ProbeCallbacks n K k} {res : RecutProbeRes k}
  {u : Fin k} {pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground} {i : Fin k}
  {s : Fin r.v2.lay.S.numForeground}

/-- `12 A_{j-1}` fits `(1/64)` of the level budget for `C_w ≥ 768`. -/
lemma twelveA_le (hCw : 768 ≤ C_w) (hinp : inp.Valid j₀ V) :
    12 * GlobalComplexity.budgetA K (inp.j - 1) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  rw [levelWorkBudget_eq_budgetA]
  have hA := one_le_A hinp
  have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have : (768 : ℝ) ≤ C_w * 128 ^ (inp.j - 1) := by nlinarith
  nlinarith

/-- **The measurement in an exit asks at most `(1/64)` of the level budget**: the account holds at
most `divSlotCap K (j + 1) + 5 ≤ m + 5 ≤ 6 k` slots, and we read two rows. -/
lemma meas_cost (hCw : 768 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut cb res u D) :
    2 * (D.acct.E.length : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have h1 := exit_len hr hfine hElen hctx
  have h2 := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have h3 : GlobalComplexity.stockM K inp.j ≤ k := hr.v2.P_m ▸ hr.v2.P_m_le.2
  have h4 : D.acct.E.length ≤ 6 * k := by omega
  have h5 : (D.acct.E.length : ℝ) ≤ 6 * k := by exact_mod_cast h4
  have hkA := k_le_A hinp
  have := twelveA_le hCw hinp
  nlinarith

/-- `3 (D + 5) ≤ divSlotCap K j` for the child's cap `D = divSlotCap K (j + 1)`. -/
lemma three_len_le (hdense : inp.j ≤ GlobalComplexity.levelsH K) {L : ℕ}
    (hL : L ≤ divSlotCap K (inp.j + 1) + 5) : 3 * L ≤ divSlotCap K inp.j := by
  have hH : inp.j ≤ H_levels K := hdense
  rw [divSlotCap_step hH]
  have := hundred_le_divSlotCap K (inp.j + 1)
  omega

/-- The failed packet lies in the reserve. -/
lemma pk_sub_C0 (hmiss : PkMiss.Valid V inp r pk i s) :
    (pk.I s).toSet ⊆ r.v2.lay.S.C0.toSet := by
  rw [← hmiss.cut.union]
  exact Set.subset_iUnion_of_subset s.castSucc (by simp [OracleDenseFineNeutral.pkSlots])

/-- **The measurement of the failed packet in an exit** has the guarantee of the audit within
`(4/64)` of the level budget, when its fallback has it within `(3/64)` after a failed
measurement. -/
theorem missMeas_spec (hCw : 768 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hmiss : PkMiss.Valid V inp r pk i s) (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps)
    (hrok : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a))
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut cb res u D)
    {fb : RWTree n (EnclosedLevelOutcome k)}
    (hfb : MeasFails V inp D.acct (pk.I s) i →
      SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) fb) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (missMeas inp r pk i s D fb) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  obtain ⟨hDC, hE, -, -⟩ := exit_shape hr hfine hctx
  have hacct := hctx.sem.2.1
  have hpos := hctx.sem.2.2.1
  have hI : (pk.I s).toSet ⊆ TK.wslotSet D.acct.E := by
    unfold TK.wslotSet
    rw [hE, TK.slotListSet_append, TK.slotListSet_cons]
    exact (pk_sub_C0 hmiss).trans (Set.subset_union_of_subset_right Set.subset_union_left _)
  have hvref : inp.mval V inp.r_ref (pk.I s).toSet =
      OracleDenseFineNeutral.yR r s * OracleDenseFineNeutral.cR r inp.r_ref := by
    rw [OracleDenseC2Prelim.ref_mval hinp]; exact hmiss.cut.ref_I s
  have hlen := three_len_le hdense (exit_len hr hfine hch.Elen hctx)
  have hcost := meas_cost hCw hinp hdense hr hfine hch.Elen hctx
  unfold missMeas
  refine (measExit_spec hk hacct hpos hI (hmiss.cut.vals i s).symm hvref
    (exit_frag hr hch hrok hB hc hctx) hlen (by positivity) hfb).mono fun out q ⟨hq, hpost⟩ =>
      ⟨by linarith, hpost⟩

/-- `N^{-996} ≤ 1/8`. -/
lemma ypow996_le (hk : 1 ≤ k) : ypow k 996 ≤ 1 / 8 :=
  (ypow_anti hk (by norm_num)).trans ((ypow_one_le hk).trans (by norm_num))

/-- **The facts of the reserve at an exit of the hand-off**: the account holds the held chart, the
reserve `C_0` and the anchor, the chart is worth at most `N^{-996}` of the account, the shares of
the reserve and of the anchor agree, every row values `C_0` positively, and row `i` misvalues the
failed packet `I_s ⊆ C_0` against the reference buyer. -/
structure MissFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) (D : SmallEData k) : Prop where
  acct : D.acct.Valid V inp
  pos : ∀ a, 0 < D.acct.effVal V inp a
  E : D.acct.E.map TK.WeightedSlot.slot = D.d.E.map TK.WeightedSlot.slot ++ [r.v2.lay.S.C0, D.R]
  held : HeldOK K inp.j D.d.E
  U : ∀ a, D.acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) D.d.E +
    inp.mval V a r.v2.lay.S.C0.toSet + inp.mval V a D.R.toSet
  small : ∀ a, TK.wslotEffVal (V (inp.reader a)) D.d.E ≤ ypow k 996 * D.acct.effVal V inp a
  shC : ∀ a b, ¬ gGap k ≤ |inp.mval V a r.v2.lay.S.C0.toSet / D.acct.effVal V inp a -
    inp.mval V b r.v2.lay.S.C0.toSet / D.acct.effVal V inp b|
  shR : ∀ a b, ¬ gGap k ≤ |inp.mval V a D.R.toSet / D.acct.effVal V inp a -
    inp.mval V b D.R.toSet / D.acct.effVal V inp b|
  cpos : ∀ a, 0 < inp.mval V a r.v2.lay.S.C0.toSet
  bad : κS k * inp.mval V i r.v2.lay.S.C0.toSet <
    |inp.mval V i (pk.I s).toSet -
      OracleDenseFineNeutral.yR r s * inp.mval V i r.v2.lay.S.C0.toSet|
  ref : inp.mval V inp.r_ref (pk.I s).toSet =
    OracleDenseFineNeutral.yR r s * inp.mval V inp.r_ref r.v2.lay.S.C0.toSet

/-- Every exit of the hand-off of a failed packet test has `MissFacts`. -/
theorem missFacts_of_ctx (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hreg : OracleDenseFineNeutral.RegimeR inp r) (hmiss : PkMiss.Valid V inp r pk i s)
    {fx : FundedExits n K k} {D : SmallEData k}
    (hctx : PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut (missCb inp r pk i s fx)
      res u D) :
    MissFacts V inp r pk i s D := by
  obtain ⟨hDC, hE, hU, -⟩ := exit_shape hr hreg.1 hctx
  have hsem := hctx.sem
  have hoptC : optSet D.C = r.v2.lay.S.C0.toSet := by
    rw [hDC]; simp [optSet, TK.slotListSet_singleton]
  have hcR : ∀ a, OracleDenseFineNeutral.cR r a = inp.mval V a r.v2.lay.S.C0.toSet :=
    fun a => OracleDenseFineNeutral.cR_eq hinp hr a
  refine ⟨hsem.2.1, hsem.2.2.1, hE, hctx.hyp.held, hU, hctx.smallE, fun a b => ?_,
    fun a b => not_le.mpr (hsem.2.2.2 a b).2.2, fun a => ?_, ?_, ?_⟩
  · have := (hsem.2.2.2 a b).2.1
    rw [hoptC] at this
    exact not_le.mpr this
  · rw [← hcR]; exact OracleDenseFineNeutral.cR_pos hinp hr hreg.2.2.1 a
  · have h := hmiss.bad
    rw [hcR i, hmiss.cut.vals i s] at h
    exact h
  · rw [← hcR, OracleDenseC2Prelim.ref_mval hinp]; exact hmiss.cut.ref_I s

/-- **The exits of a failed packet test are valid**, with the anchor's reading at the calibrated
exit. The auxiliary exit never runs, since there is no auxiliary demand. The calibrated exit's
measurement always succeeds (`not_measFails_of_cal`). The funded exits measure, and fall back to
the funded payments only after a failed measurement, which leaves a negligible reserve
(`reserve_tiny_of_measFails`). -/
theorem missCb_valid (hCw : 768 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : OracleDenseFineNeutral.RegimeR inp r)
    (hmiss : PkMiss.Valid V inp r pk i s) (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps)
    (hrok : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a)) {fx : FundedExits n K k}
    (hfx : fx.Valid C_w j₀ V inp blk r pk i s steps recut) :
    CbValidA C_w j₀ V inp blk r.v2 r.v2.st r.v2.ext steps recut (missCb inp r pk i s fx) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfine := hreg.1
  have hfit : ∀ a, KtaxF k * (0 : ℝ) ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    rw [mul_zero]
    exact div_nonneg (mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le) (by positivity)
  have htiny : ∀ {res u} {D : SmallEData k},
      PSmallECtx C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut (missCb inp r pk i s fx) res u D →
      MeasFails V inp D.acct (pk.I s) i →
      ∀ a, inp.mval V a r.v2.lay.S.C0.toSet ≤ ypow k 411 * D.acct.effVal V inp a := by
    intro res u D hctx hf
    have F := missFacts_of_ctx hinp hr hreg hmiss hctx
    exact reserve_tiny_of_measFails hk F.acct F.pos F.E F.held F.U F.small
      (fun a b => not_le.mp (F.shC a b)) (pk_sub_C0 hmiss) F.cpos F.bad F.ref hf
  refine ⟨le_rfl, le_rfl, ypow996_le hk, fun _ => le_rfl, hfit, fun _ => le_rfl, hfit,
    ?_, ?_, ?_, ?_⟩
  · -- no auxiliary demand is funded
    intro res u D _ hfund hAux
    exfalso
    have h1 := hfund.1
    have h2 : (0 : ℝ) = demP r.v2.st res (missCb inp r pk i s fx) u := hAux
    linarith
  · intro res u D hctx hfund _ hFit
    exact missMeas_spec hCw hinp hdense hB hc hr hfine hmiss hch hrok hctx
      fun hf => hfx.fit_spec res u D hctx hfund hFit hf (htiny hctx hf)
  · intro res u D hctx hfund _ hFit hDt
    exact missMeas_spec hCw hinp hdense hB hc hr hfine hmiss hch hrok hctx
      fun hf => hfx.exch_spec res u D hctx hfund hFit hDt hf (htiny hctx hf)
  · -- the calibrated exit: the measurement succeeds
    intro res u D hctx _ hcal
    refine missMeas_spec hCw hinp hdense hB hc hr hfine hmiss hch hrok hctx fun hf => ?_
    exfalso
    have F := missFacts_of_ctx hinp hr hreg hmiss hctx
    obtain ⟨hDC, -, -, -⟩ := exit_shape hr hfine hctx
    have hoptC : optSet D.C = r.v2.lay.S.C0.toSet := by
      rw [hDC]; simp [optSet, TK.slotListSet_singleton]
    have hsum : ∀ a, D.d.sRec a + D.cV a + D.RV a = D.acct.effVal V inp a := by
      intro a
      rw [hctx.hyp.sRec a, hctx.cV_eq a, hctx.RV_eq a, hoptC, F.U a]
    have hRu : inp.mval V u D.R.toSet < 1 / 4 * D.acct.effVal V inp u := by
      have h1 := hcal
      rw [hsum u, hctx.RV_eq u] at h1
      have h2 : min (1 / 4 : ℝ) ((missCb inp r pk i s fx).mode_t / 4) ≤ 1 / 4 := min_le_left _ _
      have h3 := (F.pos u).le
      have h4 : min (1 / 4 : ℝ) ((missCb inp r pk i s fx).mode_t / 4) * D.acct.effVal V inp u ≤
          1 / 4 * D.acct.effVal V inp u := mul_le_mul_of_nonneg_right h2 h3
      exact lt_of_lt_of_le h1 h4
    exact not_measFails_of_cal hk F.acct F.pos F.E F.held F.U F.small hRu
      (fun a b => not_le.mp (F.shC a b)) (fun a b => not_le.mp (F.shR a b))
      (pk_sub_C0 hmiss) F.bad F.ref hf

/-- **The hand-off of a failed packet test meets its guarantee**: within `(16/64)` of the level
budget, every outcome is verified, satisfies the extended fragmentation invariant at level `j`, and
holds at most `divSlotCap K j` slots if it is an account, given the audit's facts on the recut
grants of both layouts and the funded payments. -/
theorem missHandOff_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : OracleDenseFineNeutral.RegimeR inp r)
    (hmiss : PkMiss.Valid V inp r pk i s) (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps)
    (hrec : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
      KeepFails V inp r.v2.st a (steps a) (recut a))
    {fx : FundedExits n K k} (hfx : fx.Valid C_w j₀ V inp blk r pk i s steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (missHandOff inp r pk i s fx steps recut) := by
  have h768 : (768 : ℝ) ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) h768
  exact runProbeAndF5_specA hCw (missRunHyp hCw0 hinp hdense hB hc hr hch hrec)
    (missCb_valid h768 hinp hdense hB hc hr hreg hmiss hch (fun a => (hrec a).1) hfx)

end MissSpec

/-! ## Part 5: The neutral dense level with the hand-off of a failed packet test

`OracleDenseFineNeutralComplete.runNeutralLevel` runs the neutral stage, the arm test, both layouts
and the audit, and hands the recut grants of every ready outcome to a hand-off `H o`. Its
specification gives the hand-off `(10/64)` of the level budget, while the probe and Section F.5 ask
for `(16/64)`. The audit's stages on the recut grants ask only `45000 A_{j-1}`, which is at most
`(1/64)` of the level budget for `C_w ≥ C_w_f5_probe`. So with the probe's constant there is room:
the stage takes `31/64`, the layouts `1/64` and the tail readings, the audit's stages `1/64`, and
the hand-off `16/64`. We restate the audit and the two layouts with a hand-off of any budget `b`
(`runDenseF1CompleteV2_specB`, `afterReady_specB`), and prove that the level with the hand-off of
Part 4 at a failed packet test meets `MasterPost` (`runPostedLevel_spec`). -/

section Level

open OracleDenseLoop OracleDenseMaster OracleDenseCompCalExit OracleDenseF1Complete
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PayOutcome runDenseFineNeutralPay
  runDenseFineNeutralPay_spec PkMiss.Valid)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)

variable {n K k : ℕ}

/-- **What we ask of a hand-off within `b` of the level budget** (`HandOffSpec` with `b` in place of
`10/64`). -/
def HandOffSpecB (b C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (ho : PrelimHandOff n K k)
    (steps : Fin 2 → List (ChildStep n K k)) : Prop :=
  ∀ recut : Fin 2 → Fin k → List CakeSlot, (∀ a, RecutOK V ho.st blk a (steps a) (recut a) ∧
      NoLift V inp (steps a) ∧ KeepFails V inp ho.st a (steps a) (recut a)) →
    SpecDep V (fun out q => (q : ℝ) ≤ b * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (ho.handoff recut)

/-- **The hand-offs of the level**: the probe and Section F.5 with the measuring exits after a
failed packet test (Part 4), and `H o` for every other outcome. -/
noncomputable def postedH (inp : EnclosedLevelInput n K k) (fx : FundedExits n K k)
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) →
      (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k)) :
    PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k)
  | .miss r pk i s => missHandOff inp r pk i s fx
  | o => H o

/-- **The neutral dense level** with the hand-off of Part 4 at a failed packet test. -/
noncomputable def runPostedLevel {β : Type} [DecidableEq β] (fx : FundedExits n K k)
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) →
      (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  runNeutralLevel (postedH inp fx H) rec blk inp

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- `45000 A_{j-1}` fits `(1/64)` of the level budget for `C_w ≥ C_w_f5_probe`. -/
lemma core_fits_probe (hCw : C_w_f5_probe ≤ C_w) (K j : ℕ) :
    45000 * GlobalComplexity.budgetA K (j - 1) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K j := by
  rw [levelWorkBudget_eq_budgetA]
  have hA := budgetA_nonneg' K (j - 1)
  have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
  unfold C_w_f5_probe at hCw
  have : (2880000 : ℝ) ≤ C_w * (128 : ℝ) ^ (j - 1) := by nlinarith
  nlinarith

/-- **The audit of a stopped pair with a hand-off of budget `b`**: within `(1/64 + b)` of the level
budget for `C_w ≥ C_w_f5_probe` (`runDenseF1CompleteV2_spec` with `HandOffSpecB`). -/
theorem runDenseF1CompleteV2_specB {b : ℝ} (hb : 0 ≤ b) (hCw : C_w_f5_probe ≤ C_w)
    (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (first : Fin 2)
    (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps)
    (hhand : HandOffSpecB b C_w V inp blk (readyHandOff r first handoff) steps) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 64 + b) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
      (runDenseF1Complete inp (readyHandOff r first handoff) blk steps) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hfit := core_fits_probe hCw K inp.j
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runDenseF1Complete
  refine (runDenseF1CoreV2_spec hCw0 hinp hdense hB hc hr first handoff hch).bind
    fun o m₁ ⟨hm₁, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast
    nlinarith
  · refine (hhand recut ho).mono fun out m₂ ⟨hm₂, hpost⟩ => ⟨?_, hpost⟩
    push_cast
    nlinarith

/-- **The two layouts and the audit of a ready hand-off with a hand-off of budget `b`** ask at most
`(2/64 + b) levelWorkBudget C_w K j + 2 · 128^3` queries (`afterReady_spec` with `HandOffSpecB`). -/
theorem afterReady_specB {b : ℝ} (hb0 : 0 ≤ b) (hCf : C_w_f5_probe ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (blk : Fin k → β) {b' : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b')
    (hb : b' ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b' + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (ho : (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k))
    (hho : ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
      HandOffSpecB b C_w V inp blk (readyHandOff r 0 (ho steps)) steps) :
    SpecDep V (fun out q => (q : ℝ) ≤ (2 / 64 + b) * levelWorkBudget C_w K inp.j + 2 * 128 ^ 3 ∧
      AuditPost C_w V inp blk out) (afterReady rec blk inp r ho) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL1 := levelWorkBudget_nonneg hCw0 K (inp.j + 1)
  have hsplit := levelWorkBudget_split C_w K hj1
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hst := hr.v2.st_valid
  have hchild : ∀ a : Fin 2, ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 →
      c.Valid j₀ V → LoopI K c →
      SpecDep V (fun out q => out.Valid C_w V c q ∧ ChildP K inp.j (childBlkR inp r blk a) c out)
        (rec (childBlkR inp r blk a) c) := by
    intro a c hcj hcv hI
    have hcard := card_image_refineBlk_le_pow hinp.K_cutoff hinp.k_le (hcls a).1 inp.G blk hBb
    refine (hrec _ c hcj hcv hI.1 hI.2 hcard).mono fun out q ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩
    · rw [hcj] at h2; exact h2
    · intro acct kind h
      have := h3 acct kind h
      rwa [hcj] at this
  have hloop : ∀ a : Fin 2, SpecDep V (fun L m =>
      ((LayoutRecord.Valid C_w j₀ V inp (r.v2.st.layout a).child L ∧
        (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
        ∀ s ∈ L, ChildP K inp.j (childBlkR inp r blk a) s.input s.out) ∧
      ∀ s ∈ L, (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
      (runOneLayoutLoop (rec (childBlkR inp r blk a)) inp (r.v2.st.layout a).child) :=
    fun a => runOneLayoutLoop_shrink _ (hst.child_frame a).2.2.2
      (runOneLayoutLoop_spec_inv hCw0 _ hinp hdense (LoopI K)
        (ChildP K inp.j (childBlkR inp r blk a)) loopI_next (hchild a)
        (loopInv_start hinp hst a) (hcls a))
  unfold afterReady
  refine (hloop 0).bind ?_
  rintro L₀ m₂ ⟨⟨⟨hL₀, hm₂⟩, hP₀⟩, hS₀⟩
  refine (hloop 1).bind ?_
  rintro L₁ m₃ ⟨⟨⟨hL₁, hm₃⟩, hP₁⟩, hS₁⟩
  have hch : ChildrenOK C_w j₀ V inp blk r.v2.st (pairSteps L₀ L₁) :=
    { record := forall_pairSteps (Q := fun a L => LayoutRecord.Valid C_w j₀ V inp
        (r.v2.st.layout a).child L) hL₀ hL₁
      frag := forall_pairSteps (Q := fun a L => ∀ t ∈ L, DenseOutFrag2 K (inp.j + 1)
        t.input.G t.input.reader (refineBlk inp.G (r.v2.st.layout a).child.reader blk) t.out)
        (fun t ht => (hP₀ t ht).1) (fun t ht => (hP₁ t ht).1)
      Elen := forall_pairSteps (Q := fun a L => ∀ t ∈ L, ∀ acct kind,
        t.out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K (inp.j + 1))
        (fun t ht => (hP₀ t ht).2) (fun t ht => (hP₁ t ht).2)
      shrink := forall_pairSteps (Q := fun a L => ∀ t ∈ L,
        (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
          GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) hS₀ hS₁ }
  refine (runDenseF1CompleteV2_specB hb0 hCf hinp hdense hBmax hcontig hr 0
    (ho (pairSteps L₀ L₁)) hch (hho _ hch)).mono ?_
  rintro out m₄ ⟨hm₄, hpost⟩
  refine ⟨?_, hpost⟩
  push_cast
  nlinarith

/-- **The neutral dense level with the hand-off of a failed packet test meets `MasterPost`** within
the level budget (`31/64` for the stage, `2/64` and the tail readings for the two layouts and the
audit's stages, `16/64` for the hand-off), when the call satisfies the class-size invariant, the
child runner meets `MasterPost` at level `j + 1`, the funded payments are valid at every failed
packet test, and the hand-off `H o` of every other valid ready outcome whose arms pass meets
`HandOffSpecB (16/64)`. -/
theorem runPostedLevel_spec (hCp : C_w_fine_prelim ≤ C_w) (hCf : C_w_f5_probe ≤ C_w)
    (hCw : 128 ^ 4 ≤ C_w) {β : Type} [DecidableEq β] (fx : FundedExits n K k)
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k))
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcs : ClassSizeInv K inp) (blk : Fin k → β) {b : ℕ}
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
    (hfx : ∀ (r : FinePrelimReady n K k) (pk : OracleDenseFineNeutral.Packets k
        r.v2.lay.S.numForeground) (i : Fin k) (s : Fin r.v2.lay.S.numForeground),
      (PayOutcome.miss r pk i s).Valid C_w j₀ V inp blk →
      ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
      ∀ recut : Fin 2 → Fin k → List CakeSlot,
        (∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
          KeepFails V inp r.v2.st a (steps a) (recut a)) →
        fx.Valid C_w j₀ V inp blk r pk i s steps recut)
    (hH : ∀ o : PayOutcome n K k, o.Valid C_w j₀ V inp blk →
      (∀ (r : FinePrelimReady n K k) pk i s, o ≠ .miss r pk i s) → ∀ r, o.ready? = some r →
      ArmsClose r → ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
        HandOffSpecB (16 / 64) C_w V inp blk (readyHandOff r 0 (H o steps)) steps) :
    SpecDep V (MasterPost C_w V inp blk) (runPostedLevel fx H rec blk inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hfit : (2 : ℝ) * 128 ^ 3 ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by nlinarith
  -- the hand-off of every valid ready outcome meets `HandOffSpecB (16/64)`
  have hhand : ∀ (o : PayOutcome n K k), o.Valid C_w j₀ V inp blk → ∀ r, o.ready? = some r →
      ArmsClose r → ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
      HandOffSpecB (16 / 64) C_w V inp blk (readyHandOff r 0 (postedH inp fx H o steps)) steps := by
    intro o ho r hro hac steps hch
    cases o with
    | miss r' pk i s =>
        cases hro
        intro recut hrec
        obtain ⟨hr, hsite, hreg, hmiss⟩ := ho
        exact missHandOff_spec hCf hinp hdense hBmax hcontig hr hreg hmiss hch hrec
          (hfx r pk i s ⟨hr, hsite, hreg, hmiss⟩ steps hch recut hrec)
    | done out => cases hro
    | packets r' pk =>
        exact hH _ ho (fun _ _ _ _ h => by cases h) r hro hac steps hch
    | other r' =>
        exact hH _ ho (fun _ _ _ _ h => by cases h) r hro hac steps hch
  have hafter : ∀ (o : PayOutcome n K k), o.Valid C_w j₀ V inp blk → ChildFactP K o →
      ∀ r, o.ready? = some r → ∀ m₁ : ℕ, (m₁ : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      SpecDep V (fun out q => MasterPost C_w V inp blk out (m₁ + q))
        (readyStep rec blk inp r (postedH inp fx H o)) := by
    intro o ho hcf r hro m₁ hm₁
    have hr := ready_valid ho hro
    unfold readyStep
    rcases hat : armTest inp r with _ | out
    · refine (afterReady_specB (b := 16 / 64) (by norm_num) hCf hCw rec hinp hdense blk hBb hb
        hcontig hrec hr (hcf r hro) (postedH inp fx H o)
        (hhand o ho r hro (armsClose_of_none hat))).mono ?_
      rintro out q ⟨hq, h1, h2, h3⟩
      refine ⟨⟨?_, h1⟩, h2, h3⟩
      push_cast
      linarith
    · obtain ⟨h1, h2, h3⟩ := armTest_post (C_w := C_w) hinp hr blk hat
      refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
      simp only [add_zero]
      linarith
  unfold runPostedLevel runNeutralLevel
  refine (OracleDenseFinePrelim.specDep_and_leaves
    (runDenseFineNeutralPay_spec hCp hinp hdense blk hBmax hcontig)
    (leaves_pay_child hinp hdense hcs)).bind ?_
  rintro o m₁ ⟨⟨hm₁, ho⟩, hcf⟩
  cases o with
  | done out =>
      obtain ⟨h1, h2, h3⟩ := (ho : AuditPost C_w V inp blk out)
      refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
      simp only [add_zero]
      linarith
  | packets r pk => exact hafter _ ho hcf r rfl m₁ hm₁
  | miss r pk i s => exact hafter _ ho hcf r rfl m₁ hm₁
  | other r => exact hafter _ ho hcf r rfl m₁ hm₁

end Level

/-! ## Part 6: The constants of the packet exit at a posted shortfall `t₀ ≤ N^{-510}`

The packet exit asks its posted shortfall to be at most `N^{-1000}` of the remainder
(`PkExitIn.Valid.t₀_le`), and uses this bound in exactly two places: the forcing loss
(`OracleDenseFineNeutralPay.small_le_α`) and the certified plan (`short_const`). Both still hold at
`t₀ ≤ N^{-510}`, and so does the allowance of the account on the remainder
(`OracleDenseFineNeutralComplete.short_le_N22`). So an exit that takes the bound `N^{-510}` needs
only these three lemmas in place of the old ones. -/

section Const510

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (kyp)
open LeanCubic.UpperBound.OracleDenseFineNeutral (eBack αN)

variable {k : ℕ}

/-- `k t₀ + 2 k^2 e_back ≤ α / 5` for `t₀ ≤ N^{-510}` (`small_le_α` at `N^{-510}`). -/
lemma small_le_α_510 (hk : 1 ≤ k) {t₀ : ℝ} (ht : t₀ ≤ yp k 510) :
    (k : ℝ) * t₀ + 2 * (k * (k * eBack k)) ≤ αN (qS k) k / 5 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : (k : ℝ) * yp k 510 = yp k 509 / 1000 := kyp hk 509
  have e2 : (k : ℝ) * eBack k = yp k 746 / 1000 := kyp hk 746
  have e3 : (k : ℝ) * yp k 746 = yp k 745 / 1000 := kyp hk 745
  have e5 : (k : ℝ) * yp k 509 = yp k 508 / 1000 := kyp hk 508
  have h745 := yp_anti hk (show 509 ≤ 745 by norm_num)
  have h508 := yp_anti hk (show 498 ≤ 508 by norm_num)
  have hp509 := yp_pos hk 509
  have hkt : (k : ℝ) * t₀ ≤ yp k 509 / 1000 := by rw [← e1]; nlinarith
  have hkk : (k : ℝ) * (k * eBack k) = yp k 745 / 1000000 := by
    rw [e2, mul_div_assoc', e3]; ring
  have hL : (k : ℝ) * t₀ + 2 * (k * (k * eBack k)) ≤ 2 * yp k 509 := by
    rw [hkk]; linarith
  unfold αN
  rw [show qS k / (30 * ((k : ℝ) + 1)) / 5 = qS k / (150 * ((k : ℝ) + 1)) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  have h2 : 2 * yp k 509 * (150 * ((k : ℝ) + 1)) ≤ yp k 508 * (3 / 5) := by
    have : 2 * yp k 509 * (150 * ((k : ℝ) + 1)) ≤ 600 * ((k : ℝ) * yp k 509) := by nlinarith
    rw [e5] at this; linarith
  have hq : yp k 508 ≤ qS k := h508
  have hp508 := yp_pos hk 508
  nlinarith [mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ 150 * ((k : ℝ) + 1))]

/-- `8 k^2 (t₀ + 2 k e_back + k q) ≤ 1` for `t₀ ≤ N^{-510}` (`short_const` at `N^{-510}`). -/
lemma short_const_510 (hk : 1 ≤ k) {t₀ : ℝ} (ht : t₀ ≤ yp k 510) :
    8 * (k : ℝ) ^ 2 * (t₀ + 2 * (k * eBack k) + k * qS k) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * yp k 510 = yp k 509 / 1000 := kyp hk 509
  have e1' : (k : ℝ) * yp k 509 = yp k 508 / 1000 := kyp hk 508
  have e2 : (k : ℝ) * eBack k = yp k 746 / 1000 := kyp hk 746
  have e3 : (k : ℝ) * yp k 746 = yp k 745 / 1000 := kyp hk 745
  have e4 : (k : ℝ) * yp k 745 = yp k 744 / 1000 := kyp hk 744
  have f1 : (k : ℝ) * qS k = yp k 497 / 1000 := kyp hk 497
  have f2 : (k : ℝ) * yp k 497 = yp k 496 / 1000 := kyp hk 496
  have f3 : (k : ℝ) * yp k 496 = yp k 495 / 1000 := kyp hk 495
  have b1 := yp_le_one hk 508
  have b2 := yp_le_one hk 744
  have b3 := yp_le_one hk 495
  have hkt : (k : ℝ) ^ 2 * t₀ ≤ yp k 508 / 1000000 := by
    have : (k : ℝ) ^ 2 * t₀ ≤ (k : ℝ) ^ 2 * yp k 510 := mul_le_mul_of_nonneg_left ht (by positivity)
    have e : (k : ℝ) ^ 2 * yp k 510 = yp k 508 / 1000000 :=
      calc (k : ℝ) ^ 2 * yp k 510 = k * (k * yp k 510) := by ring
        _ = k * yp k 509 / 1000 := by rw [e1]; ring
        _ = yp k 508 / 1000000 := by rw [e1']; ring
    linarith
  have hke : (k : ℝ) ^ 2 * (k * eBack k) = yp k 744 / 1000000000 :=
    calc (k : ℝ) ^ 2 * (k * eBack k) = k * (k * (k * eBack k)) := by ring
      _ = k * (k * yp k 746) / 1000 := by rw [e2]; ring
      _ = k * yp k 745 / 1000000 := by rw [e3]; ring
      _ = yp k 744 / 1000000000 := by rw [e4]; ring
  have hkq : (k : ℝ) ^ 2 * (k * qS k) = yp k 495 / 1000000000 :=
    calc (k : ℝ) ^ 2 * (k * qS k) = k * (k * (k * qS k)) := by ring
      _ = k * (k * yp k 497) / 1000 := by rw [f1]; ring
      _ = k * yp k 496 / 1000000 := by rw [f2]; ring
      _ = yp k 495 / 1000000000 := by rw [f3]; ring
  have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * (k * eBack k) + k * qS k) =
      8 * ((k : ℝ) ^ 2 * t₀) + 16 * ((k : ℝ) ^ 2 * (k * eBack k)) +
        8 * ((k : ℝ) ^ 2 * (k * qS k)) := by
    ring
  rw [this, hke, hkq]
  linarith

/-- `t₀ + 2 k e_back + k q ≤ N^{-22}` for `t₀ ≤ N^{-510}` (`short_le_N22` at `N^{-510}`). -/
lemma short_le_N22_510 (hk : 1 ≤ k) {t₀ : ℝ} (ht : t₀ ≤ yp k 510) :
    t₀ + 2 * (k * eBack k) + k * qS k ≤ (N_prec k)⁻¹ ^ 22 := by
  have e22 : (N_prec k)⁻¹ ^ 22 = yp k 22 := by rw [OracleDenseC2Prelim.yp_def]
  rw [e22]
  have h1 : yp k 510 ≤ yp k 22 / 1000 :=
    (yp_anti hk (show 23 ≤ 510 by norm_num)).trans (OracleDenseFineNeutralComplete.yp_succ_le hk 22)
  have e2 : (k : ℝ) * eBack k = yp k 746 / 1000 := kyp hk 746
  have e3 : (k : ℝ) * qS k = yp k 497 / 1000 := kyp hk 497
  have h2 : yp k 746 ≤ yp k 22 := yp_anti hk (by norm_num)
  have h3 : yp k 497 ≤ yp k 22 := yp_anti hk (by norm_num)
  have hp := yp_pos hk 22
  rw [e2, e3]
  linarith

end Const510
end LeanCubic.UpperBound.OracleDenseFineNeutralPosted
