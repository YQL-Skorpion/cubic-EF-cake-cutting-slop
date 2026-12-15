import LeanCubic.UpperBound.OracleDenseFineRootComplete
import LeanCubic.UpperBound.OracleDenseF5ProbeBridge
import LeanCubic.UpperBound.OracleDenseSmallEPay
import LeanCubic.UpperBound.OracleDenseMasterV2
import LeanCubic.UpperBound.OracleDenseCompCalExit

/-!
# The two tails of the root nonneutral fine regime

`OracleDenseFineRootComplete.runRootFineNonNeutral` decides between the cycle regime and the
one-piece regime at the genuine root of a dense level (`j₀ = j`) with fine stock. It runs the low
window or the demand check, and hands everything after them to two callbacks, `cycTail` and
`opTail`. This module builds both tails. We want them to carry the regime through the trial of
both layouts, the recut, the probe and Section F.5 to the exits, so that the root step fits
`32/64` of the level budget (`runRootFine_spec`).

## The protocol of a tail

Every tail runs the same pipeline (`rootPipe`).

1. *The zero-error refinement* (`OracleDenseSmallEPay.zeroMErrStage`, `6 k` queries). Every row
   moves its matched-entry error into the children's tables. At the root the private fit is
   exact, so the refined state has no compression error at all.
2. *The two layouts* on the refined tables (`OracleDenseMasterV2.runChildLoops`, `2/64`).
3. *The audit core* on the refined state: the lifts, the recut and the restorations of both
   layouts (`runDenseF1Core` on `stHandOff`, `45000 A_{j-1}` queries).
4. *A middle stage* that the tail chooses, within `1/64`.
5. *The probe and Section F.5* on the recut grants (`OracleDenseF5ProbeBridge.runProbeAndF5`,
   `16/64`), with callbacks at the precision of Section G.4, `t = N^{-83}` and `e_* = N^{-996}`.

The one-piece tail has no middle stage. Its auxiliary demand is every row's arm difference on the
pair `s₀`, read from the recorded arm readings. The low-window tail reads the witness's values of
the signed pair (two queries) and makes her separation an extra transfer demand. The passed tail
runs the nomination stage of Section F.4 as its middle stage.

## What the module proves

1. *The audit core on a state with the same pieces* (Parts 1 and 2). The fragmentation lemmas of
   `OracleDenseFinePrelim` read the child only through `RecutCtx`, so they hold for any child
   entrance (`frag2_exitC`, `frag2_restoreC`). Hence the intact grants, the restorations and the
   audit core of a state that places the pieces of the ready hand-off have the guarantees of
   `OracleDenseCompCalExit` (`frag2_intactS`, `settleRecutS_spec`, `runDenseF1CoreS_spec`).
2. *The refined state* (Part 3). It meets `SamePhys` with the ready hand-off, its children are
   coarser than the call, its compression error is `0`, and its children keep the loop invariant
   (`zOK_of_post`, `ZOK.loopI`).
3. *The pipeline* (Part 4). It meets the probe's hypotheses `RunHyp` on the refined state, and
   returns an outcome with `AuditPost` within `20/64` of the level budget whenever the middle
   stage and the callbacks meet their obligations (`rootPipe_spec`).
4. *What every exit knows* (Part 5). The private-price exit of Lemma D.1 is never called, since a
   funded attaining demand is positive and the compression error is `0` (`fit_absurd`). At the
   calibrated exit every demand is below `t_F = N^{-1328}` times the recorded reserve value
   (`cV_le_c0`, `unfunded_le_tF`).
5. *The callbacks* (Part 6). `withRuns_valid` proves `ProbeCallbacks.Valid` from the obligations
   of the auxiliary exit and the calibrated exit, with the exchange supplied by a
   `RootFundedExchRunner`.
6. *The one-piece tail* (Part 7). Its demands fit the anchor (`opCb_ok`), and the regime's witness
   of Section E.3 is out of reach of the calibrated exit (`op_cal_absurd`). So the tail meets the
   obligation `hop` of the regime (`rootOpTail_spec`). For the funded one-piece exit, the anchor
   funds every row's arm difference (`op_fund_all`), the attaining row reads exactly `K_tax` times
   her difference (`op_attain`), and the bank ratio of equation (2942) holds,
   `c_i ≤ (N^{-498} + N^{-3652}) v_i(R)` in every row (`op_bank_ratio`).
7. *The low-window tail* (Part 8). The witness's separation fits the anchor (`witCb_ok`), its
   pair lies in `W_0` and the calibration host, whole at the depot of layout `1` (`wit_extraOK`),
   and it is out of reach of the calibrated exit (`wit_cal_absurd`, `rootWitTail_spec`).
8. *The passed tail and the assembly* (Parts 9 and 10). `rootCycTail_spec` meets the obligation
   `hcyc` of the regime, and `runRootFine_spec` proves the `32/64` bound with `AuditPost`.

## The callbacks

Three exits stay callbacks, each a structure with a protocol and its specification.

* `RootFundedExchRunner`: the exchange of Proposition 3.3.4 for a funded signed transfer demand.
  It receives the refined state, its records and recut grants, the callbacks and the witnesses of
  the extra demands (`ExtraOK`: two slots of equal reference value inside two different special
  slots, whole at the depot of the retained layout, with multiplier at most `N^5`).
* `RootOPAuxRunner`: the one-piece exit of Sections E.4 and F.5 for a funded auxiliary demand.
* `RootPassRunner`: the nomination stage of Section F.4 after passed low-window marks, and its
  calibrated exit.

## Where this departs from the prompt

* *The refined children break `RecutCtx` of the ready hand-off.* The children of the refined state
  run on new tables, so their records start at entrances that differ from `r.v2.st`'s children.
  `OracleDenseCompCalExit.runDenseF1CoreV2_spec`, `OPExitIn.Valid.ctx` (used by
  `rootOnePiece_done`) and `CalExitIn.Valid.ctx` (used by `rootNom_pass_done`) all ask for
  `RecutCtx` on `r.v2.st`'s children. We restated the audit core for any state with the same pieces
  (Parts 1 and 2), but the one-piece exit and the calibrated exit would need the same restatement
  of their whole chains, together with the account that grants the held chart to the depot. They
  stay callbacks. Their inputs from this module are proved: the funding of every row and the bank
  ratio for the one-piece exit, and the vacuity of the private-price exit everywhere.
* *The attaining row of a funded one-piece demand need not read a head.* The demand is checked in
  every row, as `OracleDenseFineRootComplete` chose, so that the anchor funds every gain. Then the
  hypothesis `hatt` of `rootOnePiece_done` (an attaining reader of a head of `J`) does not follow,
  and the one-piece exit must handle an attainer outside the readers of `J`.
* *Two facts are hypotheses.* `OracleDenseSmallEPay.ZeroMErrHyp` (the children's entrance
  matchings and the parent bounds with the fit error alone) is not recorded in
  `PrelimV2Ready.Valid`, and the loop invariant `LoopI` of the ready hand-off's children enters as
  in `OracleDenseFineNeutralComplete`.
* *No discrepancy test in the low-window tail.* The low window's verdict already fits every row's
  separation of the signed pair to the anchor (`LowPost`), so the tail goes straight to the
  pipeline.
* *The passed tail.* The orientation of the cycles needs no new child table, since the calibrated
  exit chooses the orientation `e` of its holdings itself (`rootNom_pass_done`). The comparison
  lists of the nominations on the restored layout, the high window for a failed nomination and the
  certified plans `hplan` of the exit are the job of `RootPassRunner`.
* *The budgets.* Each tail fits `20/64` of the level budget, below the `31/64` that the regime
  allows.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The extended invariant for the children of any state with the same pieces

The refined state of the root runs its children on new tables, so their records start at
entrances that differ from the ready hand-off's children, and `RecutCtx` of the ready hand-off no
longer holds. The fragmentation lemmas of `OracleDenseFinePrelim` read the child only through
`RecutCtx`, and their statements fix the child only to name it. So we restate them for any child
entrance (`frag2_exitC`, `frag2_restoreC`). The proofs are those of `frag2_exit` and
`frag2_restore_ready`. -/

section FragAny

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (grantsPW_drop_mid ChildrenOK RecutOK ExShape)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **`frag2_exit` for any child entrance.** The proof of `OracleDenseFinePrelim.frag2_exit` reads
the child only through `RecutCtx`, so the same grants satisfy the extended invariant when the
recut comes from a child that differs from the ready hand-off's child (such as a child with the
refined table of `OracleDenseSmallEPay.zState`). -/
theorem frag2_exitC (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2)
    {child : EnclosedLevelInput n K k} {recut Xe : Fin k → List CakeSlot}
    (hctx : RecutCtx C_w j₀ V inp blk child recut)
    (hXe : ∑ l, (Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467)
    (e : Fin r.v2.lay.S.numForeground → Bool) (hk : 1 ≤ k) {pay : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (placedL (flipLay r.v2.lay e) a l ++ (recut l ++ Xe l)) ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (placedL (flipLay r.v2.lay e) a l ++ (recut l ++ Xe l)) ++ pay l) := by
  obtain ⟨X, F, hF, hset, hlen⟩ := hpay
  set L' := flipLay r.v2.lay e with hL'
  set σ := stockOrder k
  set ex : Fin k → List CakeSlot := fun l => famGrants F σ ∅ l ++ (Xe l ++ lastE0 k l) with hex
  have hfam : ∀ l, famGrants F σ ∅ l = [F (σ l)] := fun l => by simp [famGrants]
  -- the idealized grants are disjoint
  have hpw1 : GrantsPW fun l => (placedL L' a l ++ (recut l ++ Xe l)) ++ [F (σ l)] :=
    grantsPW_replace hpw fun l => (hset l).symm
  have hpw2 : GrantsPW fun l => ((placedL L' a l ++ (recut l ++ Xe l)) ++ [F (σ l)]) ++ lastE0 k l :=
    grantsPW_append_empties hpw1 fun l T hT => by
      unfold lastE0 at hT
      split_ifs at hT
      · rw [List.mem_singleton.mp hT]; exact e0_toSet
      · simp at hT
  have hpwg' : GrantsPW fun l => placedL L' a l ++ (recut l ++ ex l) := by
    refine hpw2.perm fun l => ?_
    simp only [hex, hfam, List.append_assoc]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero]
    abel
  have hpwPE : GrantsPW fun l => placedL L' a l ++ (famGrants F σ ∅ l ++ (Xe l ++ lastE0 k l)) :=
    grantsPW_drop_mid (A := placedL L' a) (B := recut) (C := ex) (by
      refine hpwg'.perm fun l => ?_
      rfl)
  -- the layout's own pieces
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hX : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hd : r.v2.lay.d = depot₀ inp := hr.v2.lay_d
  have hsg : IsConsecutiveShellPartition hk (atom L'.S (.sp (tI a)))
      fun i => L'.sg a (shellTitle L'.d i) := by
    show IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI a)))
      fun i => r.v2.lay.sg a (shellTitle r.v2.lay.d i)
    rw [hd]; exact (hr.v2.shells a).2 hk
  have hE0 := sum_lastE0 k
  obtain ⟨eo, hPElen, hPEe, hPEruns⟩ := ownPieces_layout (K := K) (j := inp.j) hk
    (layOK_flip hr.v2.lay_ok e) hr.v2.P_k hr.v2.pos_eq (hr.v2.base_raw hk) a hsg hr.v2.depT_len
    hB hc hF ∅ (fun l => Xe l ++ lastE0 k l) hpwPE (by
      rw [hX, hm, Finset.card_empty]
      have : ∑ l, (Xe l ++ lastE0 k l).length = ∑ l, (Xe l).length + ∑ l, (lastE0 k l).length := by
        rw [← Finset.sum_add_distrib]; simp
      rw [this]
      omega)
  obtain ⟨s, rest, hrec, hshr, hfr, hpost⟩ := hctx.steps
  have hmain := denseGrantsFrag2_of_layout hinp hdense hctx.child_valid hctx.child_j hctx.child_G
    hctx.coarse hrec hshr blk hfr hpost (placedL L' a) ex hpwg' eo hPElen hPEe hPEruns
  refine frag2_of_equiv hmain (fun l => ?_) (fun l => ?_)
  · have h0 : TK.slotListSet (lastE0 k l) = ∅ := by
      unfold lastE0; split_ifs
      · rw [TK.slotListSet_singleton, e0_toSet]
      · rw [TK.slotListSet_nil]
    simp only [hex, hfam, TK.slotListSet_append, TK.slotListSet_singleton, h0, Set.union_empty,
      hset]
    ac_rfl
  · have h1 := hlen l
    simp only [hex, hfam, List.length_append, List.length_singleton]
    have h2 : (lastE0 k l).length = if (σ l).val = k - 1 then 1 else 0 := by
      unfold lastE0; split_ifs <;> simp
    omega

/-- **`frag2_restore_ready` for any child entrance**, with the layout's pieces given as those of
the ready hand-off. -/
theorem frag2_restoreC (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2)
    {child : EnclosedLevelInput n K k} {recut : Fin k → List CakeSlot}
    (hctx : RecutCtx C_w j₀ V inp blk child recut)
    (hk : 1 ≤ k) {ex : Fin k → List CakeSlot} (hex : ExShape hk (stockOrder k) ex)
    (hpw : GrantsPW fun l => (r.v2.st.layout a).placed l ++ (recut l ++ ex l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      fun l => (r.v2.st.layout a).placed l ++ (recut l ++ ex l) := by
  obtain ⟨fam, extra, hfe, hfam, hextra⟩ := hex
  have hpay : PayFam hk (stockOrder k) fam := by
    rcases hfam with h0 | ⟨Cs, sub, hsub, hf⟩
    · have e : fam = fun _ => [] := funext h0
      rw [e]; exact payFam_nil hk
    · exact ⟨Cs, sub, hsub, fun l => by rw [hf l, TK.slotListSet_singleton],
        fun l => by rw [hf l]; simp⟩
  have hplaced : (r.v2.st.layout a).placed = placedL (flipLay r.v2.lay fun _ => false) a := by
    rw [flipLay_false]; exact funext (hr.v2.placed_eq a)
  have hperm : ∀ l, ((r.v2.st.layout a).placed l ++ (recut l ++ ex l)).Perm
      ((placedL (flipLay r.v2.lay fun _ => false) a l ++ (recut l ++ extra l)) ++ fam l) := by
    intro l
    rw [hplaced, hfe l, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  have hpw' := hpw.perm hperm
  have hXe : ∑ l, (extra l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467 := by omega
  have hmain := frag2_exitC hinp hdense hB hc hr a hctx hXe _ hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

end FragAny

/-! ## Part 2: The audit core on a state with the same pieces

We want the audit core to run on the refined state. Its restorations read the state's pieces,
reserves and children, and their extended invariant comes from Part 1 once the children of the
state give `RecutCtx` (`recutCtxS`). So the intact grants, the restorations and the audit core of
any valid state that places the pieces of the ready hand-off (`SamePhys`) and has children coarser
than the call (`Coarse`) have the guarantees of `OracleDenseCompCalExit` (`frag2_intactS`,
`settleRecutS_spec`, `runDenseF1CoreS_spec`). -/

section CoreAny

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)
open LeanCubic.UpperBound.OracleDenseAuditG3 (titleReaders outGrants DenseAuditExtValid listGrants)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (liftRecordDiscrepancy layReserve)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- The children's partitions of a state are coarser than the call's. -/
def Coarse (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k) : Prop :=
  ∀ a x y, inp.reader x = inp.reader y →
    (st.layout a).child.reader x = (st.layout a).child.reader y

/-- **The audit of a stopped layout gives `RecutCtx` for the children of any valid state.** -/
theorem recutCtxS {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (hco : Coarse inp st)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    RecutCtx C_w j₀ V inp blk (st.layout a).child recut := by
  obtain ⟨s, rest, hsteps, -⟩ := (hch.record a).head
  have hrec' := hch.record a
  have hshr := hch.shrink a
  have hfr := hch.frag a
  have hpost := hok.2.2
  rw [hsteps] at hrec' hshr hfr hpost
  exact ⟨hst.child_valid a, hst.child_j a, (hst.child_frame a).2.2.2, hco a,
    s, rest, hrec', hshr, hfr, hpost⟩

/-- **The intact grants of a state with the same pieces satisfy the extended invariant.** -/
theorem frag2_intactS (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (hsame : SamePhys r.v2 st) (hco : Coarse inp st)
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    (a : Fin 2) {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants st a recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpw := recut_grantsPW hst (hch.record a) hok
  rw [hsame.placed a] at hpw
  have h := frag2_restoreC hinp hdense hB hc hr a (recutCtxS hst hco hch a hok) hk
    (exShape_nil hk (stockOrder k)) hpw
  have e : intactGrants st a recut = fun l => (r.v2.st.layout a).placed l ++ (recut l ++ []) := by
    funext l; simp [intactGrants, hsame.placed a]
  rw [e]; exact h

/-- **The restoration of a layout of a state with the same pieces asks at most `22300 A_{j-1}`
queries** (`settleRecutV2_cost_le` for any such state). -/
lemma settleRecutS_cost_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (hsame : SamePhys r.v2 st) (hco : Coarse inp st)
    {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    ((restoreReadSum inp (keptHeld (steps a)).length recut +
      (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
      22300 * GlobalComplexity.budgetA K (inp.j - 1) := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpw := recut_grantsPW hst (hch.record a) hok
  rw [hsame.placed a] at hpw
  have hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (r.v2.st.layout a).placed l ++ (recut l ++ [])) :=
    frag2_restoreC hinp hdense hB hc hr a (recutCtxS hst hco hch a hok) hk
      (exShape_nil hk (stockOrder k)) hpw
  have hread := sum_titleReaders_le_of_frag2 hinp hfrag
  have hsum : ∑ l, (recut l).length * (titleReaders inp l).card ≤
      ∑ l, ((r.v2.st.layout a).placed l ++ (recut l ++ [])).length * (titleReaders inp l).card := by
    refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ ?_
    simp
  have hsumR : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤ 21002 * A := by
    have h1 : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, ((r.v2.st.layout a).placed l ++ (recut l ++ [])).length *
          (titleReaders inp l).card : ℕ) : ℝ) := by exact_mod_cast hsum
    have : (Dcoef + 10002) * A = 21002 * A := by unfold Dcoef; ring
    linarith
  have hH : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
    keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
  have hHk : (((keptHeld (steps a)).length * k : ℕ) : ℝ) ≤ A := by
    have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans hdense (Nat.le_succ _))
    have h2 : divSlotCap K (inp.j + 1) ≤ divSlotCap K inp.j := by
      have := divSlotCap_step (K := K) (j := inp.j) hdense
      omega
    have h3 : (keptHeld (steps a)).length * k ≤ 2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k (hH.trans h2)
      nlinarith
    have h3R : (((keptHeld (steps a)).length * k : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  unfold restoreReadSum
  push_cast
  push_cast at hHk hsumR
  nlinarith

/-- **A restored layout of a state with the same pieces has the guarantee of the audit**
(`settleRecutV2_spec` for any such state). -/
theorem settleRecutS_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (hsame : SamePhys r.v2 st) (hco : Coarse inp st)
    {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    SpecDep V (fun o q => (q : ℝ) ≤ 22300 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
      (o = none → KeepFails V inp st a (steps a) recut))
      (settleRecut inp st ext (stockOrder k) a (steps a) recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hres : ∀ a, (st.layout a).reserve.length ≤ 1 := by
    intro a; rw [hsame.reserve a, hr.v2.reserve_eq a]; split_ifs <;> simp
  have hcost := settleRecutS_cost_le hinp hdense hB hc hr hst hsame hco hch a hok
  have hmain := settleRecut_spec hCw hinp hdense hst hext a (hres a) hk
    (stockOrder k) (hch.record a) hok.1
  have hnone : RWTree.Spec V (fun o => o = none → KeepFails V inp st a (steps a) recut)
      (restoreReadSum inp (keptHeld (steps a)).length recut +
        (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp st ext (stockOrder k) a (steps a) recut) := by
    by_cases h : KeepFails V inp st a (steps a) recut
    · refine hmain.mono_post ?_
      intro _ _ _
      exact h
    · unfold KeepFails at h
      push Not at h
      obtain ⟨t, p, ht, hp, hbank, hkeep⟩ := h
      have hR := recut_restoreHyp hCw hinp hst hext a (hres a) (hch.record a) ht
        hp (hok.1 t ht)
      have hh : keptHeld (steps a) = p.held := by
        unfold keptHeld; rw [ht]; dsimp only; rw [hp]
      rw [hh]
      unfold settleRecut
      rw [ht]
      dsimp only
      rw [hp]
      exact (restoreAndSettleOrd_isSome hinp hdense (stockOrder k) hR hbank hkeep).mono_post
        fun o ho hn => by rw [hn] at ho; cases ho
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and hmain hnone)).mono
    fun o q ⟨⟨ho, hkf⟩, hq⟩ => ⟨?_, fun out hout => ?_, hkf⟩
  · exact le_trans (by exact_mod_cast hq) hcost
  · obtain ⟨hsem, ⟨ex, hg, hex⟩, hE⟩ := ho out hout
    have hfun : outGrants out = fun l => (r.v2.st.layout a).placed l ++ (recut l ++ ex l) :=
      funext fun l => by rw [hg l]; simp [intactGrants, hsame.placed a]
    have hpw := grantsPW_outGrants hsem
    rw [hfun] at hpw
    refine ⟨hsem, ?_, fun acct kind h => ?_⟩
    · unfold DenseOutFrag2
      rw [hfun]
      exact frag2_restoreC hinp hdense hB hc hr a (recutCtxS hst hco hch a hok) hk hex hpw
    · have h1 := hE acct kind h
      have h2 : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
        keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
      have h3 := three_mul_succ_divSlotCap_le (K := K) hdense
      have h4 : 3 * ((keptHeld (steps a)).length + 1) ≤ 3 * (divSlotCap K (inp.j + 1) + 1) := by
        omega
      omega

/-- The hand-off of a state with the same pieces to the audit. -/
noncomputable def stHandOff (st : DensePrelimState n K k) (ext : OracleDenseAuditG3.DenseAuditExtData n K k)
    (first : Fin 2) (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k)) :
    PrelimHandOff n K k :=
  ⟨st, ext, stockOrder k, first, handoff⟩

/-- **The stages of the audit on a state with the same pieces** (`runDenseF1CoreV2_spec` for any
such state). -/
theorem runDenseF1CoreS_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (hsame : SamePhys r.v2 st) (hco : Coarse inp st)
    (first : Fin 2)
    (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps) :
    SpecDep V (fun o q => (q : ℝ) ≤ 45000 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      CorePost C_w V inp blk (stHandOff st ext first handoff) steps o)
      (runDenseF1Core inp (stHandOff st ext first handoff) blk steps) := by
  set ho := stHandOff st ext first handoff with hho
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hst' : ho.st.Valid j₀ V inp := hst
  have hext' : DenseAuditExtValid j₀ V inp ho.st ho.ext := hext
  have hch' : ChildrenOK C_w j₀ V inp blk ho.st steps := hch
  have hrecut : SpecDep V (fun recut q => (q : ℝ) ≤ 30 * A ∧
      ∀ a, RecutOK V ho.st blk a (steps a) (recut a))
      (runFin 2 fun a => recutLayout ho.st blk a (steps a)) := by
    have hs := spec_runFin (V := V) 2 (fun a r => RecutOK V ho.st blk a (steps a) r)
      (fun a => recutCost (ho.st.layout a).child.G (ho.st.layout a).child.reader blk
        (listGrants (steps a)))
      (fun a => recutLayout ho.st blk a (steps a)) (fun a => recutLayout_spec blk a (hch'.record a))
    refine (SpecDep.of_spec hs).mono fun recut q ⟨hr', hq⟩ => ⟨?_, hr'⟩
    have h0 := recutLayout_cost_le hinp hdense hst' 0 blk (hch'.record 0) (hch'.frag 0)
    have h1 := recutLayout_cost_le hinp hdense hst' 1 blk (hch'.record 1) (hch'.frag 1)
    have hqR : (q : ℝ) ≤ ((∑ a : Fin 2, recutCost (ho.st.layout a).child.G
        (ho.st.layout a).child.reader blk (listGrants (steps a)) : ℕ) : ℝ) := by
      exact_mod_cast hq
    rw [Fin.sum_univ_two] at hqR
    push_cast at hqR
    linarith
  have hset : ∀ a {recut : Fin k → List CakeSlot}, RecutOK V ho.st blk a (steps a) recut →
      SpecDep V (fun o q => (q : ℝ) ≤ 22300 * A ∧
        (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
        (o = none → KeepFails V inp ho.st a (steps a) recut))
        (settleRecut inp ho.st ho.ext ho.stockOrd a (steps a) recut) :=
    fun a _ hok => settleRecutS_spec hCw hinp hdense hB hc hr hst hext hsame hco hch a hok
  unfold runDenseF1Core
  refine (lift_post hinp hst' hext' blk 0 (hch'.record 0)).bind fun o₀ m₀ ⟨hm₀, ho₀, hn₀⟩ => ?_
  rcases o₀ with _ | out
  · refine (lift_post hinp hst' hext' blk 1 (hch'.record 1)).bind fun o₁ m₁ ⟨hm₁, ho₁, hn₁⟩ => ?_
    rcases o₁ with _ | out
    · refine hrecut.bind fun recut m₂ ⟨hm₂, hok⟩ => ?_
      refine (hset ho.first (hok ho.first)).bind fun r₁ m₃ ⟨hm₃, hr₁, hf₁⟩ => ?_
      rcases r₁ with _ | out
      · refine (hset ho.first.rev (hok ho.first.rev)).map fun r₂ m₄ ⟨hm₄, hr₂, hf₂⟩ => ?_
        rcases r₂ with _ | out
        · refine ⟨?_, fun a => ⟨hok a, ?_, ?_⟩⟩
          · push_cast
            linarith
          · fin_cases a
            · exact hn₀ rfl
            · exact hn₁ rfl
          · rcases fin2_eq_or_rev a ho.first with rfl | rfl
            · exact hf₁ rfl
            · exact hf₂ rfl
        · refine ⟨?_, hr₂ out rfl⟩
          push_cast
          linarith
      · refine .pure ⟨?_, hr₁ out rfl⟩
        push_cast
        linarith
    · refine .pure ⟨?_, ho₁ out rfl⟩
      push_cast
      linarith
  · refine .pure ⟨?_, ho₀ out rfl⟩
    push_cast
    linarith

end CoreAny

/-! ## Part 3: The zero-error state at the root -/

section ZState

open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp ZeroMErrPost)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **What the refined state of the root guarantees**: it is valid with a valid audit extension, a
debit-free title in every row, no compression error, the pieces of the ready hand-off, children
coarser than the call, and children that differ from the ready hand-off's only in their tables. -/
structure ZOK (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) :
    Prop where
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  bErr0 : ∀ i, st.bErr i = 0
  same : SamePhys r.v2 st
  co : Coarse inp st
  child_eq : ∀ a, (st.layout a).child =
    { (r.v2.st.layout a).child with A_mod := (st.layout a).child.A_mod }

/-- **The refined state of the root** meets `ZOK`. -/
theorem zOK_of_post {β : Type*} [DecidableEq β] {blk : Fin k → β} (hinp : inp.Valid j₀ V)
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hroot : j₀ = inp.j)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    (h : ZeroMErrPost C_w j₀ V inp r.v2 blk (.inr (st, ext))) : ZOK j₀ V inp r st ext := by
  obtain ⟨hst, hext, hfree, -, hroot0, hphys, hanc, hc0, -⟩ := h
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hb0 := hroot0 hroot
  have hceq : ∀ a, (st.layout a).child =
      { (r.v2.st.layout a).child with A_mod := (st.layout a).child.A_mod } :=
    fun a => (hphys a).2.2.2
  refine ⟨hst, hext, hfree, hb0, ?_, ?_, hceq⟩
  · refine ⟨fun a => (hphys a).1, fun a => (hphys a).2.1, fun a => (hphys a).2.2.1,
      fun a => by rw [hceq a], fun a => by rw [hceq a]; exact ⟨rfl, rfl⟩, ⟨hanc, hc0⟩,
      fun i => ?_⟩
    rw [hb0 i, mul_zero, hr.v2.sv_eq]
    have := hinp.mval_pos i
    have := Fm_pos hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  · intro a x y hxy
    rw [hceq a]
    exact hr.coarse a x y hxy

/-- The children of the refined state keep the loop invariant of the ready hand-off's children,
since the invariant does not read the tables. -/
lemma ZOK.loopI {r : FinePrelimReady n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (h : ZOK j₀ V inp r st ext)
    (hcls : ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child) (a : Fin 2) :
    OracleDenseMaster.LoopI K (st.layout a).child := by
  rw [h.child_eq a]
  exact hcls a

end ZState

/-! ## Part 4: The tail pipeline

Every tail runs the same stages after the low window or the demand check. We want the compression
error to vanish, so the matched-entry error moves into the children first (`zeroMErrStage`). Then
both layouts run their children on the refined tables, the audit lifts their discrepancies and
recuts and restores both layouts (`runDenseF1Core` on `stHandOff`), a middle stage `mid` may read
what the tail needs on the recut grants, and the probe and Section F.5 run with the callbacks that
the tail chooses (`runProbeAndF5`). -/

section Pipe

open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp ZeroMErrPost
  zeroMErrStage_spec)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys RunHyp ProbeCallbacks runProbeAndF5
  runProbeAndF5_spec)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- The outcome of a branch that the specification excludes. -/
def nilOut (inp : EnclosedLevelInput n K k) : EnclosedLevelOutcome k :=
  .discrepancy inp.W_slot inp.r_ref inp.r_ref

/-- What a tail runs after the audit core: a middle stage on the refined state, its records and the
recut grants, and the callbacks of the probe. -/
abbrev MidStage (n K k : ℕ) (α : Type) : Type :=
  DensePrelimState n K k → DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k ⊕ α)

abbrev CbOf (n K k : ℕ) (α : Type) : Type :=
  α → DensePrelimState n K k → DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → ProbeCallbacks n K k

/-- **The tail pipeline at the root**: the zero-error refinement, the two layouts, the audit core,
the middle stage, and the probe with Section F.5. -/
noncomputable def rootPipe {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) {α : Type}
    (mid : MidStage n K k α) (cbOf : CbOf n K k α) : RWTree n (EnclosedLevelOutcome k) :=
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
                | .inr x => runProbeAndF5 inp r.v2 p.1 p.2 (pairSteps L.1 L.2) recut
                    (cbOf x p.1 p.2 (pairSteps L.1 L.2) recut)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The zero-error refinement and the audit core fit `1/64` of the level budget. -/
lemma small_stages_le (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V) :
    (6 * k : ℝ) + 45000 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  rw [levelWorkBudget_eq_budgetA]
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (60000000000 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; exact hCw
  have hA0 : 0 ≤ A := by linarith
  have h1 : 60000000000 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **Specification of the tail pipeline.** For `C_w ≥ C_w_f5_probe`, at the genuine root, with
the facts that the refinement needs (`ZeroMErrHyp`) and the loop invariant of the children, suppose
that the middle stage returns, within `1/64` of the level budget, an outcome with `AuditPost` or a
value meeting `P`, and that the callbacks of such a value are valid on every state with no
compression error that meets the probe's hypotheses. Then the pipeline returns an outcome with
`AuditPost` within `20/64` of the level budget. -/
theorem rootPipe_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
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
    {α : Type} (mid : MidStage n K k α) (cbOf : CbOf n K k α)
    (P : α → DensePrelimState n K k → DenseAuditExtData n K k →
      (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) → Prop)
    (hmid : ∀ st ext steps recut, RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
      (∀ i, st.bErr i = 0) →
      SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
        (∀ x, o = .inr x → P x st ext steps recut)) (mid st ext steps recut))
    (hcb : ∀ x st ext steps recut, RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
      (∀ i, st.bErr i = 0) → P x st ext steps recut →
      (cbOf x st ext steps recut).Valid C_w j₀ V inp blk r.v2 st ext steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (rootPipe rec blk inp r mid cbOf) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := one_le_A hinp
  unfold rootPipe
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
  refine (runProbeAndF5_spec hCw hh (hcb x st ext _ recut hh hZ.bErr0 (hx2 x rfl))).mono
    fun out m₄ ⟨hm₄, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end Pipe

/-! ## Part 5: What every exit of a root tail knows

The tails run the probe with the precision of Section G.4, `t = N^{-83}` and `e_* = N^{-996}`,
on the refined state, whose compression error is `0`. So the private-price exit of Lemma D.1 is
never called: a funded attaining row has a positive demand, which would have to be its compression
error `0` (`fit_absurd`). An auxiliary demand that is `0` in every row cannot be funded either
(`aux_absurd`). At the calibrated exit, every row's demand is unfunded at the trigger `t`, i.e.
`K_tax D_a < t c_a` with `c_a` the row's value of the retained reserve. This value is at most the
reserve value `c_a^0` that the preliminary stage recorded (`cV_le_c0`), and
`t / K_tax = N^{-1328} = t_F`. So every demand is below `t_F c_a^0` (`unfunded_le_tF`), which the
signed pairs of the windows and the one-piece regime exceed. -/

section ExitFacts

open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys RunHyp ProbeCallbacks PSmallECtx
  PFunded demP demOf DtOf le_demOf_D le_demOf_aux)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData mkF5Data)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos optSet)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (layReserve)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k}
  {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {cb : ProbeCallbacks n K k}

/-- **No funded compression error at the root.** -/
lemma fit_absurd (hb0 : ∀ i, st.bErr i = 0) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hF : PFunded V inp st cb res u D) (h : st.bErr u = demP st res cb u) :
    False := by
  have h1 := hF.1
  rw [← h, hb0 u] at h1
  exact lt_irrefl 0 h1

/-- **No funded auxiliary demand when there is none.** -/
lemma aux_absurd (h0 : ∀ i, cb.aux_p i = 0) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hF : PFunded V inp st cb res u D) (h : cb.aux_p u = demP st res cb u) :
    False := by
  have h1 := hF.1
  rw [← h, h0 u] at h1
  exact lt_irrefl 0 h1

lemma aux_le_demP (res : OracleDenseF5Probe.RecutProbeRes k) (i : Fin k) :
    cb.aux_p i ≤ demP st res cb i := le_demOf_aux i

lemma extra_le_demP (res : OracleDenseF5Probe.RecutProbeRes k) (i : Fin k) :
    cb.extraD i ≤ demP st res cb i :=
  (le_max_right (res.D_tr i) (cb.extraD i)).trans
    (le_demOf_D (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) i)

/-- A reserve of a valid state is worth at most the recorded reserve value. -/
lemma mval_layReserve_le (hst : st.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    inp.mval V i (optSet (layReserve st a)) ≤ st.c0 i := by
  refine le_trans ?_ (hst.reserve_le_c0 a i)
  unfold optSet layReserve
  apply (V (inp.reader i)).val_mono
  cases h : (st.layout a).reserve with
  | nil => simp
  | cons S rest =>
      simp only [List.head?_cons, Option.toList_some, TK.slotListSet_cons, TK.slotListSet_nil,
        Set.union_empty]
      exact Set.subset_union_left

/-- **The retained reserve is worth at most the recorded reserve value** at an exit after close
shares. -/
lemma cV_le_c0 (hr : r.Valid j₀ V inp) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D) (a : Fin k) :
    D.cV a ≤ r.st.c0 a := by
  obtain ⟨_, _, _, _, hd⟩ := hctx.data
  obtain ⟨G', xR, -, -, -, hC, -, -⟩ := hctx.extra
  rw [hctx.cV_eq a, hC, hd]
  exact mval_layReserve_le hr.st_valid _ a

/-- `t / K_tax = t_F`: `N^{-83} N^{-1245} = N^{-1328}`. -/
lemma t_div_Ktax (k : ℕ) : ypow k 83 * (KtaxF k)⁻¹ = OracleDenseFineNeutral.tF k := by
  unfold KtaxF OracleDenseFineNeutral.tF
  rw [inv_inv, ← OracleDensePrelimV2.ypow_eq_yp]
  exact (OracleDenseAuditF5.ypow_add' k (by norm_num)).symm

/-- **An unfunded demand is below `t_F` times the recorded reserve value.** -/
lemma unfunded_le_tF (hk : 1 ≤ k) {x cV c : ℝ} (hcV : cV ≤ c)
    (h : KtaxF k * x < ypow k 83 * cV) : x < OracleDenseFineNeutral.tF k * c := by
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  have e := t_div_Ktax k
  have h1 : x < ypow k 83 * cV * (KtaxF k)⁻¹ := by
    rw [lt_mul_inv_iff₀ hK]; linarith [mul_comm (KtaxF k) x]
  have h2 : ypow k 83 * cV * (KtaxF k)⁻¹ = OracleDenseFineNeutral.tF k * cV := by
    rw [← e]; ring
  have htF : 0 ≤ OracleDenseFineNeutral.tF k := by
    unfold OracleDenseFineNeutral.tF; exact (OracleDenseC2Prelim.yp_pos hk _).le
  nlinarith

end ExitFacts

/-! ## Part 6: The callbacks of a root tail and the funded exchange

At the root, every tail hands the probe the same constants and three kinds of exits. The
private-price exit is never called (`fit_absurd`), and we give it the default outcome. The
exchange of a funded signed transfer demand is the job of `RootFundedExchRunner`. It receives the
witness of every extra demand: two slots of equal reference value inside two different special
slots of the stock, which are whole at the depot of the retained layout (`ExtraOK`). The low and
high windows of Appendix E produce such witnesses. -/

section Callbacks

open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys RunHyp ProbeCallbacks PSmallECtx
  PFunded demP DtOf)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom depot₀)

variable {n K k : ℕ}

/-- **The witnesses of the extra demands.** Every positive extra demand of row `i` is at most
`N^5` times row `i`'s separation of two slots `X ⊆ H₁`, `Y ⊆ H₂` of equal reference value, where
`H₁ ≠ H₂` are special slots of the stock, whole at the depot of the layout opposite to the extra
demand's layout. -/
def ExtraOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2) (xw : Fin k → CakeSlot × CakeSlot) : Prop :=
  ∀ i, 0 < extraD i → ∃ s₁ s₂ : Fin 8, s₁ ≠ s₂ ∧
    (xw i).1.toSet ⊆ (atom r.lay.S (.sp s₁)).toSet ∧ (xw i).2.toSet ⊆ (atom r.lay.S (.sp s₂)).toSet ∧
    atom r.lay.S (.sp s₁) ∈ (r.st.layout (extraLay i).rev).placed (depot₀ inp) ∧
    atom r.lay.S (.sp s₂) ∈ (r.st.layout (extraLay i).rev).placed (depot₀ inp) ∧
    inp.mval V inp.r_ref (xw i).1.toSet = inp.mval V inp.r_ref (xw i).2.toSet ∧
    extraD i ≤ N_prec k ^ 5 * |inp.mval V i (xw i).1.toSet - inp.mval V i (xw i).2.toSet|

/-- **The constants and demands of a root tail's callbacks**: the precision of Section G.4, and
auxiliary and extra demands that are nonnegative and fit the anchor. -/
structure RootCbOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (cb : ProbeCallbacks n K k) : Prop where
  mode_t : cb.mode_t = ypow k 83
  mode_eStar : cb.mode_eStar = ypow k 996
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)

/-- **The funded exchange of a signed transfer demand at the root** (Proposition 3.3.4 after close
shares on a small held chart). It receives the refined state, its records, the recut grants, the
callbacks (whose demands decide the attaining row and the retained layout) and the witnesses of
the extra demands. Whenever the runner calls it, it returns an outcome with the guarantee of the
audit within `(4/64)` of the level budget. -/
structure RootFundedExchRunner where
  C_w_exch : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
    PrelimV2Ready n K k → DensePrelimState n K k → DenseAuditExtData n K k →
    (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) → ProbeCallbacks n K k →
    (Fin k → CakeSlot × CakeSlot) → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_exch ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ProbeCallbacks n K k) (xw : Fin k → CakeSlot × CakeSlot),
    j₀ = inp.j → RunHyp C_w j₀ V inp blk r st ext steps recut → (∀ i, st.bErr i = 0) →
    RootCbOK V inp cb → ExtraOK V inp r cb.extraD cb.extraLay xw →
    ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
      PFunded V inp st cb res u D → cb.aux_p u ≠ demP st res cb u →
      st.bErr u ≠ demP st res cb u → DtOf res cb.extraD u = demP st res cb u →
      SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (run blk inp r st ext steps recut cb xw D u)

/-- **The callbacks of a root tail** with the precision of Section G.4. The auxiliary exit and the
exchange are attached afterwards (`withRuns`), since they receive the callbacks themselves. -/
noncomputable def rootCb (inp : EnclosedLevelInput n K k) (aux_p extraD : Fin k → ℝ)
    (extraLay : Fin k → Fin 2) (runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k))
    (runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)) : ProbeCallbacks n K k where
  mode_t := ypow k 83
  mode_eStar := ypow k 996
  aux_p := aux_p
  extraD := extraD
  extraLay := extraLay
  defaultDst := 0
  runAux := runAux
  runFit := fun _ _ => .pure (nilOut inp)
  runExch := fun _ _ => .pure (nilOut inp)
  runCal := runCal

/-- The callbacks with the auxiliary exit `fa cb` and the exchange `fe cb` attached. -/
def withRuns (cb : ProbeCallbacks n K k)
    (fa fe : ProbeCallbacks n K k → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)) :
    ProbeCallbacks n K k :=
  { cb with runAux := fa cb, runExch := fe cb }

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type} [DecidableEq β] {blk : Fin k → β}

/-- Attaching the exits changes no demand, so the context of an exit carries over. -/
lemma psmall_withRuns {cb : ProbeCallbacks n K k}
    {fa fe : ProbeCallbacks n K k → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)}
    {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {D : SmallEData k}
    (h : PSmallECtx C_w j₀ V inp r st ext steps recut (withRuns cb fa fe) res u D) :
    PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D :=
  ⟨h.ctx, h.probe, h.hyp, h.data, h.sem, h.extra, h.cV_eq, h.RV_eq, h.smallE⟩

lemma ypow996_le_eighth (hk : 1 ≤ k) : ypow k 996 ≤ 1 / 8 := by
  have h1 := OracleDenseAuditF5.ypow_anti hk (show 1 ≤ 996 by norm_num)
  have h2 := OracleDenseAuditF5.ypow_one_le hk
  linarith

/-- **The callbacks of a root tail are valid**, when the auxiliary exit and the calibrated exit
meet their obligations: the private-price exit is never called, and the exchange is the funded
exchange runner. -/
theorem withRuns_valid {cb : ProbeCallbacks n K k} (hok : RootCbOK V inp cb)
    (hb0 : ∀ i, st.bErr i = 0) (X : RootFundedExchRunner) (hCx : X.C_w_exch ≤ C_w)
    (hroot : j₀ = inp.j) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    {xw : Fin k → CakeSlot × CakeSlot} (hxw : ExtraOK V inp r cb.extraD cb.extraLay xw)
    {fa : ProbeCallbacks n K k → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)}
    (haux : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
      PFunded V inp st cb res u D → cb.aux_p u = demP st res cb u →
      SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (fa cb D u))
    (hcal : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
      (∀ a, KtaxF k * demP st res cb a < cb.mode_t * D.cV a) →
      SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (cb.runCal D)) :
    (withRuns cb fa fun c => X.run blk inp r st ext steps recut c xw).Valid C_w j₀ V inp blk r st
      ext steps recut := by
  have hk : 1 ≤ k := le_trans (by norm_num) hh.inp_valid.two_le_k
  refine ⟨?_, ?_, ?_, hok.aux_nonneg, hok.aux_le, hok.extra_nonneg, hok.extra_le,
    fun res u D h1 h2 h3 => haux res u D (psmall_withRuns h1) h2 h3,
    fun res u D _ h2 _ h4 => (fit_absurd hb0 h2 h4).elim,
    fun res u D h1 h2 h3 h4 h5 => X.spec C_w hCx V j₀ inp blk r st ext steps recut cb xw hroot hh
      hb0 hok hxw res u D (psmall_withRuns h1) h2 h3 h4 h5,
    fun res u D h1 h2 => hcal res u D (psmall_withRuns h1) h2⟩
  · show ypow k 83 ≤ cb.mode_t
    rw [hok.mode_t]
  · show ypow k 996 ≤ cb.mode_eStar
    rw [hok.mode_eStar]
  · show cb.mode_eStar ≤ 1 / 8
    rw [hok.mode_eStar]
    exact ypow996_le_eighth hk

end Callbacks

/-! ## Part 7: The one-piece tail

In the one-piece regime, the auxiliary demand of row `i` is its arm difference `|v_i(P) - v_i(Q)|`
on the pair `s₀`, read from the recorded arm readings without a query. The demand check of the
regime has passed in every row, so these demands fit the anchor (`opCb_ok`). If the probe ends at
the calibrated exit, every demand is below `t_F` times the reserve, which the regime's witness of
Section E.3 exceeds (`op_cal_absurd`). The exchange runs as in every tail, and a funded auxiliary
demand goes to the one-piece exit of Sections E.4 and F.5 (`RootOPAuxRunner`). -/

section OnePieceTail

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC pairD_eq opAux)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig auxAll)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (onePiece_unfunded_absurd_G4)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys RunHyp ProbeCallbacks PSmallECtx
  PFunded demP DtOf)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- **The funded one-piece exit at the root** (Sections E.4 and F.5): a funded auxiliary demand of
the one-piece regime on the pair `s₀` and the heads `J`. Whenever the runner calls it, it returns
an outcome with the guarantee of the audit within `(4/64)` of the level budget. -/
structure RootOPAuxRunner where
  C_w_aux : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
    (r : FinePrelimReady n K k) → Fin r.v2.lay.S.numForeground → Finset (Fin k) →
    DensePrelimState n K k → DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → ProbeCallbacks n K k → SmallEData k → Fin k →
    RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_aux ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k))
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ProbeCallbacks n K k),
    j₀ = inp.j → inp.j ≤ GlobalComplexity.levelsH K →
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) →
    r.Valid j₀ V inp → r.v2.lay.S.kind = .fine → OPReg inp r s₀ J → ¬ AuxAllBig r s₀ →
    RunHyp C_w j₀ V inp blk r.v2 st ext steps recut → (∀ i, st.bErr i = 0) →
    RootCbOK V inp cb → (∀ i, cb.aux_p i = |pairD r s₀ i|) → (∀ i, cb.extraD i = 0) →
    ∀ res u D, PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D →
      PFunded V inp st cb res u D → cb.aux_p u = demP st res cb u →
      SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (run blk inp r s₀ J st ext steps recut cb D u)

/-- The callbacks of the one-piece tail before its exits are attached. -/
noncomputable def opCb (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) : ProbeCallbacks n K k :=
  rootCb inp (fun i => |pairD r s₀ i|) (fun _ => 0) (fun _ => 0) (fun _ _ => .pure (nilOut inp))
    fun _ => .pure (nilOut inp)

/-- **The one-piece tail**: the pipeline with no middle stage, and the one-piece exit and the
exchange attached to the callbacks. -/
noncomputable def rootOpTail (X : RootFundedExchRunner) (A : RootOPAuxRunner) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  rootPipe rec blk inp r (α := Unit) (fun _ _ _ _ => .pure (.inr ())) fun _ st ext steps recut =>
    withRuns (opCb inp r s₀) (fun c => A.run blk inp r s₀ J st ext steps recut c)
      fun c => X.run blk inp r.v2 st ext steps recut c fun _ => (inp.W_slot, inp.W_slot)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The demands of the one-piece tail fit the anchor** when no row's demand is large. -/
lemma opCb_ok (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {s₀ : Fin r.v2.lay.S.numForeground}
    (hbig : ¬ AuxAllBig r s₀) : RootCbOK V inp (opCb inp r s₀) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hFm := Fm_pos hk
  refine ⟨rfl, rfl, fun i => abs_nonneg _, fun i => ?_, fun _ => le_rfl, fun i => ?_⟩
  · have h := not_lt.mp fun h' => hbig ⟨i, h'⟩
    show KtaxF k * |pairD r s₀ i| ≤ _
    have hsv : 0 < r.v2.full.sv i := by rw [hr.v2.sv_eq]; exact hinp.mval_pos i
    unfold auxAll at h
    rw [← mul_div_assoc, div_le_iff₀ hsv] at h
    rw [← hr.v2.sv_eq, le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    nlinarith
  · show KtaxF k * 0 ≤ _
    have := hinp.mval_pos i
    rw [mul_zero]; positivity

/-- **The one-piece regime is out of reach of the calibrated exit of the tail.** At that exit
every arm difference is below `t_F` times the reserve value, while some reader of a head reads
more than `e_out` times it. -/
theorem op_cal_absurd (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (hreg : OPReg inp r s₀ J) {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {cb : ProbeCallbacks n K k} (haux : ∀ i, cb.aux_p i = |pairD r s₀ i|)
    (hmt : cb.mode_t = ypow k 83) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D)
    (hcal : ∀ a, KtaxF k * demP st res cb a < cb.mode_t * D.cV a) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  have hJ : J.Nonempty := by
    rw [← Finset.card_pos, hreg.card]
    have := OracleDenseFineRootComplete.thousand_le_dLev hinp hdense
    unfold OracleDensePrelim.dLev at this
    omega
  refine onePiece_unfunded_absurd_G4 hinp hr hreg hJ fun i => ?_
  have hsv : 0 < r.v2.full.sv i := by rw [hr.v2.sv_eq]; exact hinp.mval_pos i
  have h1 : KtaxF k * |pairD r s₀ i| < ypow k 83 * D.cV i := by
    rw [← haux i, ← hmt]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (aux_le_demP res i) hK.le) (hcal i)
  have h2 := unfunded_le_tF hk (cV_le_c0 hr.v2 hctx i) h1
  have h3 : opAux inp r s₀ J i * r.v2.full.sv i ≤ |pairD r s₀ i| := by
    unfold opAux
    split_ifs
    · rw [div_mul_cancel₀ _ hsv.ne']
    · rw [zero_mul]; exact abs_nonneg _
  have h4 := abs_nonneg (pairD r s₀ i)
  show _ ≤ 2 * OracleDenseFineNeutral.tF k * r.v2.st.c0 i
  nlinarith

/-- **Specification of the one-piece tail.** In the one-piece regime with no large demand, the tail
returns an outcome with the guarantee of the audit within `20/64` of the level budget, when the
exchange and the one-piece exit meet their obligations. -/
theorem rootOpTail_spec (hCw : C_w_f5_probe ≤ C_w) (X : RootFundedExchRunner)
    (hCx : X.C_w_exch ≤ C_w) (A : RootOPAuxRunner) (hCa : A.C_w_aux ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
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
      AuditPost C_w V inp blk out) (rootOpTail X A rec blk inp r s₀ J) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hok := opCb_ok hinp hr hbig
  unfold rootOpTail
  refine rootPipe_spec hCw hinp hdense hroot rec blk hBb hb hcontig hrec hr hz hcls _ _
    (fun _ _ _ _ _ => True) (fun st ext steps recut _ _ => .pure ⟨?_, (fun out h => nomatch h),
      fun _ _ => trivial⟩) fun x st ext steps recut hh hb0 _ => ?_
  · simp only [Nat.cast_zero]; positivity
  refine withRuns_valid hok hb0 X hCx hroot hh (fun i h => absurd h (lt_irrefl 0)) ?_ ?_
  · intro res u D h1 h2 h3
    exact A.spec C_w hCa V j₀ inp blk r s₀ J st ext steps recut _ hroot hdense hedges hr hfine hreg
      hbig hh hb0 hok (fun _ => rfl) (fun _ => rfl) res u D h1 h2 h3
  · intro res u D h1 h2
    exact (op_cal_absurd hinp hdense hr hreg (fun _ => rfl) rfl h1 h2).elim

end OnePieceTail

/-! ### What the funded one-piece exit learns

At the funded exit of the one-piece tail the anchor funds every row's demand, so it funds every
row's arm difference (`op_fund_all`). The regime's witness `w` reads a difference above
`e_out c_w = N^{-747} c_w`, so the anchor exceeds `c_w / N^{498}` in her row. The shares of the
reserve and of the anchor agree up to `g_gap` in all rows, and the held chart is at most `e_*` of
every account. So the anchor holds more than half of every account, and every row's reserve is at
most `(N^{-498} + N^{-3652})` times her value of the anchor (`op_bank_ratio`), which is the bank
ratio that `OracleDenseFineRootComplete.rootOnePiece_done` asks for. At fine stock the retained
reserve is `C_0`, which every row values at exactly her recorded reserve value (`cV_eq_resC`). -/

section OnePieceFacts

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eOut bankRatio)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (ProbeCallbacks PSmallECtx demP)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti ypow_add' ypow_succ_le
  ypow_one_le gGap optSet effVal_zeroStat)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k} {st : DensePrelimState n K k}
  {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {cb : ProbeCallbacks n K k}

/-- **The anchor funds every row's demand** at an exit after close shares. -/
lemma fund_all {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {D : SmallEData k}
    (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D) (a : Fin k) :
    KtaxF k * demP st res cb a ≤ D.RV a := by
  obtain ⟨_, _, _, _, hd⟩ := hctx.data
  obtain ⟨G', xR, -, -, -, -, -, hf⟩ := hctx.extra
  have h := hf a
  rw [hd] at h
  rw [hctx.RV_eq a]
  exact h

/-- **The anchor funds every row's arm difference** at an exit of the one-piece tail. -/
lemma op_fund_all {s₀ : Fin r.v2.lay.S.numForeground} (haux : ∀ i, cb.aux_p i = |pairD r s₀ i|)
    (hk : 1 ≤ k) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {D : SmallEData k}
    (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D) (a : Fin k) :
    KtaxF k * |pairD r s₀ a| ≤ D.RV a := by
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  rw [← haux a]
  exact (mul_le_mul_of_nonneg_left (aux_le_demP res a) hK.le).trans (fund_all hctx a)

/-- **At fine stock the retained reserve is worth the recorded reserve value.** -/
lemma cV_eq_resC (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {D : SmallEData k}
    (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D) (a : Fin k) :
    D.cV a = resC r a := by
  obtain ⟨_, _, _, _, hd⟩ := hctx.data
  obtain ⟨G', xR, -, -, -, hC, -, -⟩ := hctx.extra
  rw [hctx.cV_eq a, hC, hd]
  show inp.mval V a (optSet (OracleDenseG3F5Bridge.layReserve r.v2.st _)) = r.v2.st.c0 a
  rw [OracleDenseCompCalExit.layReserve_ready hr, ite_eq_right (by rw [hfine]; decide),
    hr.v2.c0_eq, OracleDenseFinePrelim.bVal_eq_r hinp hr.v2 a,
    div_mul_cancel₀ _ (hinp.mval_pos a).ne']
  simp [optSet, TK.slotListSet_singleton]

/-- The arithmetic of the bank ratio: shares that agree up to `g`, a small held chart, and a row
`w` whose reserve is below `y` times her anchor. -/
lemma bank_ratio_arith {y e g U s c R Uw cw Rw : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 1000)
    (he : e ≤ 1 / 1000) (hg0 : 0 ≤ g) (hg : g ≤ 1 / 1000) (hU : 0 < U) (hUw : 0 < Uw)
    (hUeq : U = s + c + R) (hs : s ≤ e * U) (hcw : cw < y * Rw)
    (hc : |c / U - cw / Uw| < g) (hR : |R / U - Rw / Uw| < g) : c ≤ (y + 4 * g) * R := by
  set p := cw / Uw with hp
  set q := Rw / Uw with hq
  have hpq : p ≤ y * q := by
    rw [hp, hq, ← mul_div_assoc, div_le_div_iff_of_pos_right hUw]; exact hcw.le
  have h1 : c / U < p + g := by have := (abs_lt.mp hc).2; linarith
  have h2 : q < R / U + g := by have := (abs_lt.mp hR).1; linarith
  have h1' : c < (p + g) * U := by rwa [div_lt_iff₀ hU] at h1
  have h2' : q * U < R + g * U := by
    have := mul_lt_mul_of_pos_right h2 hU
    rwa [add_mul, div_mul_cancel₀ _ hU.ne'] at this
  have h3 : c < y * R + (y + 1) * g * U := by nlinarith
  have h4 : (1 + y) * R > (1 - e - (y + 1) * g) * U := by linarith
  have hcoef : 99 / 100 ≤ 1 - e - (y + 1) * g := by nlinarith
  have h4' : 99 / 100 * U ≤ (1 - e - (y + 1) * g) * U := mul_le_mul_of_nonneg_right hcoef hU.le
  have hR0 : 0 < R := by
    by_contra hneg
    push Not at hneg
    have : (1 + y) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have h4'' : (1 + y) * R ≤ 1001 / 1000 * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have h5 : U ≤ 2 * R := by linarith
  have hgR : 0 ≤ g * R := mul_nonneg hg0 hR0.le
  have h6a : (y + 1) * g * U ≤ (y + 1) * g * (2 * R) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h6b : y * (g * R) ≤ 1 * (g * R) := mul_le_mul_of_nonneg_right (by linarith) hgR
  have h6 : (y + 1) * g * U ≤ 4 * g * R := by nlinarith
  nlinarith

/-- **The bank ratio of the funded one-piece exit** (equation (2942) of the paper): every row's
reserve is at most `(N^{-498} + N^{-3652})` times her value of the anchor. -/
theorem op_bank_ratio (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) {s₀ : Fin r.v2.lay.S.numForeground}
    {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J) (haux : ∀ i, cb.aux_p i = |pairD r s₀ i|)
    (hes : cb.mode_eStar = ypow k 996) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D)
    (i : Fin k) : resC r i ≤ bankRatio k * D.RV i := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  -- the witness of the regime
  obtain ⟨h, hh⟩ : J.Nonempty := by
    rw [← Finset.card_pos, hreg.card]
    have := OracleDenseFineRootComplete.thousand_le_dLev hinp hdense
    unfold OracleDensePrelim.dLev at this
    omega
  obtain ⟨w, -, hw⟩ := hreg.large h hh
  -- the anchor exceeds `c_w / N^{498}` in her row
  have hfw := op_fund_all haux hk hctx w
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

/-- **The attaining row of a funded auxiliary demand reads exactly `K_tax` times her arm
difference on the anchor.** -/
lemma op_attain {s₀ : Fin r.v2.lay.S.numForeground} (haux : ∀ i, cb.aux_p i = |pairD r s₀ i|)
    {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {D : SmallEData k}
    (hF : OracleDenseF5ProbeBridge.PFunded V inp st cb res u D)
    (hu : cb.aux_p u = demP st res cb u) : D.RV u = KtaxF k * |pairD r s₀ u| := by
  rw [hF.2.1, ← hu, haux u]

end OnePieceFacts

/-! ## Part 8: The cycle tail on a signed pair of the low window

The low window returned a signed pair `(X, Y)` of angle `x`: `X` lies in `W_0`, `Y` in the
calibration prefix `Z`, both are worth the same to the reference buyer, and the witness `w = w_x`
separates them by at least `e_in c_w / 8`. We want this separation to be paid for. So, the witness
reads both slots once more (two queries), and her separation becomes her extra transfer demand,
with `W_0` and the calibration host as the hosts of its witness (`witCb`). Both are whole at the
depot of layout `1`, while `W_0` is the working slot of layout `0`, so the extra demand belongs
to layout `0` (`wit_extraOK`). If the probe ends at the calibrated exit, the witness's demand is
below `t_F c_w`, far below `e_in c_w / 8` (`wit_cal_absurd`). There is no auxiliary demand, and the
exchange runs as in every tail. -/

section WitTail

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost root_Z_sub)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eIn lowWit_unfunded_absurd)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys RunHyp ProbeCallbacks PSmallECtx
  PFunded demP DtOf)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm Fm_pos readSlotIn readSlotIn_spec)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom depot₀)

variable {n K k : ℕ}

/-- The middle stage of the low-window tail: the witness `w` reads both slots of the pair. -/
noncomputable def witMid (inp : EnclosedLevelInput n K k) (w : Fin k) (X Y : CakeSlot) :
    MidStage n K k (ℝ × ℝ) :=
  fun _ _ _ _ => (readSlotIn (inp.reader w) X).bind fun vx =>
    (readSlotIn (inp.reader w) Y).map fun vy => .inr (vx, vy)

/-- The callbacks of the low-window tail before the exchange is attached: no auxiliary demand, and
the witness's separation `|v_w(X) - v_w(Y)|` as her extra demand of layout `0`. -/
noncomputable def witCb (inp : EnclosedLevelInput n K k) (w : Fin k) (v : ℝ × ℝ) :
    ProbeCallbacks n K k :=
  rootCb inp (fun _ => 0) (fun i => if i = w then |v.1 - v.2| else 0) (fun _ => 0)
    (fun _ _ => .pure (nilOut inp)) fun _ => .pure (nilOut inp)

/-- **The low-window tail** on the signed pair `(X, Y)` of the witness `w`. -/
noncomputable def rootWitTail (X : RootFundedExchRunner) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (w : Fin k)
    (XS YS : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  rootPipe rec blk inp r (witMid inp w XS YS) fun v st ext steps recut =>
    withRuns (witCb inp w v) (fun c => c.runAux)
      fun c => X.run blk inp r.v2 st ext steps recut c fun _ => (XS, YS)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- The readings of the middle stage are exact, within two queries. -/
lemma witMid_spec (inp : EnclosedLevelInput n K k) (w : Fin k) (X Y : CakeSlot)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree.Spec V (fun o => ∃ v, o = .inr v ∧ v.1 = inp.mval V w X.toSet ∧
      v.2 = inp.mval V w Y.toSet) 2 (witMid inp w X Y st ext steps recut) := by
  unfold witMid
  refine (readSlotIn_spec V _ X).bind (q₂ := 1) fun vx hx => ?_
  refine (readSlotIn_spec V _ Y).map fun vy hy => ?_
  exact ⟨(vx, vy), rfl, hx, hy⟩

/-- **The demands of the low-window tail fit the anchor**, since the low window's verdict already
fits the witness's separation. -/
lemma witCb_ok (hr : r.Valid j₀ V inp) {w : Fin k} {X Y : CakeSlot} {v : ℝ × ℝ}
    (hv : v.1 = inp.mval V w X.toSet ∧ v.2 = inp.mval V w Y.toSet)
    (hfit : KtaxF k * |inp.mval V w X.toSet - inp.mval V w Y.toSet| ≤
      Fm k / (200 * k) * r.v2.full.sv w) (hinp : inp.Valid j₀ V) :
    RootCbOK V inp (witCb inp w v) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨rfl, rfl, fun _ => le_rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · show KtaxF k * 0 ≤ _
    have := hinp.mval_pos i
    have := Fm_pos hk
    rw [mul_zero]; positivity
  · show 0 ≤ if i = w then |v.1 - v.2| else 0
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  · show KtaxF k * (if i = w then |v.1 - v.2| else 0) ≤ _
    split_ifs with h
    · subst h
      rw [hv.1, hv.2]
      rw [hr.v2.sv_eq] at hfit
      rw [div_mul_eq_mul_div] at hfit
      exact hfit
    · have := hinp.mval_pos i
      have := Fm_pos hk
      rw [mul_zero]; positivity

/-- The calibration host is the special slot `7`. -/
lemma zHost_eq (r : FinePrelimReady n K k) : zHost r = atom r.v2.lay.S (.sp 7) := rfl

/-- The special slots `0`, `2` and `7` are whole at the depot of layout `1`. -/
lemma sp_mem_placed1 (hr : r.Valid j₀ V inp) {s : Fin 8} (hs : s = 0 ∨ s = 2 ∨ s = 7) :
    atom r.v2.lay.S (.sp s) ∈ (r.v2.st.layout 1).placed (depot₀ inp) := by
  rw [hr.v2.placed_eq 1, ← hr.v2.lay_d]
  refine OracleDensePrelimV2.held_mem_placed ?_
  rcases hs with rfl | rfl | rfl <;> rfl

/-- **The witness of the extra demand** lies in `W_0` and the calibration host, whole at the depot
of layout `1`. -/
lemma wit_extraOK (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res) {w : Fin k}
    {X Y : CakeSlot} (hX : X.toSet ⊆ (W0 r).toSet) (hY : Y.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet) {v : ℝ × ℝ}
    (hv : v.1 = inp.mval V w X.toSet ∧ v.2 = inp.mval V w Y.toSet) :
    ExtraOK V inp r.v2 (witCb inp w v).extraD (witCb inp w v).extraLay fun _ => (X, Y) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  intro i hi
  have hiw : i = w := by
    by_contra h
    have : (witCb inp w v).extraD i = 0 := ite_eq_right h
    rw [this] at hi
    exact lt_irrefl 0 hi
  subst hiw
  refine ⟨0, 7, by decide, hX, ?_, sp_mem_placed1 hr (Or.inl rfl),
    sp_mem_placed1 hr (Or.inr (Or.inr rfl)), heq, ?_⟩
  · rw [← zHost_eq]
    exact hY.trans (root_Z_sub hr hfine hres)
  · show (if i = i then |v.1 - v.2| else 0) ≤ _
    rw [ite_eq_left rfl, hv.1, hv.2]
    have hN : (1 : ℝ) ≤ N_prec k ^ 5 := by
      have : (1 : ℝ) ≤ N_prec k := by
        unfold N_prec
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact one_le_pow₀ this
    have := abs_nonneg (inp.mval V i X.toSet - inp.mval V i Y.toSet)
    nlinarith

/-- **A signed pair of the low window is out of reach of the calibrated exit of the tail.** -/
theorem wit_cal_absurd (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) {w : Fin k} {X Y : CakeSlot}
    (hgap : eIn k * resC r w / 8 ≤ inp.mval V w X.toSet - inp.mval V w Y.toSet)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {cb : ProbeCallbacks n K k}
    (hext : |inp.mval V w X.toSet - inp.mval V w Y.toSet| ≤ cb.extraD w)
    (hmt : cb.mode_t = ypow k 83) {res : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (hctx : PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res u D)
    (hcal : ∀ a, KtaxF k * demP st res cb a < cb.mode_t * D.cV a) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  have hc : 0 < resC r w := by
    show 0 < r.v2.st.c0 w
    rw [hr.v2.c0_eq]
    exact mul_pos (hpos w) (hinp.mval_pos w)
  have h1 : KtaxF k * demP st res cb w < ypow k 83 * D.cV w := by rw [← hmt]; exact hcal w
  have h2 := unfunded_le_tF hk (cV_le_c0 hr.v2 hctx w) h1
  have h3 : |inp.mval V w X.toSet - inp.mval V w Y.toSet| ≤ demP st res cb w :=
    hext.trans (extra_le_demP res w)
  have htF : 0 ≤ OracleDenseFineNeutral.tF k := by
    unfold OracleDenseFineNeutral.tF; exact (OracleDenseC2Prelim.yp_pos hk _).le
  refine lowWit_unfunded_absurd hk hc hgap le_rfl ?_
  show _ ≤ 2 * OracleDenseFineNeutral.tF k * r.v2.st.c0 w
  have : OracleDenseFineNeutral.tF k * r.v2.st.c0 w ≤ 2 * OracleDenseFineNeutral.tF k *
      r.v2.st.c0 w := by
    have : 0 ≤ OracleDenseFineNeutral.tF k * r.v2.st.c0 w := mul_nonneg htF hc.le
    linarith
  linarith

end WitTail

section WitTailSpec

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eIn)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp ProbeCallbacks)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (Fm)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k}

/-- Two queries fit `1/64` of the level budget. -/
lemma two_le_budget (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V) :
    ((2 : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have h := small_stages_le hCw hinp
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hinp.two_le_k
  push_cast
  linarith

/-- **Specification of the low-window tail.** For a signed pair of the low window, the tail returns
an outcome with the guarantee of the audit within `20/64` of the level budget, when the exchange
meets its obligation. -/
theorem rootWitTail_spec (hCw : C_w_f5_probe ≤ C_w) (X : RootFundedExchRunner)
    (hCx : X.C_w_exch ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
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
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child) {w : Fin k} {XS YS : CakeSlot}
    (hX : XS.toSet ⊆ (W0 r).toSet) (hY : YS.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref XS.toSet = inp.mval V inp.r_ref YS.toSet)
    (hgap : eIn k * resC r w / 8 ≤ inp.mval V w XS.toSet - inp.mval V w YS.toSet)
    (hfit : KtaxF k * |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤
      Fm k / (200 * k) * r.v2.full.sv w) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (rootWitTail X rec blk inp r w XS YS) := by
  have h2 := two_le_budget hCw hinp
  unfold rootWitTail
  refine rootPipe_spec hCw hinp hdense hroot rec blk hBb hb hcontig hrec hr hz hcls _ _
    (fun v _ _ _ _ => v.1 = inp.mval V w XS.toSet ∧ v.2 = inp.mval V w YS.toSet)
    (fun st ext steps recut _ _ => (SpecDep.of_spec (witMid_spec inp w XS YS st ext steps recut)).mono
      fun o q ⟨⟨v, hv, h1, h2'⟩, hq⟩ => ⟨?_, ?_, ?_⟩) fun v st ext steps recut hh hb0 hv => ?_
  · exact le_trans (by exact_mod_cast hq) h2
  · intro out h; rw [hv] at h; exact nomatch h
  · intro v' h; rw [hv] at h; cases h; exact ⟨h1, h2'⟩
  have hext : |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤ (witCb inp w v).extraD w := by
    show _ ≤ if w = w then |v.1 - v.2| else 0
    rw [ite_eq_left rfl, hv.1, hv.2]
  refine withRuns_valid (witCb_ok hr hv hfit hinp) hb0 X hCx hroot hh
    (wit_extraOK hinp hr hfine hres hX hY heq hv) ?_ ?_
  · intro res' u D _ h2 h3
    exact (aux_absurd (fun _ => rfl) h2 h3).elim
  · intro res' u D h1 h2
    exact (wit_cal_absurd hinp hr hpos hgap hext rfl h1 h2).elim

end WitTailSpec

/-! ## Part 9: The cycle tail on passed low-window marks

When every interval passes the low window, the cycles of the regime still have to be oriented and
their nominated edges checked against the restored scores, which may produce a signed pair of the
high window (Section F.4). The cycle tail runs this check as the middle stage of the pipeline, and
the calibrated exit of the passed nominations after close shares (`RootPassRunner`). The check hands
the probe an extra demand for each row with its witness, which must fit the anchor and lie on
special slots of the stock, whole at the depot of the retained layout (`NomOK`). -/

section PassTail

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 CycleSites faceT)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eIn uFee LowPost LowOut)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp ProbeCallbacks PSmallECtx PFunded demP)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- What the nomination stage hands to the probe: an extra demand of each row, the layout of its
witness, and the witness. -/
structure NomOut (k : ℕ) where
  extraD : Fin k → ℝ
  extraLay : Fin k → Fin 2
  wit : Fin k → CakeSlot × CakeSlot

/-- The extra demands of the nomination stage are nonnegative, fit the anchor, and have witnesses
on special slots of the stock. -/
def NomOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (no : NomOut k) : Prop :=
  (∀ i, 0 ≤ no.extraD i) ∧
    (∀ i, KtaxF k * no.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)) ∧
    ExtraOK V inp r no.extraD no.extraLay no.wit

/-- **What the cycle tail knows after passed low-window marks**: the root entrance with
`heavyBuyer inp` as the reference buyer, the ready hand-off with fine stock, a passed calibration
and positive reserves, valid cycle sites, and the passed marks of the low window. -/
structure PassCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ) : Prop where
  root : j₀ = inp.j
  dense : inp.j ≤ GlobalComplexity.levelsH K
  edges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)
  href : inp.r_ref = OracleDensePrelim.heavyBuyer inp
  ready : r.Valid j₀ V inp
  fine : r.v2.lay.S.kind = .fine
  cal : r.v2.cal = some res
  passed : res.passed = true
  pos : ∀ i, 0 < r.v2.lay.S.bVal i
  good : D.Good inp (pairD r) (resC r)
  low : LowPost C_w V inp r.v2.full.sv (W0 r) res.Z D.wt
    (fun x => faceT inp r 0 (D.pr x) (D.wt x)) (fun x => faceT inp r 1 (D.pr x) (D.wt x))
    (uFee k) (eIn k) (resC r) (.pass mk hZ)

/-- The callbacks of the passed tail before the exchange is attached: no auxiliary demand, the
extra demands of the nomination stage, and the calibrated exit `runCal`. -/
noncomputable def passCb (inp : EnclosedLevelInput n K k) (no : NomOut k)
    (runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)) : ProbeCallbacks n K k :=
  rootCb inp (fun _ => 0) no.extraD no.extraLay (fun _ _ => .pure (nilOut inp)) runCal

/-- **The nomination stage and the calibrated exit of the passed cycle regime** (Sections F.4 and
F.5). The stage runs after the audit core on the refined state, within `1/64` of the level
budget, and returns an outcome with the guarantee of the audit or extra demands with witnesses. The
exit runs after close shares on a small held chart when every demand is unfunded, within `4/64` of
the level budget. -/
structure RootPassRunner where
  C_w_pass : ℝ
  nom : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
    (r : FinePrelimReady n K k) → CalibrationPrefixResult (Fin k) →
    (D : CycleSites k r.v2.lay.S.numForeground) → (Fin D.c₂ → ℝ × ℝ × ℝ) → ℝ →
    MidStage n K k (NomOut k)
  cal : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
    (r : FinePrelimReady n K k) → CalibrationPrefixResult (Fin k) →
    (D : CycleSites k r.v2.lay.S.numForeground) → (Fin D.c₂ → ℝ × ℝ × ℝ) → ℝ → NomOut k →
    DensePrelimState n K k → DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → SmallEData k → RWTree n (EnclosedLevelOutcome k)
  nom_spec : ∀ (C_w : ℝ), C_w_pass ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot),
    PassCtx C_w j₀ V inp r res D mk hZ → RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
    (∀ i, st.bErr i = 0) →
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
      (∀ no, o = .inr no → NomOK V inp r.v2 no)) (nom blk inp r res D mk hZ st ext steps recut)
  cal_spec : ∀ (C_w : ℝ), C_w_pass ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ)
    (no : NomOut k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ProbeCallbacks n K k),
    PassCtx C_w j₀ V inp r res D mk hZ → RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
    (∀ i, st.bErr i = 0) → NomOK V inp r.v2 no → RootCbOK V inp cb → (∀ i, cb.aux_p i = 0) →
    cb.extraD = no.extraD → cb.extraLay = no.extraLay → cb.defaultDst = 0 →
    ∀ res' u Dd, PSmallECtx C_w j₀ V inp r.v2 st ext steps recut cb res' u Dd →
      (∀ a, KtaxF k * demP st res' cb a < cb.mode_t * Dd.cV a) →
      SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (cal blk inp r res D mk hZ no st ext steps recut Dd)

/-- **The passed cycle tail**: the pipeline with the nomination stage as its middle stage, and the
calibrated exit and the exchange attached to the callbacks. -/
noncomputable def rootPassTail (X : RootFundedExchRunner) (Pr : RootPassRunner) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground)
    (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  rootPipe rec blk inp r (Pr.nom blk inp r res D mk hZ) fun no st ext steps recut =>
    withRuns (passCb inp no (Pr.cal blk inp r res D mk hZ no st ext steps recut))
      (fun c => c.runAux) fun c => X.run blk inp r.v2 st ext steps recut c no.wit

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma passCb_ok (hinp : inp.Valid j₀ V) {no : NomOut k} (hno : NomOK V inp r.v2 no)
    (f : SmallEData k → RWTree n (EnclosedLevelOutcome k)) : RootCbOK V inp (passCb inp no f) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨rfl, rfl, fun _ => le_rfl, fun i => ?_, hno.1, hno.2.1⟩
  show KtaxF k * 0 ≤ _
  have := hinp.mval_pos i
  have := Fm_pos hk
  rw [mul_zero]; positivity

/-- **Specification of the passed cycle tail**, when the nomination stage, the calibrated exit and
the exchange meet their obligations. -/
theorem rootPassTail_spec (hCw : C_w_f5_probe ≤ C_w) (X : RootFundedExchRunner)
    (hCx : X.C_w_exch ≤ C_w) (Pr : RootPassRunner) (hCp : Pr.C_w_pass ≤ C_w)
    (hinp : inp.Valid j₀ V)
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
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    {res : CalibrationPrefixResult (Fin k)} {D : CycleSites k r.v2.lay.S.numForeground}
    {mk : Fin D.c₂ → ℝ × ℝ × ℝ} {hZ : ℝ} (hP : PassCtx C_w j₀ V inp r res D mk hZ) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (rootPassTail X Pr rec blk inp r res D mk hZ) := by
  unfold rootPassTail
  refine rootPipe_spec hCw hinp hP.dense hP.root rec blk hBb hb hcontig hrec hP.ready hz hcls _ _
    (fun no _ _ _ _ => NomOK V inp r.v2 no)
    (fun st ext steps recut hh hb0 => Pr.nom_spec C_w hCp V j₀ inp blk r res D mk hZ st ext steps
      recut hP hh hb0) fun no st ext steps recut hh hb0 hno => ?_
  refine withRuns_valid (passCb_ok hinp hno _) hb0 X hCx hP.root hh hno.2.2 ?_ ?_
  · intro res' u Dd _ h2 h3
    exact (aux_absurd (fun _ => rfl) h2 h3).elim
  · intro res' u Dd h1 h2
    exact Pr.cal_spec C_w hCp V j₀ inp blk r res D mk hZ no st ext steps recut _ hP hh hb0 hno
      (passCb_ok hinp hno _) (fun _ => rfl) rfl rfl rfl res' u Dd h1 h2

end PassTail

/-! ## Part 10: The root nonneutral fine step, assembled

The cycle tail dispatches on the low window's outcome: a discrepancy is returned (the regime never
hands it on), a signed pair goes to the low-window tail, and passed marks go to the passed tail
(`rootCycTail`). With the one-piece tail (`rootOpTail`), the regime of
`OracleDenseFineRootComplete` is complete (`runRootFine`). Each tail fits `20/64` of the level
budget, so the regime fits `32/64` (`runRootFine_spec`). -/

section Assembly

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 CycleSites faceT OPReg AuxAllBig rootCand
  runRootFineNonNeutral runRootFineNonNeutral_spec_heavyBuyer)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eIn eOut uFee LowPost LowOut)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- **The cycle tail at the root.** -/
noncomputable def rootCycTail (X : RootFundedExchRunner) (Pr : RootPassRunner) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground) :
    LowOut D.c₂ k → RWTree n (EnclosedLevelOutcome k)
  | .disc o => .pure o
  | .wit x XS YS => rootWitTail X rec blk inp r (D.wt x) XS YS
  | .pass mk hZ => rootPassTail X Pr rec blk inp r res D mk hZ

/-- **The root nonneutral fine step**: the regime of `OracleDenseFineRootComplete` with both tails. -/
noncomputable def runRootFine (X : RootFundedExchRunner) (A : RootOPAuxRunner)
    (Pr : RootPassRunner) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  runRootFineNonNeutral inp r res (rootCycTail X Pr rec blk inp r res)
    (rootOpTail X A rec blk inp r)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **Specification of the cycle tail**: the obligation `hcyc` of `runRootFineNonNeutral_spec`
with the budget `20/64`. -/
theorem rootCycTail_spec (hCw : C_w_f5_probe ≤ C_w) (X : RootFundedExchRunner)
    (hCx : X.C_w_exch ≤ C_w) (Pr : RootPassRunner) (hCp : Pr.C_w_pass ≤ C_w)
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
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (D : CycleSites k r.v2.lay.S.numForeground) (hD : D.Good inp (pairD r) (resC r))
    (lo : LowOut D.c₂ k) (hlo : ∀ o, lo ≠ .disc o)
    (hpost : LowPost C_w V inp r.v2.full.sv (W0 r) res.Z D.wt
      (fun x => faceT inp r 0 (D.pr x) (D.wt x)) (fun x => faceT inp r 1 (D.pr x) (D.wt x))
      (uFee k) (eIn k) (resC r) lo) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (rootCycTail X Pr rec blk inp r res D lo) := by
  cases lo with
  | disc o => exact absurd rfl (hlo o)
  | wit x XS YS =>
      obtain ⟨hX, hY, -, heq, hgap, hfit⟩ := hpost
      exact rootWitTail_spec hCw X hCx hinp hdense hroot rec blk hBb hb hcontig hrec hr hfine hres
        hpos hz hcls hX hY heq hgap (hfit (D.wt x))
  | pass mk hZ =>
      exact rootPassTail_spec hCw X hCx Pr hCp hinp rec blk hBb hb hcontig hrec hz hcls
        ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, hpost⟩

/-- **The root nonneutral fine step meets its budget** (Sections E.3, E.4, F.4 and F.5). At the
genuine root of a dense level with fine stock, `heavyBuyer inp` as the reference buyer, a passed
calibration, positive reserves and fewer than `m / 4` pairs with a neutral back, suppose that the
children meet `MasterPost` at level `j + 1`, that the refinement of the matched entries and the
loop invariant of the children hold (`ZeroMErrHyp`, `LoopI`), and that the funded exchange, the
funded one-piece exit and the nomination stage with its calibrated exit meet their obligations.
Then the step returns an outcome with the guarantee of the audit within `(32/64)` of the level
budget. -/
theorem runRootFine_spec (hCw : C_w_f5_probe ≤ C_w) (X : RootFundedExchRunner)
    (hCx : X.C_w_exch ≤ C_w) (A : RootOPAuxRunner) (hCa : A.C_w_aux ≤ C_w)
    (Pr : RootPassRunner) (hCp : Pr.C_w_pass ≤ C_w)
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
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootFine X A Pr rec blk inp r res) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCf : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold OracleDenseFinePrelim.C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runRootFine
  refine runRootFineNonNeutral_spec_heavyBuyer hCf hinp hdense href hr hfine hres hpass hpos hfew
    (b := (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j) (by linarith)
    (fun D hD lo hlo hpost => rootCycTail_spec hCw X hCx Pr hCp hinp hdense hroot hedges href rec
      blk hBb hb hcontig hrec hr hfine hres hpass hpos hz hcls D hD lo hlo hpost)
    fun s₀ J hreg hbig => rootOpTail_spec hCw X hCx A hCa hinp hdense hroot hedges rec blk hBb hb
      hcontig hrec hr hfine hz hcls hreg hbig

end Assembly

end LeanCubic.UpperBound.OracleDenseFineRootTail
