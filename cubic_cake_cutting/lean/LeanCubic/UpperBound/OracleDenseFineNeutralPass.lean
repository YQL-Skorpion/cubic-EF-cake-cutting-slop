import LeanCubic.UpperBound.OracleDenseFineNeutralPosted

/-!
# The branch of passed packets in the neutral regime

`OracleDenseFineNeutralPosted` closes the neutral dense level after a failed packet test, and leaves
the passed packets (`PayOutcome.packets`) to a hand-off that it takes as a hypothesis. This module
builds the branch of passed packets and the level around it. It closes the branch's exit, i.e. the
payment from the remainder at the unfunded exit of Section F.5, and it isolates the two stages that
stay open: posting the packet thresholds into the children's tables, and the audit, the probe and
Section F.5 on the posted layouts.

## The idea

With passed packets, the children must run on the posted tables: at the front of a neutral pair
the larger of `v_i(P_s)` and `v_i(Q_s) + v_i(I_s)`, and at its back the smaller face value. A
matching that the children chose on the layout's own table can miss the posted one by
`(α - κ) c_i` (`OracleDenseFineNeutralComplete.post_gain_bit0`), far more than the packet exit can
absorb. So the branch posts before the children run, and runs the children itself.

After the children stop, Section F.5 on the posted layouts may end at the unfunded exit, after close
shares on a small held chart `E` with no funded demand. There we want the packet exit of
`OracleDenseFineNeutralPay`: install the stopped matching, hold the remainder `pk.rem` whole, and
pay from it. The packet exit only asks that the matching's shortfall on the posted table be small in
units of the remainder. We park `E` whole at the depot. Parking costs at most twice the value of
`E`, which the small chart keeps below `6 N^{-516}` of the remainder, and the probe's posted bound
is small because no demand is funded. So the shortfall stays below `N^{-510}`, and the packet exit
holds at this bound with the constants of `OracleDenseFineNeutralPosted`, Part 6.

## The protocol

1. *Posting* (`PassStages.post`, given). A preliminary state whose children carry the posted
   tables, or a verified outcome.
2. *The children*. Both layouts run their children on the posted children with the refined block
   maps (`OracleDenseLoop.runOneLayoutLoop`).
3. *After the children* (`PassStages.rest`, given). The audit, the probe and Section F.5 on the
   posted layouts, which return a verified outcome or the data of the unfunded exit (`PassOut`).
4. *The unfunded exit* (`unfundedExit`). The installed holdings of the stopped matching, with the
   held chart and the untaken packets at the depot, pay a certified plan from the remainder in the
   stock's order (`runPacketExit` on `UnfundedIn.toY`).
5. *The level* (`runPassLevel`). The neutral stage, the arm test, and then the branch for passed
   packets, the hand-off of `OracleDenseFineNeutralPosted` after a failed packet test, and a given
   hand-off outside the neutral regime.

## What the module proves

* *The packet exit at `t₀ ≤ N^{-510}`, on any child* (Part 1). The exit's data may have a posted
  shortfall up to `N^{-510}`, and the context of its recut grants may come from any child, such as
  a posted one (`PkValidP`, `frag2_exit_any`). With these changes, the exit still returns a verified
  outcome with the guarantee of the audit within `(5/64)` of the level budget
  (`runPacketExit_specP`, `pkPlacement_paysP`, `runPacketExit_done_510`).
* *The account on the remainder* (Part 2). The cover of the working slot by the layout's pieces, the
  recut grants and the further pieces, with `C_0` held, gives the packet exit's account
  (`C0CoverP`, `mkPkExitIn_validP`). The cover is all that the account needs.
* *The posted shortfall of the unfunded exit* (Part 3). Parking the held chart at the depot costs at
  most twice its value (`short_park`). A chart that keeps at most `N^{-600}` of an account worth at
  most `(3/2) c_i`, and demands that are unfunded at the trigger `N^{-83}`, leave a shortfall of at
  most `13 N^{-516} ≤ N^{-510}` of the remainder (`unfunded_const`). So the facts of the unfunded
  exit (`UnfundedIn.Valid`) make the packet exit's data valid (`unfunded_posted`,
  `unfunded_validP`).
* *The awarded holdings* (Part 4). With the taken packets at their fronts and every untaken packet in
  the reserve `remSlots`, the holdings and the reserve partition the working slot (`awCover`). The
  reserve has at most `m + 1` slots and is worth at least half of `c_i` in every row
  (`remSlots_facts`). On the posted table without the untaken packets (`awPost`), the matched holder
  receives at least her posted value, and every row at most its posted value up to `k e_back c_i`
  (`aw_score_ge`, `aw_score_le`, `aw_short`), which is the packet error that
  `OracleDenseF5ProbeBridge.ProbeShort` allows (`aw_score_le_pkt`).
* *The branch* (Part 5). Given `PostSpec` for the two stages, the branch returns an outcome with the
  guarantee of the audit within `(b₁ + 2/64 + b₂ + 5/64)` of the level budget and the tail readings
  of the children (`runNeutralPacketsBranch_spec`).
* *The level* (Part 6). With `1/64` for posting and `24/64` for the stages after the children, the
  branch fits `32/64` (`runNeutralPacketsBranch_spec32`), and the level meets `MasterPost`
  (`runPassLevel_spec`).

## Where this departs from the prompt

* *Posting and the stages after the children are inputs* (`PassStages`, `PostSpec`). The audit of
  `OracleDenseF1Complete` and the probe of `OracleDenseF5Probe` need `DenseAuditExtValid` of their
  state (`ProbeHyp`, `BridgeCtx`). Its fields `child_table`, `parent_table_le`, `parent_table_ge`
  and `placedVal_eq` tie the children's tables to the values of the placed pieces, while the posted
  value of a front is the value of different pieces in rows with different bits. So a posted state
  needs its own audit extension, and the audit and the probe need new proofs on it. The posting
  stage itself rebuilds the debit marks of `OracleDenseStockPrelim` on posted scores and re-proves
  the children's validity.
* *Section F.5 holds a reserve of one slot.* `F5Data.C` and `layReserve` are `Option CakeSlot`, so
  the reserve `remSlots` of several slots does not fit the stage as it is built. As the prompt
  expected, `F5Hyp` swaps only the two hosts of the source layout, with
  `v_i(srcC) ≤ c_i^0 ≤ 2 v_i(C)` (`src_c0`, `c0_le`). Part 4 proves the facts of the awarded
  holdings that a stage with several reserve slots needs.
* *The posted table of the awarded holdings has no packets at the depot* (`awPost`). The matched
  holder receives at least her posted value for this table. For
  `OracleDenseFineNeutralPay.postTable` she does not: it counts the packets of the pairs without a
  neutral back at the depot, each worth within `κ c_i` of `y_s c_i` with `y_s ≥ q/8`, and in the
  reserve they do not reach the depot's holder.
* *The unfunded exit keeps the packet exit of `OracleDenseFineNeutralPay`*, whose installed holdings
  park the untaken packets at the depot and hold the remainder alone, as the prompt asked. Its
  account needs only the cover around `C_0` (`C0CoverP`), not an account with its own shortfall,
  and parking the held chart costs `2 v_i(E)`, so the bound is `13 N^{-516}` in place of the
  prompt's `20 N^{-516}`.
* *The budget.* The branch takes `1/64` for posting, `2/64` for the children, `24/64` for the stages
  after the children and `5/64` for the packet exit, and the tail readings of the children fit the
  last `1/64` of the level.
* *The charging hypothesis* of the packet exit comes from the facts that
  `OracleDenseMasterV3.DenseLevelStepRunnerV3` hands to a dense level (`charge_of`).

## What the module does not build

* *The posting stage*: a preliminary state whose children's tables are minus the child readers'
  values of posted debit intervals, with `DensePrelimState.Valid` and the loop invariant.
* *The stages after the children*: the audit, the restoration with the reserve `remSlots`, the probe
  against the posted debits, Section F.5 on the awarded holdings with its funded exits (Lemma D.1
  and Proposition 3.3.4 on the pool `D.R :: remSlots`), and the facts of the unfunded exit
  (`UnfundedIn.Valid`).
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralPass

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le qS ref_mval)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The packet exit at a posted shortfall `t₀ ≤ N^{-510}`, on any child

`OracleDenseFineNeutralPay.runPacketExit` pays from the remainder `pk.rem` once its data is valid
(`PkExitIn.Valid`). Two fields of this validity do not fit the passed-packet branch. The posted
shortfall is fixed at `t₀ ≤ N^{-1000}`, while the unfunded exit of the branch only reaches
`N^{-510}` (Part 3). And the context of the recut grants (`RecutCtx`) is that of the child of the
ready hand-off, while the children of the branch run on the posted tables (Part 5). The context
enters the exit only through the fragmentation of its grants, which reads the child's readers,
graph and records, so any child will do (`frag2_exit_any`, the proof of
`OracleDenseFinePrelim.frag2_exit` for any child).

We restate the validity with these two changes (`PkValidP`), and the exit's guarantees for it. The
proofs are those of `OracleDenseFineNeutralPay`, Parts 5, 8 and 9, with the constants of
`OracleDenseFineNeutralPosted`, Part 6 (`small_le_α_510`, `short_const_510`). -/

section ExitFragAny

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (grantsPW_drop_mid ChildrenOK RecutOK)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k}

/-- **The grants of an exit satisfy the extended invariant, with the context of any child**
(`OracleDenseFinePrelim.frag2_exit`, whose proof reads the child only through `RecutCtx`). -/
theorem frag2_exit_any (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2)
    {recut Xe : Fin k → List CakeSlot}
    {child : EnclosedLevelInput n K k} (hctx : RecutCtx C_w j₀ V inp blk child recut)
    (hXe : ∑ l, (Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467)
    (e : Fin r.v2.lay.S.numForeground → Bool) (hk : 1 ≤ k) {pay : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (placedL (flipLay r.v2.lay e) a l ++ (recut l ++ Xe l)) ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (placedL (flipLay r.v2.lay e) a l ++ (recut l ++ Xe l)) ++ pay l) := by
  classical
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


end ExitFragAny

section PkExitP

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants titleReaders)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- **What the packet exit needs, at a posted shortfall `t₀ ≤ N^{-510}` and on any child**
(`PkExitIn.Valid` with these two changes): the context of the recut grants for some child, at most
`793 m + 466` further pieces, the installed matching, a valid account on the remainder (with at most
`33` slots) whose grants are the installed holdings, and a shortfall of the matching on the posted
table of at most `t₀ ≤ N^{-510}` in units of the remainder. -/
structure PkValidP (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) :
    Prop where
  ctx : ∃ child : EnclosedLevelInput n K k, RecutCtx C_w j₀ V inp blk child Y.recut
  Xe_le : ∑ l, (Y.Xe l).length ≤ 793 * GlobalComplexity.stockM K inp.j + 466
  matching : inp.G.IsPerfectMatching Y.M
  acct_valid : Y.acct.Valid V inp
  acct_pos : ∀ a, 0 < Y.acct.effVal V inp a
  acct_E : TK.wslotSet Y.acct.E = pk.rem.toSet
  acct_E_len : Y.acct.E.length ≤ 33
  acct_grants : Y.acct.grants = instHold inp hk r pk Y
  t₀_le : Y.t₀ ≤ yp k 510
  posted : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk Y) Y.M a ≤
    Y.t₀ * inp.mval V a pk.rem.toSet

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {Y : PkExitIn n K k}

/-- The decomposition of the working slot outside the remainder, from the account. -/
theorem pkPiecesP {β : Type*} [DecidableEq β] {blk : Fin k → β} (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [pk.rem])
      (pkBase inp hk r pk Y)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
  have hcov : SlotCover inp.W_slot (instHold inp hk r pk Y)
      (Y.acct.E.map TK.WeightedSlot.slot) := hY.acct_grants ▸ hY.acct_valid.cover
  have h := piecesValid_of_cover (piece := fun x : Fin r.v2.lay.S.numForeground × Fin 2 =>
    atom r.v2.lay.S (.arm x.1 x.2)) hcov
  have e : TK.slotListSet (Y.acct.E.map TK.WeightedSlot.slot) = TK.slotListSet [pk.rem] := by
    rw [TK.slotListSet_singleton]; exact hY.acct_E
  rw [e] at h
  exact h

/-- The placement of the packet exit is valid. -/
theorem pkPlacement_validP {β : Type*} [DecidableEq β] {blk : Fin k → β} (hr : r.Valid j₀ V inp)
    (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (hY : PkValidP C_w j₀ V inp blk hk r pk Y) :
    (pkPlacement inp hk r pk Y).Valid V inp := by
  refine ⟨hY.acct_valid, hY.acct_pos, OracleDenseAuditF5.pwDisj_singleton _, ?_, ?_,
    pkPiecesP hk hY⟩
  · show TK.slotListSet [pk.rem] = TK.wslotSet Y.acct.E
    rw [TK.slotListSet_singleton, hY.acct_E]
  · show TK.slotListSet [pk.rem] ⊆ inp.W_slot.toSet
    rw [TK.slotListSet_singleton]
    exact (rem_sub_C0 hpk).trans (C0_sub_W hr.v2)

/-- The installed holdings, with a payment in the stock's order, satisfy the extended invariant. -/
theorem frag2_pkHoldP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) {pay : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => instHold inp hk r pk Y l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => instHold inp hk r pk Y l ++ pay l := by
  set e := flipE inp hk r pk Y.M
  have hperm : ∀ l, (instHold inp hk r pk Y l ++ pay l).Perm
      ((placedL (flipLay r.v2.lay e) Y.dst l ++
        (Y.recut l ++ (Y.Xe l ++ pkAt inp hk r pk Y.M l))) ++ pay l) :=
    fun l => (hold_perm r.v2.lay Y.dst
      (fun t => Y.recut t ++ (Y.Xe t ++ pkAt inp hk r pk Y.M t)) e l).append_right _
  have hpw' := hpw.perm hperm
  have hXe : ∑ l, (Y.Xe l ++ pkAt inp hk r pk Y.M l).length ≤
      794 * GlobalComplexity.stockM K inp.j + 467 := by
    have h1 : ∑ l, (Y.Xe l ++ pkAt inp hk r pk Y.M l).length =
        ∑ l, (Y.Xe l).length + ∑ l, (pkAt inp hk r pk Y.M l).length := by
      rw [← Finset.sum_add_distrib]; simp
    rw [h1, sum_pkAt_length]
    have h2 := hY.Xe_le
    have h3 := nf_le_stockM hr hreg.1
    omega
  obtain ⟨child, hctx⟩ := hY.ctx
  have hmain := frag2_exit_any hinp hdense hB hc hr Y.dst hctx hXe e hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

/-- The installed holdings are cheap to read: at most `21002 A_{j-1}` readings. -/
theorem readCost_pkHoldP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) :
    (readCost inp (instHold inp hk r pk Y) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hP := pkPlacement_validP hr hpk hk hY
  have hpw : GrantsPW fun l => instHold inp hk r pk Y l ++ [] :=
    grantsPW_append_nil (GrantsPW.ofSetCover
      (OracleDenseAuditG3.SetCover.ofSlotCover (hP.cover ())))
  have hfrag := frag2_pkHoldP hinp hdense hB hc hr hreg hk hY (payFam_nil hk) hpw
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : readCost inp (instHold inp hk r pk Y) =
      ∑ l, (instHold inp hk r pk Y l ++ []).length * (titleReaders inp l).card := by
    unfold readCost titleReaders; simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- The queries of the packet exit fit `(5/64)` of the level budget for `C_w ≥ C_w_fine_prelim`. -/
theorem costNarrow_pkP (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) :
    (costNarrow inp (pkPlacement inp hk r pk Y) : ℝ) ≤
      (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := pkPlacement inp hk r pk Y
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_pkHoldP hinp hdense hB hc hr hreg hpk hk hY
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    have : (Finset.univ : Finset Unit).sup (fun c => readCost inp (P.hold c)) =
        readCost inp (instHold inp hk r pk Y) := by
      rw [Finset.univ_unique, Finset.sup_singleton]; rfl
    rw [this]; exact h0
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : costNarrow inp P = readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (0 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold costNarrow; rw [hpool, hoth]
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) +
      (k + inp.activeEdges.card) := by
    unfold Placement.payQ; rw [hoth]
  rw [hcost, hpay]
  push_cast
  have h0' : (readCost inp (P.hold P.c₀) : ℝ) ≤ 21002 * A := h0
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_fine_prelim at hCw; exact hCw
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The packet exit with `PkValidP`.** Every verified outcome has the guarantee of the audit,
within `(5/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`, and the exit returns a
verified outcome whenever its placement pays (`runPacketExit_spec` for `PkValidP`). -/
theorem runPacketExit_specP (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ hM : inp.G.perfectMatchings.Nonempty,
          (pkPlacement inp hk r pk Y).Pays V inp hM → ∃ out, o = .done out)
      (runPacketExit inp r pk Y) := by
  classical
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runPacketExit
  rw [dite_eq_left hk]
  have hP := pkPlacement_validP hr hpk hk hY
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq)
      (costNarrow_pkP hCw hinp hdense hB hc hr hreg hpk hk hY)
  · intro out hout
    subst hout
    obtain ⟨c, hsh⟩ := hshape
    rw [Equiv.symm_symm] at hsh
    have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
    refine ⟨hsem, ?_, fun acct' kind h => ?_⟩
    · unfold DenseOutFrag2
      cases out with
      | completed g M => exact hsh.elim
      | continued g T G' M' A' =>
          obtain ⟨pay, hpay, hg⟩ := hsh
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g
          have hpwg : GrantsPW g := hpwO
          rw [hg] at hpwg ⊢
          exact frag2_pkHoldP hinp hdense hB hc hr hreg hk hY hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_pkHoldP hinp hdense hB hc hr hreg hk hY hpay hpwg
          · have e1 : acct.grants = fun l => instHold inp hk r pk Y l ++ [] := by
              rw [hg]; show Y.acct.grants = _; rw [hY.acct_grants]; simp
            rw [e1] at hpwg ⊢
            exact frag2_pkHoldP hinp hdense hB hc hr hreg hk hY (payFam_nil hk) hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * Y.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hY.acct_E_len; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hM hpay
    exact hpays hM hpay

end PkExitP

/-! ### The exit pays

The table relations, the forcing loss of a wrong bit and the shortfall of the installed matching
read the account only through its decomposition and its posted shortfall, so they hold for
`PkValidP` as they stand. The two constants that need the posted shortfall to be small are the
forcing loss (`small_le_α_510`) and the certified plan (`short_const_510`), and both hold at
`t₀ ≤ N^{-510}`. So the packet exit pays (`pkPlacement_paysP`) and returns a verified outcome
(`runPacketExit_done_510`). -/

section PaysP

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_def k_mul_y)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {Y : PkExitIn n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

lemma score_eqP (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) (a l : Fin k) :
    inp.score V (instHold inp hk r pk Y) a l - postTable inp V hk r pk Y a l =
      ∑ s, instC inp hk r pk Y.M s a l - ∑ s, postC inp hk r pk s a l := by
  unfold EnclosedLevelInput.score postTable
  rw [mval_instHold hr hk hsite hreg hpk (pkPiecesP hk hY) a l]
  ring

/-- **Every row receives at most its posted value**, up to `k e_back c_a` and the parked
packets at the depot. -/
theorem score_le_postP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) (hY : PkValidP C_w j₀ V inp blk hk r pk Y) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    inp.score V (instHold inp hk r pk Y) a l ≤ postTable inp V hk r pk Y a l +
      k * eBack k * cR r a + (if depot₀ inp = l then uR inp hk r pk Y.M a else 0) := by
  have h := score_eqP hr hsite hreg hpk hk hY a l
  have hsum : ∑ s, instC inp hk r pk Y.M s a l ≤
      ∑ s, (postC inp hk r pk s a l + eBack k * cR r a + dshift inp hk r pk Y.M s a l) :=
    Finset.sum_le_sum fun s _ => inst_le_post hinp hr hk Y.M s hal
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dshift, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have he : 0 ≤ eBack k * cR r a := mul_nonneg (eBack_nonneg hk) (cR_nonneg' hinp hr a)
  have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r a) ≤ k * eBack k * cR r a := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
  linarith

/-- **The matched holder receives at least her posted value**, with the parked packets on top. -/
theorem post_le_scoreP (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) (hY : PkValidP C_w j₀ V inp blk hk r pk Y) (h : Fin k) :
    postTable inp V hk r pk Y h (Y.M h) +
        (if depot₀ inp = Y.M h then uR inp hk r pk Y.M h else 0) ≤
      inp.score V (instHold inp hk r pk Y) h (Y.M h) := by
  have e := score_eqP hr hsite hreg hpk hk hY h (Y.M h)
  have hsum : ∑ s, (postC inp hk r pk s h (Y.M h) + dshift inp hk r pk Y.M s h (Y.M h)) ≤
      ∑ s, instC inp hk r pk Y.M s h (Y.M h) :=
    Finset.sum_le_sum fun s _ => inst_ge_matched hk Y.M s h
  rw [Finset.sum_add_distrib, sum_dshift] at hsum
  linarith

/-- **A wrong bit at a front loses `(α - κ) c_i`** in the installed table. -/
theorem score_wrong_bitP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) (hY : PkValidP C_w j₀ V inp blk hk r pk Y) {s : Fin r.v2.lay.S.numForeground}
    (hs : s ∈ nbR inp r) {i : Fin k} (hil : (i, frontR inp hk r s) ∈ inp.G.edges)
    (hbit : LastScale.thresholdBits (zR r) (yR r) s i ≠
      LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r Y.M s)) :
    inp.score V (instHold inp hk r pk Y) i (frontR inp hk r s) ≤
      postTable inp V hk r pk Y i (frontR inp hk r s) + k * eBack k * cR r i +
        (if depot₀ inp = frontR inp hk r s then uR inp hk r pk Y.M i else 0) -
        (αN (qS k) k - κN (qS k) k) * cR r i := by
  classical
  set f := frontR inp hk r s
  have h := score_eqP hr hsite hreg hpk.toValid hk hY i f
  have he : 0 ≤ eBack k * cR r i := mul_nonneg (eBack_nonneg hk) (cR_nonneg' hinp hr i)
  have hsum : ∑ s', instC inp hk r pk Y.M s' i f ≤
      ∑ s', (postC inp hk r pk s' i f + eBack k * cR r i + dshift inp hk r pk Y.M s' i f -
        (if s' = s then (αN (qS k) k - κN (qS k) k) * cR r i else 0)) := by
    refine Finset.sum_le_sum fun s' _ => ?_
    split_ifs with hss
    · subst hss
      have := inst_wrong_bit hinp hr hk hpk hreg.2.2.1 Y.M hs hbit
      linarith
    · have := inst_le_post (pk := pk) hinp hr hk Y.M s' hil
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dshift,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq' Finset.univ s] at hsum
  simp only [Finset.mem_univ, ite_true] at hsum
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r i) ≤ k * eBack k * cR r i := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
  linarith


/-- **Every wrong bit at a front loses `α / 2`** in units of the remainder. -/
theorem pk_forcing_lossP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hst : StrictPass r pk) (hk : 1 ≤ k) (hY : PkValidP C_w j₀ V inp blk hk r pk Y)
    (hM : inp.G.perfectMatchings.Nonempty) {s : Fin r.v2.lay.S.numForeground}
    (hs : s ∈ nbR inp r) {i : Fin k} (hil : (i, frontR inp hk r s) ∈ inp.G.edges)
    (hbit : LastScale.thresholdBits (zR r) (yR r) s i ≠
      LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r Y.M s)) :
    inp.G.HasForcingLossAtLeast hM
      (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet)
      (αN (qS k) k / 2) i (frontR inp hk r s) := by
  classical
  intro M' hM'
  obtain ⟨hM'm, hM'i⟩ := BipOpenGraph.mem_matchingsThrough.mp hM'
  have hM'p := BipOpenGraph.mem_perfectMatchings.mp hM'm
  have hq := yp_pos hk 498
  have hγ : 0 ≤ αN (qS k) k - κN (qS k) k := by
    have : κN (qS k) k < αN (qS k) k := κN_lt_αN hq
    linarith
  have he : 0 ≤ (k : ℝ) * eBack k := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
  have hloss := abstract_loss (gTable V inp (instHold inp hk r pk Y))
    (postTable inp V hk r pk Y) (fun a => inp.mval V a pk.rem.toSet) (cR r) (uR inp hk r pk Y.M) Y.M M' (depot₀ inp) i
    (t₀ := Y.t₀) (e := k * eBack k) (γ := αN (qS k) k - κN (qS k) k) (δ := 8 * (k * κS k))
    (U := ySum (inp := inp) hk r pk Y.M / (1 - ∑ s, yR r s))
    (fun a => (rem_facts hinp hr hreg hpk a).1) (fun a => (rem_facts hinp hr hreg hpk a).2.1)
    (rem_facts hinp hr hreg hpk i).2.2 hγ he
    (fun a => by
      rw [gTable_edge hk (hM'p a)]
      by_cases hai : a = i
      · subst hai
        rw [ite_eq_left rfl, hM'i]
        exact score_wrong_bitP hinp hr hsite hreg hpk hk hY hs hil hbit
      · rw [ite_eq_right hai, sub_zero]
        exact score_le_postP hinp hr hsite hreg hpk.toValid hk hY (hM'p a))
    (fun a => by
      rw [gTable_edge hk (hY.matching a)]
      exact post_le_scoreP hr hsite hreg hpk.toValid hk hY a)
    (fun a => by
      have h1 := BipOpenGraph.sub_le_rowShortfall (postTable inp V hk r pk Y) Y.M (hM'p a)
      have h2 := hY.posted a
      linarith)
    (fun a => uR_close hinp hr hreg hpk hst hk Y.M a)
  have hmax := BipOpenGraph.matchingScore_le_maxMatchingScore inp.G hM
    (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet)
    (BipOpenGraph.mem_perfectMatchings.mpr hY.matching)
  have hsmall := OracleDenseFineNeutralPosted.small_le_α_510 hk hY.t₀_le
  have hκS : (k : ℝ) * κS k ≤ αN (qS k) k / 100 := m_κS_le hk le_rfl
  have hκ : κN (qS k) k = αN (qS k) k / 10 := rfl
  unfold BipOpenGraph.matchingScore at hmax ⊢
  nlinarith

/-- **The shortfall of the installed matching** on the installed table, in units of the
remainder. -/
theorem pk_shortfallP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) (hY : PkValidP C_w j₀ V inp blk hk r pk Y) (a : Fin k) :
    inp.G.rowShortfall
      (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet) Y.M a ≤
      Y.t₀ + 2 * (k * eBack k) + k * qS k := by
  classical
  obtain ⟨hb, hcb, hbc⟩ := rem_facts hinp hr hreg hpk a
  set bk := inp.mval V a pk.rem.toSet
  have hc := cR_nonneg' hinp hr a
  have ht0 : 0 ≤ Y.t₀ := by
    have h1 := BipOpenGraph.rowShortfall_nonneg_of_mem (postTable inp V hk r pk Y) (hY.matching a)
    have h2 := hY.posted a
    by_contra hneg
    push Not at hneg
    have : Y.t₀ * bk < 0 := mul_neg_of_neg_of_pos hneg hb
    linarith
  -- the parked packets are worth at most `k q c_a / 2`
  have hu : uR inp hk r pk Y.M a ≤ k * qS k * bk := by
    have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
    have hq := yp_pos hk 498
    have hκ := κN_le (k := k) hk
    have h1 : uR inp hk r pk Y.M a ≤ ∑ s, pk.vals a s := Finset.sum_le_sum fun s _ => by
      split_ifs
      · exact le_rfl
      · exact vals_nonneg hpk.toValid a s
    have h2 : ∑ s, pk.vals a s ≤ ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 2) * cR r a :=
      Finset.sum_le_sum fun s _ => by
        have := pk_le hk hpk a s hc
        nlinarith
    have hq' : 0 < qS k := hq
    have h3 : ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 2) * cR r a ≤ k * ((qS k / 2) * cR r a) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (mul_nonneg (by linarith) hc)
    have h4 : (k : ℝ) * ((qS k / 2) * cR r a) ≤ k * qS k * bk := by
      have : (0 : ℝ) ≤ k * qS k := mul_nonneg (Nat.cast_nonneg k) hq'.le
      nlinarith
    linarith
  have hu0 : 0 ≤ uR inp hk r pk Y.M a :=
    Finset.sum_nonneg fun s _ => by
      split_ifs
      · exact vals_nonneg hpk.toValid a s
      · exact le_rfl
  have hne : (inp.G.neighbors a).Nonempty := ⟨Y.M a, inp.G.mem_neighbors.mpr (hY.matching a)⟩
  unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hal := inp.G.mem_neighbors.mp hl
  dsimp only
  rw [gTable_edge hk hal, gTable_edge hk (hY.matching a), ← sub_div, div_le_iff₀ hb]
  have h1 := score_le_postP hinp hr hsite hreg hpk.toValid hk hY hal
  have h2 := post_le_scoreP hr hsite hreg hpk.toValid hk hY a
  have h3 := BipOpenGraph.sub_le_rowShortfall (postTable inp V hk r pk Y) Y.M hal
  have h4 := hY.posted a
  have h5 : (if depot₀ inp = l then uR inp hk r pk Y.M a else 0) ≤ uR inp hk r pk Y.M a := by
    split_ifs
    · exact le_rfl
    · exact hu0
  have h6 : 0 ≤ (if depot₀ inp = Y.M a then uR inp hk r pk Y.M a else 0) := by
    split_ifs
    · exact hu0
    · exact le_rfl
  have he : (k : ℝ) * eBack k * cR r a ≤ 2 * (k * eBack k) * bk := by
    have : (0 : ℝ) ≤ k * eBack k := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
    nlinarith
  nlinarith


/-- **The installed table predicts progress**: the payment at loss `α / 2` deletes incidences and
either is a charged ordinary batch or splits the graph. -/
theorem pk_modelOKP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) (hM : inp.G.perfectMatchings.Nonempty)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    ModelOK inp hM (pkTable V inp hk r pk Y) (αN (qS k) k / 2) := by
  classical
  set fB := fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead with hfB
  set kept := keptGraph inp hM (pkTable V inp hk r pk Y) (αN (qS k) k / 2) with hkept
  have hsubK : kept.edges ⊆ inp.G.edges := BipOpenGraph.retainedGraph_edges_subset _ _ _ _
  have hnotK : ∀ e ∈ delR inp hk r Y.M, e ∉ kept.edges := by
    intro e he hek
    obtain ⟨hG, s, hs, hfs, hbit⟩ := mem_delR hk Y.M he
    have hil : (e.1, frontR inp hk r s) ∈ inp.G.edges := by rw [hfs]; exact hG
    have hloss := pk_forcing_lossP hinp hr hsite hreg hpk hst hk hY hM hs hil hbit
    rw [hfs] at hloss
    exact ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mp hek).2 hloss
  by_cases hall : ∀ s ∈ nbR inp r, ∃ l, ∃ i₁ ∈ inp.G.readers l, ∃ i₂ ∈ inp.G.readers l,
      (∀ q : Fin r.v2.lay.S.numForeground, q.val < s.val → frontR inp hk r q = l →
        fB q i₁ = fB q i₂) ∧ fB s i₁ ≠ fB s i₂
  · -- every neutral pair splits some title: a charged batch of deletions
    have hsplit : ∀ s ∈ nbR inp r, ∃ i₁ ∈ inp.G.readers (frontR inp hk r s),
        ∃ i₂ ∈ inp.G.readers (frontR inp hk r s),
        (∀ q : Fin r.v2.lay.S.numForeground, q.val < s.val →
          frontR inp hk r q = frontR inp hk r s → fB q i₁ = fB q i₂) ∧ fB s i₁ ≠ fB s i₂ :=
      fun s hs => chooseFronts_splits inp.G fB
        (fun s => otherT hk (backN inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s)) s (hall s hs)
    have hcount := card_le_deleted inp.G fB (frontR inp hk r) (loseR inp hk r Y.M) (nbR inp r)
      hsplit
    have hm1 : 1 ≤ r.v2.lay.S.numForeground := by
      rw [nf_eq hr hreg.1]; unfold mS; omega
    have hnb : 0 < (nbR inp r).card := by
      have h4 : r.v2.lay.S.numForeground ≤ 4 * (nbR inp r).card := hreg.2.2.2
      omega
    have hdne : (delR inp hk r Y.M).Nonempty := by
      have e : (delR inp hk r Y.M).card =
          (deletedFrontEdges inp.G fB (frontR inp hk r) (loseR inp hk r Y.M)).card := rfl
      rw [← Finset.card_pos, e]; omega
    obtain ⟨e₀, he₀⟩ := hdne
    have hlt : kept.numEdges < inp.G.numEdges := by
      unfold BipOpenGraph.numEdges
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubK, fun h => ?_⟩)
      exact hnotK e₀ he₀ (h ▸ (mem_delR hk Y.M he₀).1)
    have hcard : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤
        ((delR inp hk r Y.M).card : ℝ) := by
      have h1 := cord_le_nb hinp hr hreg
      have h2 : ((nbR inp r).card : ℝ) ≤ ((delR inp hk r Y.M).card : ℝ) := by
        exact_mod_cast hcount
      linarith
    refine ⟨hlt, Or.inl ⟨inp.j, le_rfl, ?_⟩⟩
    rcases hcharge with ⟨hencl, hpub⟩ | hroot
    · refine OracleDensePlacements.enclosedBatch_event hinp hdense hencl hpub
        (B := delR inp hk r Y.M) (fun e he => ?_) hnotK hcard
      obtain ⟨hG, s, hs, hfs, -⟩ := mem_delR hk Y.M he
      have hpubF := frontR_public hinp hr hk s (hall s hs)
      unfold EnclosedLevelInput.activeEdges
      refine Finset.mem_filter.mpr ⟨hG, ?_⟩
      rw [← hfs]
      exact hpubF
    · exact OracleDensePlacements.rootBatch_event hinp hdense hroot (B := delR inp hk r Y.M)
        (fun e he => Finset.mem_sdiff.mpr ⟨(mem_delR hk Y.M he).1, hnotK e he⟩) hcard
  · -- some neutral pair splits no title: the kept graph is not connected
    rw [not_forall] at hall
    obtain ⟨s, hs'⟩ := hall
    rw [not_imp] at hs'
    obtain ⟨hs, hno⟩ := hs'
    have hdisc : ¬ kept.toSimpleGraph.Connected := by
      intro hc
      have hconst := bits_const_of_connected hc (fB s) (fun l i₁ h₁ i₂ h₂ => by
        by_contra hne
        have h₁' := BipOpenGraph.mem_readers.mp h₁
        have h₂' := BipOpenGraph.mem_readers.mp h₂
        refine hno ⟨l, i₁, BipOpenGraph.mem_readers.mpr (hsubK h₁'), i₂,
          BipOpenGraph.mem_readers.mpr (hsubK h₂'), fun q _ hql => ?_, hne⟩
        have hn : ∀ i, (i, l) ∈ kept.edges → fB q i ≠ loseR inp hk r Y.M q := by
          intro i hi hb
          apply hnotK (i, l) _ hi
          unfold delR deletedFrontEdges
          exact Finset.mem_filter.mpr ⟨hsubK hi, q, hql, hb⟩
        exact bool_eq_of_ne (hn i₁ h₁') (hn i₂ h₂')) inp.r_ref (r.v2.lay.S.fgWitness s)
      have href : fB s inp.r_ref = false := by
        rw [hfB, fBits_nb hs]
        unfold LastScale.thresholdBits
        have h0 := zR_ref hinp hr s
        have hy := (yR_spec (r := r) hk s).1
        have hq := yp_pos hk 498
        refine decide_eq_false fun h => ?_
        rw [h0] at h
        have : (0 : ℝ) < qS k / 8 := by unfold qS; linarith
        linarith
      have hwit : fB s (r.v2.lay.S.fgWitness s) = true := by
        rw [hfB, fBits_nb hs]
        unfold LastScale.thresholdBits
        have h1 := q_le_zR_wit hinp hr hreg.1 hreg.2.2.1 s
        have hy := (yR_spec (r := r) hk s).2.1
        have hq := yp_pos hk 498
        refine decide_eq_true ?_
        have : qS k / 4 < qS k := by unfold qS; linarith
        linarith
      rw [href, hwit] at hconst
      exact Bool.noConfusion hconst
    refine ⟨?_, Or.inr fun hel => hdisc hel.1⟩
    by_contra hle
    have heq : kept.edges = inp.G.edges := by
      unfold BipOpenGraph.numEdges at hle
      exact Finset.eq_of_subset_of_card_le hsubK (not_lt.mp hle)
    have hkG : kept = inp.G := by
      have e1 : kept = ⟨kept.edges⟩ := rfl
      have e2 : inp.G = ⟨inp.G.edges⟩ := rfl
      rw [e1, e2, heq]
    exact hdisc (hkG ▸ hinp.elementary.1)

/-- **The placement of the packet exit pays.** -/
theorem pkPlacement_paysP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y) (hM : inp.G.perfectMatchings.Nonempty)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    (pkPlacement inp hk r pk Y).Pays V inp hM := by
  classical
  refine ⟨?_, ⟨(), ?_⟩, fun c hc => ?_⟩
  · show OracleDenseAuditF5.ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [pk.rem]) ≤
      inp.mval V inp.r_ref pk.rem.toSet
    rw [TK.slotListSet_singleton]
    have h0 : 0 ≤ inp.mval V inp.r_ref pk.rem.toSet := (V _).val_nonneg _
    have h1 := OracleDenseAuditF5.ypow_le_one hk 40
    nlinarith
  · rw [model_eq hk]
    exact pk_modelOKP hinp hdense hr hsite hreg hpk hst hk hY hM hcharge
  · rw [model_eq hk] at hc
    obtain ⟨hlt, hprog⟩ := hc
    set kept := keptGraph inp hM (pkTable V inp hk r pk Y) ((pkPlacement inp hk r pk Y).thr c)
    have hsubK : kept.edges ⊆ inp.G.edges := BipOpenGraph.retainedGraph_edges_subset _ _ _ _
    have hDne : (inp.G.edges \ kept.edges).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := Finset.sdiff_eq_empty_iff_subset.mp h
      unfold BipOpenGraph.numEdges at hlt
      exact absurd (Finset.card_le_card this) (not_le.mpr hlt)
    have hloss : ∀ i l, (i, l) ∈ inp.G.edges \ kept.edges →
        inp.G.HasForcingLossAtLeast (OracleDensePrelim.perfectMatchings_nonempty hinp)
          (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet)
          (αN (qS k) k / 2) i l := by
      intro i l hil
      obtain ⟨hG, hnk⟩ := Finset.mem_sdiff.mp hil
      by_contra hno
      exact hnk ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
    have a₀ : Fin k := ⟨0, hk⟩
    have ht0 : 0 ≤ Y.t₀ + 2 * (k * eBack k) + k * qS k :=
      (BipOpenGraph.rowShortfall_nonneg_of_mem (pkTable V inp hk r pk Y) (hY.matching a₀)).trans
        (pk_shortfallP hinp hr hsite hreg hpk hk hY a₀)
    have hprog' : Progress inp ⟨inp.G.edges \ (inp.G.edges \ kept.edges)⟩ := by
      rw [Finset.sdiff_sdiff_eq_self hsubK]
      exact hprog
    obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp (sc := gTable V inp (instHold inp hk r pk Y))
      (bk := fun a => inp.mval V a pk.rem.toSet) Finset.sdiff_subset hDne (thr_ge hk) hloss
      hY.matching ht0 (OracleDenseFineNeutralPosted.short_const_510 hk hY.t₀_le)
      (fun a => pk_shortfallP hinp hr hsite hreg hpk hk hY a) hprog'
    refine ⟨pl, ?_, hsc⟩
    rw [bank_eq hk]
    exact hcert

/-- **The packet exit returns a verified outcome with the guarantee of the audit**, within
`(5/64) levelWorkBudget C_w K j` queries, in the neutral regime with passed packets, at a sparse
root entrance or at an enclosed call with `ActivePublicNotRetained`. -/
theorem runPacketExit_done_510 (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k)
    (hY : PkValidP C_w j₀ V inp blk hk r pk Y)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runPacketExit inp r pk Y) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  refine (runPacketExit_specP hCw hinp hdense hB hc hr hreg hpk.toValid hk hY).mono
    fun o q ⟨hq, hpost, hpays⟩ => ⟨hq, ?_⟩
  obtain ⟨out, rfl⟩ := hpays hM (pkPlacement_paysP hinp hdense hr hsite hreg hpk hst hk hY hM hcharge)
  exact ⟨out, rfl, hpost out rfl⟩

end PaysP

/-! ## Part 2: The account on the remainder at `t₀ ≤ N^{-510}`

The unfunded exit of the branch holds an account on the reserve `C_0` of the stopped layout, as the
calibrated exit does (`CalExitIn`), but the recut grants come from the children that ran on the
posted tables. We build the packet exit's account on the remainder from it as
`OracleDenseFineNeutralComplete.mkPkExitIn` does: the installed holdings are granted, the remainder
is held whole, and the whole graph is kept, so no rival needs a guard. The shortfall of the
installed matching is at most `t₀ + 2 k e_back + k q` of the remainder (`inst_short`), which fits
the division allowance `N^{-22}` also at `t₀ ≤ N^{-510}` (`short_le_N22_510`). -/

section RemAcctP

open OracleDenseC2Prelim
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseAuditG3 (tailAccount tailAccount_valid plainSlot)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground}

/-- **The pieces of layout `X.dst` around its reserve `C_0`, on any child**: the context of the
recut grants for some child, and a cover of the working slot by the layout's pieces, the recut
grants and the further pieces `X.Xe`, with the reserve `C_0` held. This is all that the packet
exit's account needs from the account on `C_0` (the account's own shortfall is not used). -/
structure C0CoverP (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (X : CalExitIn n K k) : Prop where
  ctx : ∃ child : EnclosedLevelInput n K k, RecutCtx C_w j₀ V inp blk child X.recut
  cover : SlotCover inp.W_slot (fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l))
    [r.v2.lay.S.C0]

/-- A cover whose held pieces make up one slot is a cover with that slot held. -/
lemma slotCover_single {W : CakeSlot} {g : Fin k → List CakeSlot} {H : List CakeSlot}
    {C : CakeSlot} (h : SlotCover W g H) (hH : TK.slotListSet H = C.toSet) : SlotCover W g [C] :=
  ⟨h.grants_pw, List.pairwise_singleton _ _, h.grants_disj,
    fun b => by rw [TK.slotListSet_singleton, ← hH]; exact h.grants_rest_disj b,
    by rw [TK.slotListSet_singleton, ← hH]; exact h.cover⟩

/-- The account of the calibrated exit gives the cover around the reserve, on the ready child. -/
theorem C0CoverP.of_cal {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) : C0CoverP C_w j₀ V inp blk r X := by
  refine ⟨⟨_, hX.ctx⟩, ?_⟩
  have h := hX.acct_valid.cover
  rw [hX.acct_grants] at h
  exact slotCover_single h hX.acct_E

/-- The account on `C_0` that the cover describes. -/
noncomputable def c0Acct (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (X : CalExitIn n K k) :
    EnclosedAccount k :=
  ⟨fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l), [plainSlot r.v2.lay.S.C0], inp.G,
    inp.M₀⟩

/-- The decomposition of the working slot outside `C_0`, from the cover. -/
theorem calPieces_of_cover {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : CalExitIn n K k}
    (hX : C0CoverP C_w j₀ V inp blk r X) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
      fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)] := by
  have hcov : SlotCover inp.W_slot (c0Acct inp r X).grants
      ((c0Acct inp r X).E.map TK.WeightedSlot.slot) := by
    show SlotCover inp.W_slot _ [r.v2.lay.S.C0]
    exact hX.cover
  exact calPieces_of_acct (X := ⟨X.dst, X.recut, X.Xe, c0Acct inp r X, X.thr⟩) hcov
    (OracleDenseG3Restore.wslotSet_plain _) rfl

/-- **The account on the remainder is valid at `t₀ ≤ N^{-510}`**, and every row's effective bank is
its value of the remainder. -/
theorem remAcct_validP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : CalExitIn n K k}
    (hX : C0CoverP C_w j₀ V inp blk r X) {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M)
    {t₀ : ℝ} (ht₀ : t₀ ≤ yp k 510)
    (hpost : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk (mkPkExitIn inp hk r pk X M t₀))
      M a ≤ t₀ * inp.mval V a pk.rem.toSet) :
    (remAcct inp hk r pk X M t₀).Valid V inp ∧
      ∀ i, (remAcct inp hk r pk X M t₀).effVal V inp i = inp.mval V i pk.rem.toSet := by
  have hP := pkPieces_of_cal (j₀ := j₀) hr hpk.toValid hk (calPieces_of_cover hX) M t₀
  have hcov := cover_instHold hr hpk.toValid hk hP
  have hX22 := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  have hc := OracleDenseFineNeutralPosted.short_le_N22_510 hk ht₀
  refine tailAccount_valid hk hcov (subset_refl _) hM (fun i b hb hb' => absurd hb hb') ?_
  intro i l hl
  have h := inst_short hinp hr hsite hreg hpk hk hP hpost hl
  have hv : 0 ≤ inp.mval V i pk.rem.toSet := (V _).val_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (hc.trans hX22) hv)

/-- **The packet exit's data is valid at `t₀ ≤ N^{-510}`**, given the cover around the reserve `C_0`
on any child, at most `793 m + 466` further pieces, a perfect matching `M` of the graph, and its
shortfall `t₀ ≤ N^{-510}` on the posted table in units of the remainder. -/
theorem mkPkExitIn_validP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : CalExitIn n K k}
    (hX : C0CoverP C_w j₀ V inp blk r X)
    (hXe : ∑ l, (X.Xe l).length ≤ 793 * GlobalComplexity.stockM K inp.j + 466)
    {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M) {t₀ : ℝ} (ht₀ : t₀ ≤ yp k 510)
    (hpost : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk (mkPkExitIn inp hk r pk X M t₀))
      M a ≤ t₀ * inp.mval V a pk.rem.toSet) :
    PkValidP C_w j₀ V inp blk hk r pk (mkPkExitIn inp hk r pk X M t₀) := by
  obtain ⟨hval, heff⟩ := remAcct_validP hinp hr hsite hreg hpk hk hX hM ht₀ hpost
  exact
    { ctx := hX.ctx
      Xe_le := hXe
      matching := hM
      acct_valid := hval
      acct_pos := fun a => by
        show 0 < (remAcct inp hk r pk X M t₀).effVal V inp a
        rw [heff a]; exact (rem_facts hinp hr hreg hpk a).1
      acct_E := OracleDenseG3Restore.wslotSet_plain pk.rem
      acct_E_len := by simp [mkPkExitIn, remAcct, tailAccount]
      acct_grants := rfl
      t₀_le := ht₀
      posted := hpost }

end RemAcctP

/-! ## Part 3: The posted shortfall of the unfunded exit

At the unfunded exit, Section F.5 on the posted layout `dst` has found close shares on a small held
chart `E` (the last child's chart), and no row's demand is funded. We want the packet exit of
Part 1, so we want the stopped matching's shortfall on the posted table of its pieces, in units of
the remainder, to be at most `N^{-510}`.

The exit parks `E` whole at the depot, besides the further pieces `Xe₀` (`parkE`), and holds only
the remainder. The probe of the posted layout bounds the matching's shortfall with `E` held, i.e.
on the posted table plus the refunds that `E` promises. Parking `E` instead changes each title by
at most the value of `E`, so the shortfall grows by at most twice the value of `E`
(`short_park`). The held chart is small and the demands are unfunded, so in units of the remainder
this is at most `13 N^{-516} ≤ N^{-510}` (`unfunded_const`). We collect what the exit receives in
`UnfundedIn.Valid`, and prove that the packet exit's data is then valid at `t₀ = N^{-510}`
(`unfunded_validP`). -/

section Unfunded

open OracleDenseC2Prelim
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_def ypow_pos ypow_anti ypow_le_one ypow_add'
  y_le)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground}

variable (V inp) in
/-- **The posted table of layout `dst`** with recut grants `recut` and further pieces `Xe`: the
fixed scores, the layout's pieces without the arms, the recut grants and the further pieces, and
the posted contributions of the pairs. -/
noncomputable def postT (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (dst : Fin 2) (recut Xe : Fin k → List CakeSlot)
    (a l : Fin k) : ℝ :=
  inp.A_mod a l + inp.mval V a (TK.slotListSet (placedNoArms r.v2.lay dst l ++ (recut l ++ Xe l))) +
    ∑ s, postC inp hk r pk s a l

/-- The posted table of the packet exit is the posted table of its layout and pieces. -/
lemma postTable_eq (hk : 1 ≤ k) (Y : PkExitIn n K k) :
    postTable inp V hk r pk Y = postT V inp hk r pk Y.dst Y.recut Y.Xe := rfl

variable (inp) in
/-- **The further pieces with the held chart `E` parked whole at the depot.** -/
noncomputable def parkE (Xe₀ : Fin k → List CakeSlot) (E : List (TK.WeightedSlot (Fin k))) :
    Fin k → List CakeSlot :=
  fun l => Xe₀ l ++ (if depot₀ inp = l then E.map TK.WeightedSlot.slot else [])

/-- Parking the held chart adds its value at the depot, once the pieces are disjoint. -/
lemma postT_park (hk : 1 ≤ k) {dst : Fin 2} {recut Xe₀ : Fin k → List CakeSlot}
    {E : List (TK.WeightedSlot (Fin k))} {l : Fin k}
    (hd : OracleLastStep2.SlotsDisjoint
      (placedNoArms r.v2.lay dst l ++ (recut l ++ parkE inp Xe₀ E l))) (a : Fin k) :
    postT V inp hk r pk dst recut (parkE inp Xe₀ E) a l = postT V inp hk r pk dst recut Xe₀ a l +
      (if depot₀ inp = l then listVal (V (inp.reader a)) (E.map TK.WeightedSlot.slot) else 0) := by
  unfold postT
  set L : List CakeSlot := if depot₀ inp = l then E.map TK.WeightedSlot.slot else [] with hL
  have e : placedNoArms r.v2.lay dst l ++ (recut l ++ parkE inp Xe₀ E l) =
      (placedNoArms r.v2.lay dst l ++ (recut l ++ Xe₀ l)) ++ L := by
    simp only [parkE, hL, List.append_assoc]
  rw [e] at hd ⊢
  unfold EnclosedLevelInput.mval
  rw [val_append_split _ hd, TK.val_slotListSet_eq_sum _ _ (List.pairwise_append.mp hd).2.1]
  have hL' : (L.map fun S => (V (inp.reader a)).val S.toSet).sum =
      if depot₀ inp = l then listVal (V (inp.reader a)) (E.map TK.WeightedSlot.slot) else 0 := by
    rw [hL]
    split_ifs
    · rfl
    · simp
  rw [hL']
  ring

/-- Promised refunds are nonnegative. -/
lemma refundVal_nonneg (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hE : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l) (l : Fin k) : 0 ≤ TK.wslotRefundVal v E l := by
  induction E with
  | nil => simp [TK.wslotRefundVal]
  | cons e E ih =>
      have h1 := hE e List.mem_cons_self l
      have h2 := ih fun e' he' => hE e' (List.mem_cons_of_mem _ he')
      have h3 := v.val_nonneg e.slot.toSet
      have : TK.wslotRefundVal v (e :: E) l = e.refund l * v.val e.slot.toSet +
          TK.wslotRefundVal v E l := by simp [TK.wslotRefundVal]
      rw [this]
      positivity

/-- A promised refund is at most the value of the held chart. -/
lemma refundVal_le (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hE : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l) (hres : ∀ e ∈ E, 0 ≤ TK.wslotResidual e) (l : Fin k) :
    TK.wslotRefundVal v E l ≤ listVal v (E.map TK.WeightedSlot.slot) := by
  induction E with
  | nil => simp [TK.wslotRefundVal, listVal]
  | cons e E ih =>
      have h1 := OracleDenseF5Probe.refund_le_sub_res (hE e List.mem_cons_self) l
      have h2 := ih (fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hres e' (List.mem_cons_of_mem _ he'))
      have h3 := v.val_nonneg e.slot.toSet
      have h4 := hres e List.mem_cons_self
      have e1 : TK.wslotRefundVal v (e :: E) l = e.refund l * v.val e.slot.toSet +
          TK.wslotRefundVal v E l := by simp [TK.wslotRefundVal]
      have e2 : listVal v ((e :: E).map TK.WeightedSlot.slot) = v.val e.slot.toSet +
          listVal v (E.map TK.WeightedSlot.slot) := by simp [listVal]
      rw [e1, e2]
      have : e.refund l * v.val e.slot.toSet ≤ v.val e.slot.toSet := by
        have : e.refund l ≤ 1 := by linarith
        exact mul_le_of_le_one_left h3 this
      linarith

/-- The value of the held chart is at most its effective value over the residual floor. -/
lemma floor_listVal_le (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))} {w : ℝ}
    (hres : ∀ e ∈ E, w ≤ TK.wslotResidual e) :
    w * listVal v (E.map TK.WeightedSlot.slot) ≤ TK.wslotEffVal v E := by
  induction E with
  | nil => simp [TK.wslotEffVal, listVal]
  | cons e E ih =>
      have h2 := ih fun e' he' => hres e' (List.mem_cons_of_mem _ he')
      have h3 := v.val_nonneg e.slot.toSet
      have h4 := hres e List.mem_cons_self
      have e1 : TK.wslotEffVal v (e :: E) = TK.wslotResidual e * v.val e.slot.toSet +
          TK.wslotEffVal v E := by simp [TK.wslotEffVal]
      have e2 : listVal v ((e :: E).map TK.WeightedSlot.slot) = v.val e.slot.toSet +
          listVal v (E.map TK.WeightedSlot.slot) := by simp [listVal]
      rw [e1, e2, mul_add]
      nlinarith

/-- The value of a list of slots is nonnegative. -/
lemma listVal_nonneg (v : CakeValuation) (L : List CakeSlot) : 0 ≤ listVal v L := by
  unfold listVal
  exact List.sum_nonneg fun x hx => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx
    exact v.val_nonneg _

/-- **Parking the held chart costs at most twice its value.** If the matching's shortfall on the
posted table with `E` held (the refunds of `E` added) is at most `B`, its shortfall on the posted
table with `E` parked at the depot is at most `B + 2 v_a(E)`. -/
theorem short_park (hk : 1 ≤ k) {dst : Fin 2} {recut Xe₀ : Fin k → List CakeSlot}
    {E : List (TK.WeightedSlot (Fin k))} {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M)
    (hd : ∀ l, OracleLastStep2.SlotsDisjoint
      (placedNoArms r.v2.lay dst l ++ (recut l ++ parkE inp Xe₀ E l)))
    (hE : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l) (hres : ∀ e ∈ E, 0 ≤ TK.wslotResidual e) {a : Fin k}
    {B : ℝ} (hprobe : inp.G.rowShortfall (fun a l => postT V inp hk r pk dst recut Xe₀ a l +
      TK.wslotRefundVal (V (inp.reader a)) E l) M a ≤ B) :
    inp.G.rowShortfall (postT V inp hk r pk dst recut (parkE inp Xe₀ E)) M a ≤
      B + 2 * listVal (V (inp.reader a)) (E.map TK.WeightedSlot.slot) := by
  refine OracleDenseCompCalExit.rowShortfall_le_of hM fun l hl => ?_
  rw [postT_park hk (hd l), postT_park hk (hd (M a))]
  have h1 := BipOpenGraph.sub_le_rowShortfall (fun a l => postT V inp hk r pk dst recut Xe₀ a l +
    TK.wslotRefundVal (V (inp.reader a)) E l) M hl
  have h2 := refundVal_nonneg (V (inp.reader a)) hE l
  have h3 := refundVal_le (V (inp.reader a)) hE hres (M a)
  have hLV := listVal_nonneg (V (inp.reader a)) (E.map TK.WeightedSlot.slot)
  set LV := listVal (V (inp.reader a)) (E.map TK.WeightedSlot.slot)
  have h4 : (if depot₀ inp = l then LV else 0) ≤ LV := by split_ifs <;> linarith
  have h5 : 0 ≤ (if depot₀ inp = M a then LV else 0) := by split_ifs <;> linarith
  linarith

/-- `yp` and `ypow` are the same power. -/
lemma yp_eq_ypow (k a : ℕ) : yp k a = ypow k a := by rw [OracleDenseC2Prelim.yp_def, ypow_def]

/-- **The constants of the unfunded exit.** In a row whose held chart `E` keeps at most `N^{-600}`
of its account `U`, whose account is at most `3/2` of its reserve `c`, and whose demands `b, D`
are unfunded at the trigger `N^{-83}`, the probe's bound `τ e + b + D` with the parked chart
`2 v(E)` is at most `N^{-510}` of the remainder, which holds at least half the reserve. -/
lemma unfunded_const (hk : 1 ≤ k) {τ e U b D dem c rem LV : ℝ} (hτ1 : τ ≤ 1)
    (hLV0 : 0 ≤ LV) (hLV : ypow k 84 * LV ≤ e) (he : e ≤ ypow k 600 * U) (hU : U ≤ 3 / 2 * c)
    (hb0 : 0 ≤ b) (hb : b ≤ dem) (hD : D ≤ dem)
    (hdem : KtaxF k * dem < ypow k 83 * c) (hc : c ≤ 2 * rem) :
    τ * e + b + D + 2 * LV ≤ yp k 510 * rem := by
  rw [yp_eq_ypow]
  have p84 := ypow_pos hk 84
  have p516 := ypow_pos hk 516
  have p510 := ypow_pos hk 510
  have p1245 := ypow_pos hk 1245
  have e600 : ypow k 600 = ypow k 84 * ypow k 516 := ypow_add' k (by norm_num)
  have e516 : ypow k 516 = ypow k 510 * ypow k 6 := ypow_add' k (by norm_num)
  have e1328 : ypow k 1328 = ypow k 1245 * ypow k 83 := ypow_add' k (by norm_num)
  have h6 : ypow k 6 ≤ 1 / 1000 := by
    have h1 : ypow k 6 ≤ ypow k 1 := ypow_anti hk (by norm_num)
    have h2 : ypow k 1 = (N_prec k)⁻¹ := by rw [← ypow_def, pow_one]
    rw [h2] at h1
    exact h1.trans (y_le hk)
  have hq : ypow k 1328 ≤ ypow k 516 := ypow_anti hk (by norm_num)
  have hq600 : ypow k 600 ≤ ypow k 516 := ypow_anti hk (by norm_num)
  have he0 : 0 ≤ e := le_trans (by positivity) hLV
  have hdem0 : 0 ≤ dem := hb0.trans hb
  have hc0 : 0 ≤ c := by
    have : 0 ≤ KtaxF k * dem := by unfold KtaxF; positivity
    have h := lt_of_le_of_lt this hdem
    by_contra hneg
    push Not at hneg
    have : ypow k 83 * c < 0 := mul_neg_of_pos_of_neg (ypow_pos hk 83) hneg
    linarith
  have hrem0 : 0 ≤ rem := by linarith
  -- the held chart
  have hU3 : U ≤ 3 * rem := by linarith
  have he3 : e ≤ 3 * ypow k 600 * rem := by
    have : ypow k 600 * U ≤ ypow k 600 * (3 * rem) :=
      mul_le_mul_of_nonneg_left hU3 (ypow_pos hk 600).le
    linarith
  have hLV3 : LV ≤ 3 * ypow k 516 * rem := by
    have h1 : ypow k 84 * LV ≤ ypow k 84 * (3 * ypow k 516 * rem) := by
      have : 3 * ypow k 600 * rem = ypow k 84 * (3 * ypow k 516 * rem) := by rw [e600]; ring
      linarith
    exact le_of_mul_le_mul_left h1 p84
  have hτe : τ * e ≤ 3 * ypow k 516 * rem := by
    have h1 : τ * e ≤ e := mul_le_of_le_one_left he0 hτ1
    have h2 : 3 * ypow k 600 * rem ≤ 3 * ypow k 516 * rem := by nlinarith
    linarith
  -- the unfunded demands
  have hdem' : dem ≤ ypow k 1328 * c := by
    have h1 : KtaxF k * dem = dem / ypow k 1245 := by unfold KtaxF; field_simp
    rw [h1, div_lt_iff₀ p1245] at hdem
    rw [e1328]
    nlinarith
  have hbD : b + D ≤ 4 * ypow k 516 * rem := by
    have h1 : ypow k 1328 * c ≤ ypow k 516 * (2 * rem) := by
      have := mul_le_mul hq hc hc0 p516.le
      linarith
    linarith
  have htot : τ * e + b + D + 2 * LV ≤ 13 * ypow k 516 * rem := by linarith
  have hfin : 13 * ypow k 516 * rem ≤ ypow k 510 * rem := by
    have : 13 * ypow k 516 ≤ ypow k 510 := by
      rw [e516]
      nlinarith
    exact mul_le_mul_of_nonneg_right this hrem0
  linarith

/-- **What the unfunded exit receives** from Section F.5 on the posted layout: the layout `X.dst`
with its recut grants, its further pieces with the held chart `E` parked at the depot, and the
stopped matching `M`; the probe's constants `τ`, its compression and transfer demands `b, D` with
their maximum `dem`, and the rows' accounts `U`. -/
structure UnfundedIn (n K k : ℕ) where
  X : CalExitIn n K k
  Xe₀ : Fin k → List CakeSlot
  E : List (TK.WeightedSlot (Fin k))
  M : Fin k ≃ Fin k
  τ : Fin k → ℝ
  b : Fin k → ℝ
  D : Fin k → ℝ
  dem : Fin k → ℝ
  U : Fin k → ℝ

/-- **The facts of the unfunded exit.**
* *The pieces*: the cover of the working slot around the reserve, on any child, with `E` parked at
  the depot and at most `793 m + 466` further pieces, and a perfect matching.
* *The held chart* has nonnegative refunds and residuals at least the floor `N^{-84}`.
* *The posted probe*: with `E` held, the matching's shortfall on the posted table is at most
  `τ_a v_a^eff(E) + b_a + D_a`, with `τ_a ≤ 1`.
* *Close shares on a small chart without a funded demand*: `v_a^eff(E) ≤ N^{-600} U_a`,
  `U_a ≤ (3/2) c_a`, `0 ≤ b_a ≤ dem_a`, `D_a ≤ dem_a` and `K_tax dem_a < N^{-83} c_a`. -/
structure UnfundedIn.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (u : UnfundedIn n K k) :
    Prop where
  cover : C0CoverP C_w j₀ V inp blk r u.X
  Xe_eq : u.X.Xe = parkE inp u.Xe₀ u.E
  Xe_le : ∑ l, (u.X.Xe l).length ≤ 793 * GlobalComplexity.stockM K inp.j + 466
  matching : inp.G.IsPerfectMatching u.M
  refund_nonneg : ∀ e ∈ u.E, ∀ l, 0 ≤ e.refund l
  residual_floor : ∀ e ∈ u.E, ypow k 84 ≤ TK.wslotResidual e
  probe : ∀ a, inp.G.rowShortfall (fun a l => postT V inp hk r pk u.X.dst u.X.recut u.Xe₀ a l +
    TK.wslotRefundVal (V (inp.reader a)) u.E l) u.M a ≤
      u.τ a * TK.wslotEffVal (V (inp.reader a)) u.E + u.b a + u.D a
  τ_le : ∀ a, u.τ a ≤ 1
  small : ∀ a, TK.wslotEffVal (V (inp.reader a)) u.E ≤ ypow k 600 * u.U a
  acct_le : ∀ a, u.U a ≤ 3 / 2 * cR r a
  b_nonneg : ∀ a, 0 ≤ u.b a
  b_le : ∀ a, u.b a ≤ u.dem a
  D_le : ∀ a, u.D a ≤ u.dem a
  unfunded : ∀ a, KtaxF k * u.dem a < ypow k 83 * cR r a

variable (inp) in
/-- **The packet exit's data at the unfunded exit**: the installed holdings of the stopped matching
over the remainder, at the posted shortfall `N^{-510}`. -/
noncomputable def UnfundedIn.toY (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (u : UnfundedIn n K k) : PkExitIn n K k :=
  mkPkExitIn inp hk r pk u.X u.M (yp k 510)

/-- **The posted shortfall of the unfunded exit is at most `N^{-510}` of the remainder.** -/
theorem unfunded_posted (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {u : UnfundedIn n K k} (hu : u.Valid C_w j₀ V inp blk hk r pk) (a : Fin k) :
    inp.G.rowShortfall (postTable inp V hk r pk (u.toY inp hk r pk)) u.M a ≤
      yp k 510 * inp.mval V a pk.rem.toSet := by
  have hP := calPieces_of_cover hu.cover
  have hd : ∀ l, OracleLastStep2.SlotsDisjoint
      (placedNoArms r.v2.lay u.X.dst l ++ (u.X.recut l ++ parkE inp u.Xe₀ u.E l)) := fun l => by
    have h := hP.base_disj l
    unfold calBase at h
    rw [hu.Xe_eq] at h
    exact h
  have hres0 : ∀ e ∈ u.E, 0 ≤ TK.wslotResidual e :=
    fun e he => le_trans (ypow_pos hk 84).le (hu.residual_floor e he)
  have hs := short_park hk hu.matching hd hu.refund_nonneg hres0 (hu.probe a)
  have e1 : postTable inp V hk r pk (u.toY inp hk r pk) =
      postT V inp hk r pk u.X.dst u.X.recut (parkE inp u.Xe₀ u.E) := by
    rw [postTable_eq, ← hu.Xe_eq]; rfl
  rw [e1]
  refine hs.trans ?_
  obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
  exact unfunded_const hk (hu.τ_le a)
    (listVal_nonneg _ _) (floor_listVal_le _ hu.residual_floor) (hu.small a) (hu.acct_le a)
    (hu.b_nonneg a) (hu.b_le a) (hu.D_le a) (hu.unfunded a) hcb

/-- **The packet exit's data at the unfunded exit is valid**, at the posted shortfall
`t₀ = N^{-510}`. -/
theorem unfunded_validP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {β : Type*} [DecidableEq β] {blk : Fin k → β} {u : UnfundedIn n K k}
    (hu : u.Valid C_w j₀ V inp blk hk r pk) :
    PkValidP C_w j₀ V inp blk hk r pk (u.toY inp hk r pk) :=
  mkPkExitIn_validP hinp hr hsite hreg hpk hk hu.cover hu.Xe_le hu.matching le_rfl
    (unfunded_posted hinp hr hreg hpk hk hu)

end Unfunded

/-! ## Part 4: The awarded holdings with the untaken packets in the reserve

Section F.5 on the posted layouts wants the layout that the children's matching actually received,
with a reserve that holds every packet nobody took. Once layout `dst` stops at the matching `M`,
the holder of the front of a neutral pair takes `P_s` alone or `Q_s ⊔ I_s`, as in
`OracleDenseFineNeutralPay`, and the other face goes to the back. A taken packet sits at its front
(`tkAt`). Every other packet, including those of the pairs without a neutral back, stays in the
reserve with the remainder (`remSlots`). We prove the three facts that the posted Section F.5 needs
about these holdings.

* *They partition the working slot* (`awCover`): the awarded holdings and the reserve `remSlots`
  are a cover, since the packets and the remainder partition `C_0`.
* *The reserve is large* (`remSlots_facts`): it has at most `m + 1` slots, and every row values it
  at least at the remainder, hence at least at half its reserve `c_i`.
* *The awarded table follows the posted one* (`aw_score_le`, `aw_score_ge`). The posted table of
  these holdings (`awPost`) has the larger of `v_i(P_s)` and `v_i(Q_s) + v_i(I_s)` at a front, the
  smaller face value at a back, and both faces of a pair without a neutral back at the depot. The
  matched holder receives at least her posted value, and every row receives at most its posted
  value up to `k e_back c_i`. The untaken packets are in the reserve, so no depot shift enters.

The posted table here differs from `OracleDenseFineNeutralPay.postTable`, which also counts the
packets of the pairs without a neutral back at the depot. Each of these packets is worth
within `κ c_i` of `y_s c_i`, where `y_s ≥ q/8`, and in the reserve it does not reach the depot's
holder. -/

section Award

open OracleDenseC2Prelim
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

variable (inp) in
/-- The holder of the front of pair `s` takes `Q_s ⊔ I_s`. -/
abbrev Taken (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) : Prop :=
  s ∈ nbR inp r ∧ ¬ TakesR inp hk r pk M s

open Classical in
variable (inp) in
/-- The taken packets at title `l`. -/
noncomputable def tkAt (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) (l : Fin k) : List CakeSlot :=
  (Finset.univ.filter fun s => Taken inp hk r pk M s ∧ frontR inp hk r s = l).toList.map pk.I

open Classical in
variable (inp) in
/-- The untaken packets. -/
noncomputable def untaken (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : List CakeSlot :=
  (Finset.univ.filter fun s => ¬ Taken inp hk r pk M s).toList.map pk.I

variable (inp) in
/-- **The reserve of the awarded layout**: the untaken packets and the remainder. -/
noncomputable def remSlots (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : List CakeSlot :=
  untaken inp hk r pk M ++ [pk.rem]

variable (inp) in
/-- The fixed pieces of layout `X.dst` with the taken packets. -/
noncomputable def awBase (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (l : Fin k) : List CakeSlot :=
  calBase r X l ++ tkAt inp hk r pk M l

variable (inp) in
/-- **The awarded holdings**: the fixed pieces, the taken packets, and the arms with the pairs of
the taken packets flipped. -/
noncomputable def awHold (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k) :
    Fin k → List CakeSlot :=
  OracleLastStep2.ownedHold (awBase inp hk r pk X M)
    (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
    (swapOwn r.v2.lay (flipE inp hk r pk M))

open Classical in
variable (inp) in
/-- **The awarded contribution of pair `s`** to row `a` at title `l`: what the holder takes at the
front and leaves at the back of a neutral pair, and both faces at the depot otherwise. -/
noncomputable def awC (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k)
    (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) : ℝ :=
  if s ∈ nbR inp r then
    (if frontR inp hk r s = l then awardVal r pk (holder inp hk r M s) a s else 0) +
      (if backR inp r s = l then backVal r pk (holder inp hk r M s) a s else 0)
  else if depot₀ inp = l then vPR r a s + vQR r a s else 0

open Classical in
variable (inp) in
/-- **The posted contribution of pair `s`** without the untaken packets: the posted front and back
of a neutral pair, and both faces at the depot otherwise. -/
noncomputable def awPostC (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    ℝ :=
  if s ∈ nbR inp r then
    (if frontR inp hk r s = l then postFront (vPR r a s) (vQR r a s) (pk.vals a s) else 0) +
      (if backR inp r s = l then postBack (vPR r a s) (vQR r a s) else 0)
  else if depot₀ inp = l then vPR r a s + vQR r a s else 0

variable (V inp) in
/-- **The posted table of the awarded layout**: the fixed scores, the fixed pieces and the posted
contributions. -/
noncomputable def awPost (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (a l : Fin k) : ℝ :=
  inp.A_mod a l + inp.mval V a (TK.slotListSet (calBase r X l)) + ∑ s, awPostC inp hk r pk s a l

/-! ### The awarded contributions against the posted ones -/

/-- Every row receives at most its posted value from a pair, up to `e_back c_a` at a back. -/
theorem aw_le_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    awC inp hk r pk M s a l ≤ awPostC inp hk r pk s a l + eBack k * cR r a := by
  classical
  have hc := cR_nonneg' hinp hr a
  have he := mul_nonneg (eBack_nonneg hk) hc
  unfold awC awPostC
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true]
    have h1 : (if frontR inp hk r s = l then awardVal r pk (holder inp hk r M s) a s else 0) ≤
        (if frontR inp hk r s = l then postFront (vPR r a s) (vQR r a s) (pk.vals a s) else 0) := by
      split_ifs
      · exact pk_rival_le _ _ _
      · exact le_rfl
    have h2 : (if backR inp r s = l then backVal r pk (holder inp hk r M s) a s else 0) ≤
        (if backR inp r s = l then postBack (vPR r a s) (vQR r a s) else 0) + eBack k * cR r a := by
      split_ifs with hb
      · have hrd : a ∈ inp.G.readers (backR inp r s) := by
          rw [hb]; exact BipOpenGraph.mem_readers.mpr hal
        have := pk_back_excess (pk := pk) hs (holder inp hk r M s) hrd
        linarith
      · linarith
    linarith
  · simp only [hs, ite_false]
    linarith

/-- The matched holder receives at least her posted value from a pair. -/
theorem aw_ge_matched (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground)
    (h : Fin k) : awPostC inp hk r pk s h (M h) ≤ awC inp hk r pk M s h (M h) := by
  classical
  unfold awC awPostC
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true]
    have h1 : (if frontR inp hk r s = M h then postFront (vPR r h s) (vQR r h s) (pk.vals h s)
        else 0) ≤ (if frontR inp hk r s = M h then awardVal r pk (holder inp hk r M s) h s else 0) := by
      split_ifs with hf
      · have hh : holder inp hk r M s = h := by
          unfold holder; rw [hf, Equiv.symm_apply_apply]
        rw [hh, pk_realized]
      · exact le_rfl
    have h2 : (if backR inp r s = M h then postBack (vPR r h s) (vQR r h s) else 0) ≤
        (if backR inp r s = M h then backVal r pk (holder inp hk r M s) h s else 0) := by
      split_ifs
      · unfold backVal postBack
        split_ifs
        · exact min_le_right _ _
        · exact min_le_left _ _
      · exact le_rfl
    linarith
  · simp only [hs, ite_false, le_refl]

open Classical in
/-- The installed contribution is the awarded one with the untaken packet at the depot. -/
lemma instC_eq_awC (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground)
    (a l : Fin k) :
    instC inp hk r pk M s a l = awC inp hk r pk M s a l +
      (if ¬ Taken inp hk r pk M s ∧ depot₀ inp = l then pk.vals a s else 0) := by
  classical
  unfold instC awC Taken
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true, true_and, not_not]
  · simp only [hs, ite_false, false_and, not_false_eq_true, true_and]
    split_ifs <;> ring

open Classical in
/-- The site of a packet splits into its front, when taken, and the depot, when not. -/
lemma pkSite_split (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground)
    (x : ℝ) (l : Fin k) :
    (if pkSite inp hk r pk M s = l then x else 0) =
      (if Taken inp hk r pk M s ∧ frontR inp hk r s = l then x else 0) +
        (if ¬ Taken inp hk r pk M s ∧ depot₀ inp = l then x else 0) := by
  classical
  unfold pkSite Taken
  split_ifs <;> first | (exfalso; tauto) | ring1

open Classical in
/-- **Each pair contributes `awC`** to the awarded holdings. -/
theorem awC_eq (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    (∑ b : Fin 2, if swapOwn r.v2.lay (flipE inp hk r pk M) (s, b) = l then
        inp.mval V a (atom r.v2.lay.S (.arm s b)).toSet else 0) +
      (if Taken inp hk r pk M s ∧ frontR inp hk r s = l then pk.vals a s else 0) =
      awC inp hk r pk M s a l := by
  have h1 := instC_eq (pk := pk) hr hk hsite hreg M s a l
  rw [pkSite_split hk M s, instC_eq_awC hk M s a l] at h1
  linarith

/-! ### The awarded holdings partition the working slot -/

/-- The taken packets at title `l` are those whose front is `l`. -/
lemma sls_tkAt (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (l : Fin k) :
    TK.slotListSet (tkAt inp hk r pk M l) =
      ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : Taken inp hk r pk M s ∧ frontR inp hk r s = l),
        (pk.I s).toSet := by
  classical
  ext z
  simp only [mem_sls, tkAt, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨T, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩
    exact ⟨pk.I s, ⟨s, hs, rfl⟩, hz⟩

/-- A list of distinct packets is disjoint. -/
lemma pk_list_disj (hpk : PkCut.Valid V inp r pk) (F : Finset (Fin r.v2.lay.S.numForeground)) :
    OracleLastStep2.SlotsDisjoint (F.toList.map pk.I) := by
  unfold OracleLastStep2.SlotsDisjoint
  rw [List.pairwise_map]
  exact (Finset.nodup_toList _).pairwise_of_forall_ne fun s _ s' _ h => pk_disj hpk h

/-- The untaken packets. -/
lemma sls_untaken (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    TK.slotListSet (untaken inp hk r pk M) =
      ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : ¬ Taken inp hk r pk M s), (pk.I s).toSet := by
  classical
  ext z
  simp only [mem_sls, untaken, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨T, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩
    exact ⟨pk.I s, ⟨s, hs, rfl⟩, hz⟩

/-- **The working slot outside the reserve** is the working slot outside `C_0` and the taken
packets. -/
lemma outside_rem (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (M : Fin k ≃ Fin k) :
    inp.W_slot.toSet \ TK.slotListSet (remSlots inp hk r pk M) =
      (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) ∪
        ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : Taken inp hk r pk M s), (pk.I s).toSet := by
  classical
  have hW : r.v2.lay.S.C0.toSet ⊆ inp.W_slot.toSet := C0_sub_W hr.v2
  unfold remSlots
  rw [TK.slotListSet_append, TK.slotListSet_singleton, sls_untaken hk M]
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨hz, hnu, hnr⟩
    by_cases hc : z ∈ r.v2.lay.S.C0.toSet
    · right
      have hz' : z ∈ r.v2.lay.S.C0.toSet \ pk.rem.toSet := ⟨hc, hnr⟩
      rw [← iUnion_pk hpk] at hz'
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hz'
      refine ⟨s, ?_, hs⟩
      by_contra ht
      exact hnu s ht hs
    · exact Or.inl ⟨hz, hc⟩
  · rintro (⟨hz, hc⟩ | ⟨s, hs, hz⟩)
    · refine ⟨hz, fun s _ hzs => hc (pk_sub_C0 hpk s hzs), fun hzr => hc (rem_sub_C0 hpk hzr)⟩
    · refine ⟨hW (pk_sub_C0 hpk s hz), fun t ht hzt => ?_,
        fun hzr => Set.disjoint_left.mp (pk_rem_disj hpk s) hz hzr⟩
      have hne : s ≠ t := fun h => ht (h ▸ hs)
      exact Set.disjoint_left.mp (pk_disj hpk hne) hz hzt

/-- **The decomposition of the working slot outside the reserve** into the fixed pieces with the
taken packets and the arms. -/
theorem awPieces (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {X : CalExitIn n K k}
    (hX : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (M : Fin k ≃ Fin k) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet (remSlots inp hk r pk M))
      (awBase inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
  classical
  rw [outside_rem hr hpk hk M]
  refine piecesValid_add hX (fun l => pk_list_disj hpk _) (fun t₁ t₂ hne => ?_) (fun t => ?_) ?_ ?_
  · dsimp only
    rw [sls_tkAt hk M, sls_tkAt hk M, Set.disjoint_iUnion₂_left]
    intro s hs
    rw [Set.disjoint_iUnion₂_right]
    intro s' hs'
    exact pk_disj hpk fun h => hne (by rw [← hs.2, ← hs'.2, h])
  · rw [sls_tkAt hk M]
    exact Set.iUnion₂_subset fun s hs =>
      Set.subset_iUnion₂ (s := fun s (_ : Taken inp hk r pk M s) => (pk.I s).toSet) s hs.1
  · refine Set.disjoint_iUnion₂_right.mpr fun s _ => ?_
    exact Set.disjoint_sdiff_left.mono_right (pk_sub_C0 hpk s)
  · ext z
    simp only [sls_tkAt hk M, Set.mem_iUnion]
    constructor
    · rintro ⟨t, s, hs, hz⟩
      exact ⟨s, hs.1, hz⟩
    · rintro ⟨s, hs, hz⟩
      exact ⟨_, s, ⟨hs, rfl⟩, hz⟩

/-- The reserve is a list of disjoint slots inside `C_0`. -/
lemma remSlots_pw (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    (remSlots inp hk r pk M).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  classical
  unfold remSlots untaken
  refine List.pairwise_append.mpr ⟨pk_list_disj hpk _, List.pairwise_singleton _ _,
    fun S hS T hT => ?_⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
  rw [List.mem_singleton.mp hT]
  exact pk_rem_disj hpk s

/-- **The awarded holdings and the reserve partition the working slot.** -/
theorem awCover (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {X : CalExitIn n K k}
    (hX : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (M : Fin k ≃ Fin k) :
    SlotCover inp.W_slot (awHold inp hk r pk X M) (remSlots inp hk r pk M) := by
  have hP := awPieces hr hpk hk hX M
  have hcov := OracleLastStep2.ownedHold_cover hP (swapOwn r.v2.lay (flipE inp hk r pk M))
  have hsubW : TK.slotListSet (remSlots inp hk r pk M) ⊆ inp.W_slot.toSet := by
    intro z hz
    obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
    unfold remSlots untaken at hS
    rcases List.mem_append.mp hS with hS | hS
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
      exact C0_sub_W hr.v2 (pk_sub_C0 hpk s hzS)
    · rw [List.mem_singleton.mp hS] at hzS
      exact C0_sub_W hr.v2 (rem_sub_C0 hpk hzS)
  refine ⟨OracleLastStep2.ownedHold_disj hP _, remSlots_pw hpk hk M,
    OracleLastStep2.ownedHold_cross hP _, fun t => ?_, ?_⟩
  · have hsub : TK.slotListSet (awHold inp hk r pk X M t) ⊆
        inp.W_slot.toSet \ TK.slotListSet (remSlots inp hk r pk M) := by
      rw [← hcov]
      exact Set.subset_iUnion (fun t => TK.slotListSet (OracleLastStep2.ownedHold
        (awBase inp hk r pk X M)
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
        (swapOwn r.v2.lay (flipE inp hk r pk M)) t)) t
    exact Set.disjoint_of_subset_left hsub Set.disjoint_sdiff_left
  · change (⋃ t, TK.slotListSet (OracleLastStep2.ownedHold (awBase inp hk r pk X M)
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
        (swapOwn r.v2.lay (flipE inp hk r pk M)) t)) ∪ TK.slotListSet (remSlots inp hk r pk M) =
      inp.W_slot.toSet
    rw [hcov]
    exact Set.sdiff_union_of_subset hsubW

/-! ### The reserve is large -/

/-- **The reserve of the awarded layout**: at most `m + 1` slots, inside `C_0`, and every row
values it at least at the remainder, hence at least at half its reserve `c_a`. -/
theorem remSlots_facts (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    (remSlots inp hk r pk M).length ≤ r.v2.lay.S.numForeground + 1 ∧
      TK.slotListSet (remSlots inp hk r pk M) ⊆ r.v2.lay.S.C0.toSet ∧
      ∀ a, inp.mval V a pk.rem.toSet ≤ listVal (V (inp.reader a)) (remSlots inp hk r pk M) ∧
        cR r a ≤ 2 * listVal (V (inp.reader a)) (remSlots inp hk r pk M) := by
  classical
  refine ⟨?_, ?_, fun a => ?_⟩
  · unfold remSlots untaken
    simp only [List.length_append, List.length_map, Finset.length_toList, List.length_singleton]
    have := Finset.card_le_univ (Finset.univ.filter fun s => ¬ Taken inp hk r pk M s)
    rw [Fintype.card_fin] at this
    omega
  · intro z hz
    obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
    unfold remSlots untaken at hS
    rcases List.mem_append.mp hS with hS | hS
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
      exact pk_sub_C0 hpk.toValid s hzS
    · rw [List.mem_singleton.mp hS] at hzS
      exact rem_sub_C0 hpk.toValid hzS
  · have h1 : inp.mval V a pk.rem.toSet ≤ listVal (V (inp.reader a)) (remSlots inp hk r pk M) := by
      unfold remSlots
      have e : listVal (V (inp.reader a)) (untaken inp hk r pk M ++ [pk.rem]) =
          listVal (V (inp.reader a)) (untaken inp hk r pk M) + inp.mval V a pk.rem.toSet := by
        simp [listVal, EnclosedLevelInput.mval]
      rw [e]
      have := listVal_nonneg (V (inp.reader a)) (untaken inp hk r pk M)
      linarith
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
    exact ⟨h1, by linarith⟩

/-! ### The awarded table follows the posted one -/

open Classical in
/-- The taken packets of title `l` are worth the taken packets whose front is `l`. -/
lemma mval_tkAt (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (a l : Fin k) :
    inp.mval V a (TK.slotListSet (tkAt inp hk r pk M l)) =
      ∑ s, if Taken inp hk r pk M s ∧ frontR inp hk r s = l then pk.vals a s else 0 := by
  classical
  have hd : OracleLastStep2.SlotsDisjoint (tkAt inp hk r pk M l) := pk_list_disj hpk _
  unfold EnclosedLevelInput.mval
  rw [TK.val_slotListSet_eq_sum _ _ hd]
  unfold tkAt
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · exact (hpk.vals a s).symm
  · rfl

/-- **The awarded holdings are worth the fixed pieces plus the awarded contributions.** -/
theorem mval_awHold (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) {X : CalExitIn n K k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBase inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (a l : Fin k) :
    inp.mval V a (TK.slotListSet (awHold inp hk r pk X M l)) =
      inp.mval V a (TK.slotListSet (calBase r X l)) + ∑ s, awC inp hk r pk M s a l := by
  classical
  have hd := hP.base_disj l
  unfold awBase at hd
  unfold awHold
  unfold EnclosedLevelInput.mval at *
  rw [OracleLastStep2.val_ownedHold hP]
  unfold awBase
  rw [val_append_split _ hd]
  have htk := mval_tkAt (V := V) hpk hk M a l
  unfold EnclosedLevelInput.mval at htk
  rw [htk, add_assoc]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← awC_eq (pk := pk) hr hk hsite hreg M s a l, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [TK.slotListSet_singleton]; rfl
  · rfl

/-- The awarded table minus the posted one is the difference of the pair contributions. -/
lemma aw_score_eq (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) {X : CalExitIn n K k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBase inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (a l : Fin k) :
    inp.score V (awHold inp hk r pk X M) a l - awPost V inp hk r pk X a l =
      ∑ s, awC inp hk r pk M s a l - ∑ s, awPostC inp hk r pk s a l := by
  unfold EnclosedLevelInput.score awPost
  rw [mval_awHold hr hk hsite hreg hpk hP a l]
  ring

/-- **Every row receives at most its posted value**, up to `k e_back c_a`. -/
theorem aw_score_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) {X : CalExitIn n K k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBase inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    inp.score V (awHold inp hk r pk X M) a l ≤
      awPost V inp hk r pk X a l + k * eBack k * cR r a := by
  have h := aw_score_eq hr hk hsite hreg hpk hP a l
  have hsum : ∑ s, awC inp hk r pk M s a l ≤
      ∑ s, (awPostC inp hk r pk s a l + eBack k * cR r a) :=
    Finset.sum_le_sum fun s _ => aw_le_post hinp hr hk M s hal
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have he : 0 ≤ eBack k * cR r a := mul_nonneg (eBack_nonneg hk) (cR_nonneg' hinp hr a)
  have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r a) ≤ k * eBack k * cR r a := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
  linarith

/-- **The matched holder receives at least her posted value.** -/
theorem aw_score_ge (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) {X : CalExitIn n K k}
    {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBase inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (h : Fin k) :
    awPost V inp hk r pk X h (M h) ≤ inp.score V (awHold inp hk r pk X M) h (M h) := by
  have e := aw_score_eq hr hk hsite hreg hpk hP h (M h)
  have hsum : ∑ s, awPostC inp hk r pk s h (M h) ≤ ∑ s, awC inp hk r pk M s h (M h) :=
    Finset.sum_le_sum fun s _ => aw_ge_matched hk M s h
  linarith

/-- **The awarded matching's shortfall** exceeds its posted shortfall by at most `k e_back c_a`,
i.e. at most `2 k N^{-747}` of the reserve `remSlots`. -/
theorem aw_short (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {X : CalExitIn n K k}
    (hX : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M) (a : Fin k) :
    inp.G.rowShortfall (inp.score V (awHold inp hk r pk X M)) M a ≤
      inp.G.rowShortfall (awPost V inp hk r pk X) M a +
        2 * (k * eBack k) * listVal (V (inp.reader a)) (remSlots inp hk r pk M) := by
  have hP := awPieces hr hpk.toValid hk hX M
  have hrem := ((remSlots_facts hinp hr hreg hpk hk M).2.2 a).2
  have hke : (0 : ℝ) ≤ k * eBack k := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
  have hc : (k : ℝ) * eBack k * cR r a ≤
      2 * (k * eBack k) * listVal (V (inp.reader a)) (remSlots inp hk r pk M) := by nlinarith
  refine OracleDenseCompCalExit.rowShortfall_le_of hM fun l hl => ?_
  have h1 := aw_score_le hinp hr hsite hreg hpk.toValid hk hP hl
  have h2 := aw_score_ge hr hsite hreg hpk.toValid hk hP a
  have h3 := BipOpenGraph.sub_le_rowShortfall (awPost V inp hk r pk X) M hl
  linarith

/-- **The packet error of the awarded layout has the form that the probe's bridge allows.** Every
row receives at most its posted value, up to `k N^{-747}` of its value of the reserve of layout `0`,
which is `C_0` for fine stock. This is the packet error `pkt` of
`OracleDenseF5ProbeBridge.ProbeShort` (`pkt_le`). -/
theorem aw_score_le_pkt (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) {X : CalExitIn n K k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBase inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    inp.score V (awHold inp hk r pk X M) a l ≤ awPost V inp hk r pk X a l +
      (k : ℝ) * OracleDenseAuditF5.ypow k 747 *
        inp.mval V a (OracleDenseAuditF5.optSet (OracleDenseG3F5Bridge.layReserve r.v2.st 0)) := by
  have h := aw_score_le hinp hr hsite hreg hpk hk hP hal
  rw [OracleDenseFineNeutralPosted.layReserve_fine hr hreg.1 0]
  have e1 : OracleDenseAuditF5.optSet (some r.v2.lay.S.C0) = r.v2.lay.S.C0.toSet := by
    unfold OracleDenseAuditF5.optSet
    exact TK.slotListSet_singleton _
  have e2 : eBack k = OracleDenseAuditF5.ypow k 747 := yp_eq_ypow k 747
  rw [e1, ← e2, ← cR_eq hinp hr a]
  exact h

end Award

/-! ## Part 5: The branch of passed packets

With passed packets, the branch posts the packet thresholds into the children's tables, runs both
layouts on the posted children, and then runs the audit, the probe and Section F.5 on the posted
layouts. Two of these stages are not built here (`PassStages`): the posting stage `post`, which
returns a preliminary state whose children carry the posted tables, and the stages `rest` after
the children, which return a verified outcome or the data of the unfunded exit (`PassOut`). The
branch runs the children itself, as the level does (`OracleDenseLoop.runOneLayoutLoop`), and at
the unfunded exit it pays from the remainder with the packet exit of Part 1
(`runNeutralPacketsBranch`).

We ask the posting stage to return a valid preliminary state whose children satisfy the loop
invariant, and to make the later stages valid on it (`PostSpec`). The branch then returns an
outcome with the guarantee of the audit (`runNeutralPacketsBranch_spec`), within the budgets of the
two stages, `2/64` and the tail readings for the children, and `5/64` for the packet exit. -/

section Branch

open OracleDenseLoop OracleDenseMaster OracleDenseCompCalExit OracleDenseF1Complete
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseProp334 (PlOutcome)

variable {n K k : ℕ}

/-- The outcome of the posting stage: a verified outcome, or the preliminary state with the posted
children. -/
inductive PostOut (n K k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | ready (st : DensePrelimState n K k)

/-- The outcome of the stages after the children: a verified outcome, or the data of the unfunded
exit. -/
inductive PassOut (n K k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | unfunded (u : UnfundedIn n K k)

/-- **The stages of the branch that this module takes as given**: posting the packet thresholds
into the children's tables, and the audit, the probe and Section F.5 on the posted layouts after
the children. -/
structure PassStages (n K k : ℕ) where
  post : (r : FinePrelimReady n K k) → Packets k r.v2.lay.S.numForeground →
    RWTree n (PostOut n K k)
  rest : (r : FinePrelimReady n K k) → Packets k r.v2.lay.S.numForeground →
    DensePrelimState n K k → (Fin 2 → List (ChildStep n K k)) → RWTree n (PassOut n K k)

/-- The block map of the children of layout `a` of a preliminary state. -/
noncomputable def childBlkS (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    {β : Type} (blk : Fin k → β) (a : Fin 2) : Fin k → β × Option (Fin n) :=
  refineBlk inp.G (st.layout a).child.reader blk

/-- The outcome of a placement, with a verified discrepancy of the slot in place of a decline. -/
def plDone (inp : EnclosedLevelInput n K k) : PlOutcome k → EnclosedLevelOutcome k
  | .done out => out
  | .declined => .discrepancy inp.W_slot inp.r_ref inp.r_ref

/-- **The packet exit at the unfunded exit.** -/
noncomputable def unfundedExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (u : UnfundedIn n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then (runPacketExit inp r pk (u.toY inp hk r pk)).map (plDone inp)
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **The branch of passed packets**: post, run both layouts on the posted children, run the
stages after the children, and pay from the remainder at the unfunded exit. -/
noncomputable def runNeutralPacketsBranch {β : Type} [DecidableEq β] (S : PassStages n K k)
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : RWTree n (EnclosedLevelOutcome k) :=
  (S.post r pk).bind fun po =>
    match po with
    | .done out => .pure out
    | .ready st =>
        (runOneLayoutLoop (rec (childBlkS inp st blk 0)) inp (st.layout 0).child).bind fun L₀ =>
        (runOneLayoutLoop (rec (childBlkS inp st blk 1)) inp (st.layout 1).child).bind fun L₁ =>
        (S.rest r pk st (pairSteps L₀ L₁)).bind fun o =>
          match o with
          | .done out => .pure out
          | .unfunded u => unfundedExit inp r pk u

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- What the stages after the children guarantee: a verified outcome with the guarantee of the
audit, or valid data of the unfunded exit. -/
def PassOut.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : PassOut n K k → Prop
  | .done out => AuditPost C_w V inp blk out
  | .unfunded u => ∀ hk : 1 ≤ k, u.Valid C_w j₀ V inp blk hk r pk

/-- **What we ask of the two stages of the branch.** The posting stage returns, within `b₁` of the
level budget, a verified outcome with the guarantee of the audit, or a valid preliminary state
whose children satisfy the loop invariant, and on which the stages after the children return,
within `b₂` of the level budget and for every records of the children, an outcome with
`PassOut.Valid`. -/
def PostSpec (b₁ b₂ C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (S : PassStages n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : Prop :=
  SpecDep V (fun po q => (q : ℝ) ≤ b₁ * levelWorkBudget C_w K inp.j ∧
    match po with
    | .done out => AuditPost C_w V inp blk out
    | .ready st => st.Valid j₀ V inp ∧ (∀ a, LoopI K (st.layout a).child) ∧
        ∀ steps, ChildrenOK C_w j₀ V inp blk st steps →
          SpecDep V (fun o q => (q : ℝ) ≤ b₂ * levelWorkBudget C_w K inp.j ∧
            o.Valid C_w j₀ V inp blk r pk) (S.rest r pk st steps)) (S.post r pk)

/-- **The packet exit at the unfunded exit returns a verified outcome** with the guarantee of the
audit within `(5/64)` of the level budget. -/
theorem unfundedExit_spec (hCp : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) {pk : Packets k r.v2.lay.S.numForeground} (hpk : pk.Valid V inp r)
    (hst : StrictPass r pk) {u : UnfundedIn n K k}
    (hu : ∀ hk : 1 ≤ k, u.Valid C_w j₀ V inp blk hk r pk)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (unfundedExit inp r pk u) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold unfundedExit
  rw [dite_eq_left hk]
  have hY := unfunded_validP hinp hr hsite hreg hpk hk (hu hk)
  refine (runPacketExit_done_510 hCp hinp hdense hB hc hr hsite hreg hpk hst hk hY
    hcharge).map fun p q ⟨hq, out, hp, hpost⟩ => ⟨hq, ?_⟩
  subst hp
  exact hpost

/-- **The branch of passed packets returns an outcome with the guarantee of the audit**, within
`(b₁ + 2/64 + b₂ + 5/64)` of the level budget and the tail readings of the children, when the
children meet `MasterPost` at level `j + 1` and the two stages meet `PostSpec`. -/
theorem runNeutralPacketsBranch_spec (hCp : C_w_fine_prelim ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {b₁ b₂ : ℝ} (hb₂ : 0 ≤ b₂) (S : PassStages n K k) {β : Type} [DecidableEq β]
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
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) {pk : Packets k r.v2.lay.S.numForeground} (hpk : pk.Valid V inp r)
    (hst : StrictPass r pk)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hS : PostSpec b₁ b₂ C_w j₀ V inp blk S r pk) :
    SpecDep V (fun out q => (q : ℝ) ≤ (b₁ + 2 / 64 + b₂ + 5 / 64) * levelWorkBudget C_w K inp.j +
      2 * 128 ^ 3 ∧ AuditPost C_w V inp blk out) (runNeutralPacketsBranch S rec blk inp r pk) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hL1 := levelWorkBudget_nonneg hCw0 K (inp.j + 1)
  have hsplit := levelWorkBudget_split C_w K hj1
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  unfold runNeutralPacketsBranch
  refine hS.bind ?_
  rintro po m₁ ⟨hm₁, hpo⟩
  cases po with
  | done out =>
      refine .pure ⟨?_, hpo⟩
      simp only [add_zero]
      nlinarith
  | ready st =>
      obtain ⟨hst', hcls, hrest⟩ := hpo
      have hchild : ∀ a : Fin 2, ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 →
          c.Valid j₀ V → LoopI K c →
          SpecDep V (fun out q => out.Valid C_w V c q ∧
            ChildP K inp.j (childBlkS inp st blk a) c out) (rec (childBlkS inp st blk a) c) := by
        intro a c hcj hcv hI
        have hcard := card_image_refineBlk_le_pow hinp.K_cutoff hinp.k_le (hcls a).1 inp.G blk hBb
        refine (hrec _ c hcj hcv hI.1 hI.2 hcard).mono fun out q ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩
        · rw [hcj] at h2; exact h2
        · intro acct kind h
          have := h3 acct kind h
          rwa [hcj] at this
      have hloop : ∀ a : Fin 2, SpecDep V (fun L m =>
          ((LayoutRecord.Valid C_w j₀ V inp (st.layout a).child L ∧
            (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
            ∀ s ∈ L, ChildP K inp.j (childBlkS inp st blk a) s.input s.out) ∧
          ∀ s ∈ L, (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
            GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
          (runOneLayoutLoop (rec (childBlkS inp st blk a)) inp (st.layout a).child) :=
        fun a => runOneLayoutLoop_shrink _ (hst'.child_frame a).2.2.2
          (runOneLayoutLoop_spec_inv hCw0 _ hinp hdense (LoopI K)
            (ChildP K inp.j (childBlkS inp st blk a)) loopI_next (hchild a)
            (loopInv_start hinp hst' a) (hcls a))
      refine (hloop 0).bind ?_
      rintro L₀ m₂ ⟨⟨⟨hL₀, hm₂⟩, hP₀⟩, hS₀⟩
      refine (hloop 1).bind ?_
      rintro L₁ m₃ ⟨⟨⟨hL₁, hm₃⟩, hP₁⟩, hS₁⟩
      have hch : ChildrenOK C_w j₀ V inp blk st (pairSteps L₀ L₁) :=
        { record := forall_pairSteps (Q := fun a L => LayoutRecord.Valid C_w j₀ V inp
            (st.layout a).child L) hL₀ hL₁
          frag := forall_pairSteps (Q := fun a L => ∀ t ∈ L, DenseOutFrag2 K (inp.j + 1)
            t.input.G t.input.reader (refineBlk inp.G (st.layout a).child.reader blk) t.out)
            (fun t ht => (hP₀ t ht).1) (fun t ht => (hP₁ t ht).1)
          Elen := forall_pairSteps (Q := fun a L => ∀ t ∈ L, ∀ acct kind,
            t.out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K (inp.j + 1))
            (fun t ht => (hP₀ t ht).2) (fun t ht => (hP₁ t ht).2)
          shrink := forall_pairSteps (Q := fun a L => ∀ t ∈ L,
            (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
              GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) hS₀ hS₁ }
      refine (hrest _ hch).bind ?_
      rintro o m₄ ⟨hm₄, ho⟩
      cases o with
      | done out =>
          refine .pure ⟨?_, ho⟩
          push_cast
          nlinarith
      | unfunded u =>
          refine (unfundedExit_spec hCp hinp hdense hBmax hcontig hr hsite hreg hpk hst ho
            hcharge).mono ?_
          rintro out m₅ ⟨hm₅, hpost⟩
          refine ⟨?_, hpost⟩
          push_cast
          nlinarith

end Branch

/-! ## Part 6: The neutral dense level with the branch of passed packets

`OracleDenseFineNeutralPosted.runPostedLevel` runs every ready outcome of the neutral stage
through the arm test, the two layouts on the children of the ready hand-off, and the audit. Passed
packets need children on the posted tables instead, so after the arm test the level hands them to
the branch of Part 5, which runs its own children (`runPassLevel`). A failed packet test keeps the
hand-off of `OracleDenseFineNeutralPosted`, and the regimes outside the neutral one keep a hand-off
`H` with `HandOffSpecB (16/64)`.

The stage takes `31/64` of the level budget. The branch takes `1/64` for posting, `2/64` for the
children, `24/64` for the stages after the children and `5/64` for the packet exit, i.e. `32/64`,
and the tail readings of the children fit the last `1/64`. So the level meets `MasterPost`
(`runPassLevel_spec`). -/

section PassLevel

open OracleDenseLoop OracleDenseMaster OracleDenseCompCalExit OracleDenseF1Complete
open OracleDenseFineNeutralComplete OracleDenseFineNeutralPosted
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- **The neutral dense level with the branch of passed packets.** -/
noncomputable def runPassLevel {β : Type} [DecidableEq β] (fx : FundedExits n K k)
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) →
      (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    (S : PassStages n K k)
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runDenseFineNeutralPay inp).bind fun o =>
    match o with
    | .done out => .pure out
    | .packets r pk =>
        match armTest inp r with
        | some out => .pure out
        | none => runNeutralPacketsBranch S rec blk inp r pk
    | .miss r pk i s => readyStep rec blk inp r (postedH inp fx H (.miss r pk i s))
    | .other r => readyStep rec blk inp r (postedH inp fx H (.other r))

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- The tail readings of the children fit `1/64` of the level budget. -/
lemma tail_fits (hCw : 128 ^ 4 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    (2 : ℝ) * 128 ^ 3 ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  nlinarith

/-- The charging hypothesis of the packet exit, from the facts that a dense level receives. -/
lemma charge_of (hinp : inp.Valid j₀ V)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hsp : j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) := by
  rcases lt_or_eq_of_le hinp.j₀_le with h | h
  · exact Or.inl ⟨h, hpub h⟩
  · exact Or.inr (hsp h)

/-- **The branch of passed packets within `32/64` of the level budget** and the tail readings,
when posting takes `1/64` and the stages after the children take `24/64`. -/
theorem runNeutralPacketsBranch_spec32 (hCp : C_w_fine_prelim ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    (S : PassStages n K k) {β : Type} [DecidableEq β]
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
    {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
    (ho : (PayOutcome.packets r pk).Valid C_w j₀ V inp blk)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hS : PostSpec (1 / 64) (24 / 64) C_w j₀ V inp blk S r pk) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j +
      2 * 128 ^ 3 ∧ AuditPost C_w V inp blk out) (runNeutralPacketsBranch S rec blk inp r pk) := by
  obtain ⟨hr, hsite, hreg, hpk, hst⟩ := ho
  refine (runNeutralPacketsBranch_spec hCp hCw (by norm_num) S rec hinp hdense blk hBb hb hcontig
    hrec hr hsite hreg hpk hst hcharge hS).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
  have : (1 / 64 + 2 / 64 + 24 / 64 + 5 / 64 : ℝ) = 32 / 64 := by norm_num
  rw [this] at hq
  exact hq

/-- **The neutral dense level with the branch of passed packets meets `MasterPost`** within the
level budget (`31/64` for the stage, `32/64` for the branch or for the layouts, the audit and the
hand-off of the other outcomes, and `1/64` for the tail readings), when the call satisfies the
class-size invariant and the charging facts of a dense level, the child runner meets `MasterPost`
at level `j + 1`, the funded payments are valid at every failed packet test, the hand-off of a
ready outcome outside the neutral regime meets `HandOffSpecB (16/64)`, and the two stages of the
branch meet `PostSpec` with passed packets whose arms pass. -/
theorem runPassLevel_spec (hCp : C_w_fine_prelim ≤ C_w) (hCf : C_w_f5_probe ≤ C_w)
    (hCw : 128 ^ 4 ≤ C_w) {β : Type} [DecidableEq β] (fx : FundedExits n K k)
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k))
    (S : PassStages n K k)
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcs : ClassSizeInv K inp)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hsp : j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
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
    (hfx : ∀ (r : FinePrelimReady n K k) (pk : OracleDenseFineNeutral.Packets k
        r.v2.lay.S.numForeground) (i : Fin k) (s : Fin r.v2.lay.S.numForeground),
      (PayOutcome.miss r pk i s).Valid C_w j₀ V inp blk →
      ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
      ∀ recut : Fin 2 → Fin k → List CakeSlot,
        (∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
          KeepFails V inp r.v2.st a (steps a) (recut a)) →
        fx.Valid C_w j₀ V inp blk r pk i s steps recut)
    (hH : ∀ r, (PayOutcome.other r).Valid C_w j₀ V inp blk → ArmsClose r →
      ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
        HandOffSpecB (16 / 64) C_w V inp blk (readyHandOff r 0 (H (.other r) steps)) steps)
    (hS : ∀ (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      (PayOutcome.packets r pk).Valid C_w j₀ V inp blk → ArmsClose r →
        PostSpec (1 / 64) (24 / 64) C_w j₀ V inp blk S r pk) :
    SpecDep V (MasterPost C_w V inp blk) (runPassLevel fx H S rec blk inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hfit := tail_fits hCw hinp hdense
  have hcharge := charge_of hinp hpub hsp
  -- the hand-offs after a failed packet test and outside the neutral regime
  have hhand : ∀ (o : PayOutcome n K k), o.Valid C_w j₀ V inp blk →
      (∀ r pk, o ≠ .packets r pk) → ∀ r, o.ready? = some r → ArmsClose r →
      ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
      HandOffSpecB (16 / 64) C_w V inp blk (readyHandOff r 0 (postedH inp fx H o steps)) steps := by
    intro o ho hnp r hro hac steps hch
    cases o with
    | miss r' pk i s =>
        cases hro
        intro recut hrec
        obtain ⟨hr, hsite, hreg, hmiss⟩ := ho
        exact missHandOff_spec hCf hinp hdense hBmax hcontig hr hreg hmiss hch hrec
          (hfx r pk i s ⟨hr, hsite, hreg, hmiss⟩ steps hch recut hrec)
    | done out => cases hro
    | packets r' pk => exact absurd rfl (hnp r' pk)
    | other r' =>
        cases hro
        exact hH r ho hac steps hch
  have hafter : ∀ (o : PayOutcome n K k), o.Valid C_w j₀ V inp blk → ChildFactP K o →
      (∀ r pk, o ≠ .packets r pk) →
      ∀ r, o.ready? = some r → ∀ m₁ : ℕ, (m₁ : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      SpecDep V (fun out q => MasterPost C_w V inp blk out (m₁ + q))
        (readyStep rec blk inp r (postedH inp fx H o)) := by
    intro o ho hcf hnp r hro m₁ hm₁
    have hr := ready_valid ho hro
    unfold readyStep
    rcases hat : armTest inp r with _ | out
    · refine (afterReady_specB (b := 16 / 64) (by norm_num) hCf hCw rec hinp hdense blk hBb hb
        hcontig hrec hr (hcf r hro) (postedH inp fx H o)
        (hhand o ho hnp r hro (armsClose_of_none hat))).mono ?_
      rintro out q ⟨hq, h1, h2, h3⟩
      refine ⟨⟨?_, h1⟩, h2, h3⟩
      push_cast
      linarith
    · obtain ⟨h1, h2, h3⟩ := armTest_post (C_w := C_w) hinp hr blk hat
      refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
      simp only [add_zero]
      linarith
  unfold runPassLevel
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
  | packets r pk =>
      have hr : r.Valid j₀ V inp := ho.1
      show SpecDep V (fun y m₂ => MasterPost C_w V inp blk y (m₁ + m₂))
        (match armTest inp r with
          | some out => RWTree.pure out
          | none => runNeutralPacketsBranch S rec blk inp r pk)
      rcases hat : armTest inp r with _ | out
      · refine (runNeutralPacketsBranch_spec32 hCp hCw S rec hinp hdense blk hBb hb hcontig hrec
          ho hcharge (hS r pk ho (armsClose_of_none hat))).mono ?_
        rintro out q ⟨hq, h1, h2, h3⟩
        refine ⟨⟨?_, h1⟩, h2, h3⟩
        push_cast
        linarith
      · obtain ⟨h1, h2, h3⟩ := armTest_post (C_w := C_w) hinp hr blk hat
        refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
        simp only [add_zero]
        linarith
  | miss r pk i s => exact hafter _ ho hcf (fun _ _ h => by cases h) r rfl m₁ hm₁
  | other r => exact hafter _ ho hcf (fun _ _ h => by cases h) r rfl m₁ hm₁

end PassLevel


end LeanCubic.UpperBound.OracleDenseFineNeutralPass
