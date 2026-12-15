import LeanCubic.UpperBound.OracleDenseFineNeutralStep

/-!
# Section F.5 on the awarded holdings, with its funded and unfunded exits

`OracleDenseFineNeutralRestore610` builds the front of the neutral fine-stock step up to the
probe on the posted layouts, and hands Section F.5 its inputs with the failed restorations at the
bank exponent `610`. This module builds the rest of the step: Section F.5 on the awarded holdings,
the two funded payments from the pool `[pk.rem, R]`, and the unfunded exit. We want every outcome
to have the guarantee of the audit within `21/64` of the level budget
(`runNeutralPayF5AndUnfunded`, `runNeutralPayF5AndUnfunded_spec`).

## The idea

Section F.5 runs on the awarded holdings as in `OracleDenseFineNeutralRest`, with the reserve
`pk.rem` alone and every untaken packet at the depot (`mkF5NB`). Two things were missing there. The
funded exit had to pay from holdings that are no longer the intact layout's, and every returned
outcome had to keep the extended fragmentation invariant.

For the payments, we notice that the proofs of `OracleDenseFinePayExits` read the intact layouts
only through the facts of the account on the pool, the fragmentation of its grants, and the
memberships of the exchange's backups and hosts. So we restate both payments with these facts as
hypotheses (Part 5), and prove the facts on the awarded holdings.

For the fragmentation, the awarded holdings of a layout are its pieces without the arms, its recut
grants, its arms wherever the stopped matching moved them, and the packets (`holdNB_coe`). So every
grant we return contains the family pieces of a block-ordered shape and the recut grants, and only
`O(m)` further pieces. This is all that `OracleDenseF5Recut.frag_of_decomp` needs (`fragNB_le`).

The exchange of Proposition 3.3.4 needs the witness's hosts whole at the depot of the retained
layout. So, as in `OracleDenseFinePayExits.signedStage`, a signed attainer decides the retained
layout before Section F.5 runs: we retain the layout opposite to the witness.

## The protocol

1. *The marks* (`k` queries). We mark the anchor at every row's demand `max(b_i, D_i)` and find the
   attaining row `u₀`.
2. *A signed attainer* (`signedNB`, `3k` queries). If `u₀`'s demand is its transfer demand, we read
   the witness's arms in every row. An excessive signed difference is a fresh measurement
   (`excDisc`). Otherwise we extend the anchor once, to cover `K_tax |z_a|` in every row linked to
   the witness's other row, and retain the layout opposite to the witness.
3. *Section F.5 on the marks* (`afterMarksNB`). Both restorations read their held charts, and
   Section F.5 runs on the awarded holdings. Small crops and a held chart above `N^{-600}` of an
   account cannot occur. After close shares, we read the anchor `R` (`smallENB`).
4. *The exits.* If every row values `R` below `N^{-83} c_i`, the packet exit of
   `OracleDenseFineNeutralPass` pays from the remainder (`5/64`). Otherwise the attaining row is
   funded, and pays from the pool by Lemma D.1 (`fitExit`) or by the exchange (`exchExit`)
   (`4/64`).

## What the module proves

* *The hand-over* (Part 1, `NBHyp`) and *Section F.5 for any demand* that dominates the
  compression error and the transfer demand and fits the anchor (`mkF5NB_hypG`).
* *The two impossible outcomes* (Part 2). Small crops and a significant held chart give the bank
  bound at `2 N^{-610}` with demands below `N^{-100}` of the chart (`bank610_of_smallCrops`,
  `bank610_of_share`), which the failed restorations rule out (`smallCrops_false610`,
  `sig_false610`). The data of the unfunded exit are valid (`unfIn_valid610`).
* *The fragmentation* (Part 3). Grants that contain the family and the recut grants, with at most
  `1500 m + 400` further pieces and a payment of two consecutive families, keep the extended
  invariant (`fragNB_le`). The holdings exceed the family and the recut grants by
  `1009 m + 31 + 2 |E_h|` pieces (`sum_holdNB_le`). The rebalanced grants contain the family, the
  hosts and the broken backups (`famOf_le_rebNB`). The two-crop account keeps every piece that it
  does not move, since a moved piece occurs once in disjoint grants (`srcRest_ge`, `crop_leNB`).
  So every outcome of Section F.5 (`fragNB_done`), the account on the pool with a payment
  (`fragPoolNB`) and every exchange candidate with a payment (`fragExchNB`) keep the invariant.
* *The funded pool* (Part 4). The account on the pool is valid and falls short by at most `3/4` of
  its tolerance when the held chart is at most `N^{-600}` of the account (`pool_room600`,
  `poolFactsG`). One funded row funds every row, by close shares (`funded_all`).
* *The payments on any pool* (Part 5): `fitExit_specG` and `exchExit_specG`.
* *The stage* (Part 6): `afterMarksNB_spec`, `signedNB_spec`, and
  `runNeutralPayF5AndUnfunded_specNB`, which gives `runNeutralPayF5AndUnfunded_spec`.

## Where this departs from the prompt

* *One more hypothesis, `hrch`.* The exchange walks along `linkGraph` from the attaining row to the
  witness's other row `rch st a u`. `ChildLink inp r.v2.st` links each row to the representative of
  the ready hand-off's children, but `SamePhys` says nothing about the classes of the posted
  children, so it does not link `u` to `rch st a u`. We ask that the posted children have the same
  representatives (`hrch`). The posted state of `OracleDenseFineNeutralPost` has this
  (`rch_eq_of_posted`, from `PostedExt.Valid.child_eq`).
* *The extension follows `OracleDenseFinePayExits`*: it raises the demands of the rows linked to
  the witness's other row in `linkGraph`, which is what the exchange's walk reads, rather than of a
  retained component.
* *No payment plan enters Section F.5.* The anchor is cut at the attaining row's mark
  (`OracleDenseF5ProbeBridge.f5Rest` on the marks), as `OracleDenseFinePayExits.afterMarksF` does,
  and the payments come after close shares.
* *The installation error of the exchange is `40 η`, not `20 η`.* The hosts are within `5 η` of
  `v_a(C₀)` of every backup, and the pool holds the remainder, worth at least half of `C₀`.
* *`hnl` and `hcover_nb` are not read.* The covers of the awarded holdings follow from `hcover`
  (`OracleDenseFineNeutralRest.awCoverNB`).
* *Two names of the prompt live elsewhere*: `RegimeR` is `OracleDenseFineNeutral.RegimeR`, and
  `postT` is `OracleDenseFineNeutralPass.postT`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralPayF5

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: What the restoration hands to Section F.5

We gather the hypotheses of the stage in one structure (`NBHyp`): the posted state and the
children of both layouts, the recut grants with the covers around `C_0`, the transfer demands, the
posted probe, the shortfall on the awarded holdings, and the failed restorations in the form of the
bank bound at `N^{-610}`. The structure follows `OracleDenseFineNeutralStep.MultiF5HypP`, with the
awarded holdings and the reserve in the form of `OracleDenseFineNeutralRest` (`awNB`, `remNB`). -/

section Hyp

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  homeB)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (ChildrenOK RecutOK NoLift)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)

variable {n K k : ℕ}

/-- **What the restoration hands to Section F.5 on the awarded holdings.** As
`OracleDenseFineNeutralStep.MultiF5HypP`, with the failed restorations at `2 N^{-610}`. -/
structure NBHyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ) : Prop where
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.Valid j₀ V inp
  regime : RegimeR inp r
  pk_valid : pk.Valid V inp r
  same : SamePhys r.v2 st
  st_valid : st.Valid j₀ V inp
  bErr_eq : ∀ i, st.bErr i =
    (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  children : ChildrenOK C_w j₀ V inp blk st steps
  last : ∀ a, ∃ t, (steps a).getLast? = some t ∧ HeldOK K inp.j (lastHeld t) ∧
    inp.G.IsPerfectMatching (lastMatch t)
  cover : ∀ a, C0CoverP C_w j₀ V inp blk r
    (layX inp a (recut a) (parkE inp (fun _ => []) (recHeld (steps a))))
  D_nonneg : ∀ i, 0 ≤ D_tr i
  D_fit : ∀ i, KtaxF k * D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  probe : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
      TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + D_tr i
  awarded : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (awNB inp hk r pk steps recut a) (lastHeld t))
      (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + D_tr i + 2 * (k * eBack k) * listVal (V (inp.reader i)) (remNB inp hk r pk steps a)
  keep610 : ∀ a t, (steps a).getLast? = some t →
    (∀ i, 2 * ypow k 610 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
      listVal (V (inp.reader i)) (remNB inp hk r pk steps a)) ≤
        TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

lemma NBHyp.bErr_nonneg (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (i : Fin k) : 0 ≤ st.bErr i := by
  rw [H.bErr_eq i]
  have h1 := (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b_nonneg
  have h2 := (OracleDenseF5Recut.v2_sv_pos H.inp_valid H.ready.v2 i).le
  exact mul_nonneg h1 h2

/-- The facts of the last child of layout `a`: the covers of the awarded holdings and of the
holdings of Section F.5, the held chart and the matching. -/
lemma NBHyp.lastFacts (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (a : Fin 2) : ∃ t, (steps a).getLast? = some t ∧
      SlotCover inp.W_slot (awNB inp hk r pk steps recut a)
        ((recHeld (steps a)).map TK.WeightedSlot.slot ++ remNB inp hk r pk steps a) ∧
      SlotCover inp.W_slot (holdNB inp hk r pk steps recut a)
        ((recHeld (steps a)).map TK.WeightedSlot.slot ++ [pk.rem]) ∧
      HeldOK K inp.j (recHeld (steps a)) ∧ inp.G.IsPerfectMatching (recMatch inp.M₀ (steps a)) ∧
      recHeld (steps a) = lastHeld t ∧ recMatch inp.M₀ (steps a) = lastMatch t := by
  obtain ⟨t, ht, hheld, hM⟩ := H.last a
  have hE : recHeld (steps a) = lastHeld t := recHeld_of ht
  have hMt : recMatch inp.M₀ (steps a) = lastMatch t := recMatch_of ht
  have hc := awCoverNB H.ready H.pk_valid.toValid hk (calPieces_of_cover (H.cover a))
    (recMatch inp.M₀ (steps a))
  exact ⟨t, ht, hc, holdF5_cover hk hc, by rw [hE]; exact hheld, by rw [hMt]; exact hM, hE, hMt⟩

/-- The length of the held chart of layout `a`. -/
lemma NBHyp.held_len (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr) (a : Fin 2) :
    (recHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
  obtain ⟨t, ht, -, -, -, -, hEt, -⟩ := H.lastFacts a
  rw [hEt]
  exact OracleDenseF5Recut.lastHeld_length_le (H.children.Elen a t (List.mem_of_getLast? ht))

/-- The packet error of layout `a`: the untaken packets at the depot and the posted packet error
`2 k e_back` of the reserve, at most `k q + 4 k e_back` of the remainder. -/
lemma pkt_leNB (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr) (a : Fin 2)
    (i : Fin k) :
    2 * ((k : ℝ) * eBack k) * listVal (V (inp.reader i)) (remNB inp hk r pk steps a) +
        listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps a))) ≤
      ((k : ℝ) * OracleDenseC2Prelim.qS k + 4 * ((k : ℝ) * eBack k)) *
        inp.mval V i (optSet (some pk.rem)) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  rw [optSet_some]
  obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk i
  have h1 := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps a))).2.2.2 i).2.2
  have h2 := untakenNb_le hinp hr hreg hpk hk (recMatch inp.M₀ (steps a)) i
  have he := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
  have hq := (OracleDenseC2Prelim.yp_pos hk 498).le
  have hkq : 0 ≤ (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) := by
    unfold OracleDenseC2Prelim.qS; positivity
  have h3 : 2 * ((k : ℝ) * eBack k) * listVal (V (inp.reader i)) (remNB inp hk r pk steps a) ≤
      2 * ((k : ℝ) * eBack k) * cR r i := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) * cR r i ≤
      (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) * (2 * inp.mval V i pk.rem.toSet) :=
    mul_le_mul_of_nonneg_left hcb hkq
  have h5 : 2 * ((k : ℝ) * eBack k) * cR r i ≤
      2 * ((k : ℝ) * eBack k) * (2 * inp.mval V i pk.rem.toSet) :=
    mul_le_mul_of_nonneg_left hcb (by linarith)
  have e : ((k : ℝ) * OracleDenseC2Prelim.qS k + 4 * ((k : ℝ) * eBack k)) *
      inp.mval V i pk.rem.toSet = (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) *
        (2 * inp.mval V i pk.rem.toSet) + 2 * ((k : ℝ) * eBack k) *
          (2 * inp.mval V i pk.rem.toSet) := by ring
  rw [e]
  linarith

end Hyp

section HypG

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  homeB)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (srcRestOf SwapHyp swap_cover swap_shortfall_le
  cover_perm)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (ChildrenOK RecutOK NoLift)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- **The data of Section F.5 on the awarded holdings meet the hypotheses of `OracleDenseAuditF5`**
for any demand `dem` that dominates the compression error and the transfer demand and fits the
anchor (`OracleDenseFineNeutralStep.mkF5NB_hypP` for `dem = demNB st D_tr`). -/
theorem mkF5NB_hypG (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst))
    {sR sS : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)))
    {dem : Fin k → ℝ} (hb : ∀ i, st.bErr i ≤ dem i) (hD : ∀ i, D_tr i ≤ dem i)
    (hdem0 : ∀ i, 0 ≤ dem i)
    (hfit : ∀ i, KtaxF k * dem i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)) :
    F5Hyp V inp (mkF5NB inp hk r pk dst steps recut hP sR sS dem) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨t, ht, -, hcovR, hheldR, hMR, hEt, hMt⟩ := H.lastFacts dst
  obtain ⟨u, hu, -, hcovS, hheldS, hMS, hEu, hMu⟩ := H.lastFacts dst.rev
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd_def
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  obtain ⟨hKt, -⟩ := OracleDenseF5Recut.tax_facts hinp
  have hq := pkt_coef hinp hk
  have hθ1 := θf_le_one hk
  have hFW : ∀ a, 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    fun a => mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  have hremv : ∀ i, inp.mval V i (optSet (some pk.rem)) ≤ cR r i := by
    intro i
    rw [optSet_some, cR_eq hinp hr i]
    exact (V (inp.reader i)).val_mono (rem_sub_C0 hpk.toValid)
  have hcb : ∀ i, cR r i ≤ 2 * inp.mval V i (optSet (some pk.rem)) := by
    intro i
    rw [optSet_some]
    exact (rem_facts hinp hr hreg hpk i).2.1
  -- the retained grants reorder the holdings of Section F.5
  have hperm := retGrantsNB_perm (steps := steps) (recut := recut) (pk := pk) hinp hr dst hP
    sR sS dem
  have hsc : effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E =
      effScoreOf V inp (holdNB inp hk r pk steps recut dst) (lastHeld t) := by
    have : d.E = lastHeld t := hEt
    rw [this]
    exact OracleDenseF5Recut.effScoreOf_congr
      (fun l => (OracleDenseAuditG3.slotListSet_perm (hperm l)).symm) _
  -- the swaps of the source layout
  obtain ⟨hs0, hεA, hεT⟩ := OracleDenseF5Recut.v2_swapHyp hinp hr.v2 dst.rev (recut dst.rev)
  rw [Fin.rev_rev] at hs0 hεT
  obtain ⟨hmA, hmT, hmB₀, hmB₁⟩ := holdNB_swap_mem (pk := pk) (steps := steps) (recut := recut)
    (hk := hk) hr dst.rev
  rw [Fin.rev_rev] at hmT
  have hs : SwapHyp r.v2.st.anchorHost (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0)
      (homeB r.v2 1) (depot₀ inp) (holdNB inp hk r pk steps recut dst.rev) :=
    ⟨hmA, hmT, hmB₀, hmB₁, hs0.A_ne_T, hs0.A_ne_B₀, hs0.A_ne_B₁, hs0.T_ne_B₀, hs0.T_ne_B₁,
      hs0.B₀_ne_B₁, hs0.A_ne, hs0.T_ne⟩
  have hsrcG : ∀ lR lQ, d.srcGrants lR lQ = OracleDenseG3F5Bridge.srcGrantsOf r.v2.st.anchorHost
      (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0) (homeB r.v2 1) (depot₀ inp)
      (holdNB inp hk r pk steps recut dst.rev) lR lQ := fun lR lQ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKpos, hdem0, ?_, ?_,
    ?_, fun a => OracleDenseFineNeutralPay.cR_nonneg' hinp hr a⟩
  · -- cover
    have h := cover_perm (OracleDenseAuditG3.SetCover.ofSlotCover hcovR) hperm
    exact h.toSlotCover
  · -- the anchor host is off the shell
    obtain ⟨-, hdisj, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr.v2
    show Disjoint r.v2.st.anchorHost.toSet (atom r.v2.lay.S (.sp (tI dst))).toSet
    rw [hr.v2.anchor]
    exact hdisj 6 (tI dst) (fun h => OracleDenseF5Recut.tI_ne_six dst h.symm)
  · exact hheldR
  · exact hsR
  · exact hMR
  · -- the retained shortfall
    intro a
    rw [hsc]
    show inp.G.rowShortfall _ (recMatch inp.M₀ (steps dst)) a ≤
      a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) +
        inp.mval V a (optSet (some pk.rem)) + KtaxF k * dem a)
    have hsh : inp.G.rowShortfall (effScoreOf V inp (holdNB inp hk r pk steps recut dst) (lastHeld t))
        (recMatch inp.M₀ (steps dst)) a ≤
        inp.G.rowShortfall (effScoreOf V inp (awNB inp hk r pk steps recut dst) (lastHeld t))
          (recMatch inp.M₀ (steps dst)) a +
        listVal (V (inp.reader a)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps dst))) :=
      short_holdF5 (V := V) hk hcovR hMR (lastHeld t) a
    rw [hMt] at hsh ⊢
    have h1 := H.awarded dst t ht a
    have h2 := OracleDenseF5ProbeBridge.lastTol_add_xi_le hinp hdense t
    have hev := OracleDenseG3Restore.held_effVal_nonneg hheldR hk (V (inp.reader a))
    rw [hEt] at hev ⊢
    have hc' : 0 ≤ inp.mval V a (optSet (some pk.rem)) := mval_nonneg a _
    have hp := pkt_leNB H dst a
    rw [hMt] at hp
    have := OracleDenseF5ProbeBridge.short_ret_arith4 (b := st.bErr a) (D := D_tr a)
      (dem := dem a) hα h2 hev hc' (hb a) (hD a) (hdem0 a) hp hq
      (θf_pos hk).le hθ1 hKt
    linarith
  · intro a; exact hcb a
  · -- the source cover
    intro lR lQ
    rw [hsrcG]
    exact swap_cover hcovS hs lR lQ
  · exact hheldS
  · exact hsS
  · exact hMS
  · -- the source shortfall, with the swaps of the hosts
    intro lR lQ a
    show inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) (recHeld (steps dst.rev)))
        (recMatch inp.M₀ (steps dst.rev)) a ≤ a_tol TK.A_trial k inp.j / k *
      (TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) + θf k / 2 *
        (inp.mval V a (optSet (some pk.rem)) + KtaxF k * dem a))
    rw [hsrcG]
    have hsw := swap_shortfall_le hcovS hs hMS (recHeld (steps dst.rev))
      (fun i => 5 * r.v2.P.e0 r.v2.lay.S.kind * inp.mval V i r.v2.lay.S.C0.toSet)
      hεA hεT lR lQ a
    have hsh : inp.G.rowShortfall (effScoreOf V inp (holdNB inp hk r pk steps recut dst.rev)
        (recHeld (steps dst.rev))) (recMatch inp.M₀ (steps dst.rev)) a ≤
        inp.G.rowShortfall (effScoreOf V inp (awNB inp hk r pk steps recut dst.rev)
          (recHeld (steps dst.rev))) (recMatch inp.M₀ (steps dst.rev)) a +
        listVal (V (inp.reader a)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps dst.rev))) :=
      short_holdF5 (V := V) hk hcovS hMS (recHeld (steps dst.rev)) a
    have h1 := H.awarded dst.rev u hu a
    rw [← hEu, ← hMu] at h1
    have h2 := OracleDenseF5ProbeBridge.lastTol_add_xi_le hinp hdense u
    have hev := OracleDenseG3Restore.held_effVal_nonneg hheldS hk (V (inp.reader a))
    have hc' : 0 ≤ inp.mval V a (optSet (some pk.rem)) := mval_nonneg a _
    have hp := pkt_leNB H dst.rev a
    have hbase := OracleDenseF5ProbeBridge.short_src_arith4 (b := st.bErr a) (D := D_tr a)
      (dem := dem a) (τ := lastTol K k inp.j u + xiTol k) hα h2 hev hc' (hb a)
      (hD a) (hdem0 a) hp hq (θf_pos hk).le hKt
    have hcR0 : 0 ≤ inp.mval V a r.v2.lay.S.C0.toSet := mval_nonneg a _
    have hcRe : cR r a = inp.mval V a r.v2.lay.S.C0.toSet := cR_eq hinp hr a
    have hsw' := swap_coef hinp hr hk (hcb a) (OracleDenseFineNeutralPay.cR_nonneg' hinp hr a)
    rw [hcRe] at hsw'
    have hθ0 : 0 ≤ θf k := (θf_pos hk).le
    have hKd : 0 ≤ KtaxF k * dem a := mul_nonneg hKpos.le (hdem0 a)
    have h3 : a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) ≤
        a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) +
          a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) := by
      have := mul_nonneg hα (mul_nonneg (by linarith : 0 ≤ θf k / 4) hKd)
      linarith
    nlinarith
  · intro a; exact hremv a
  · -- every demand fits the threshold `F / (100 k)`
    intro a
    have h := hfit a
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (hFW a) (by positivity) (by linarith)
    exact h.trans this
  · -- and the anchor host
    intro a
    have h := hfit a
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr.v2 a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      have := hFW a
      nlinarith
    exact h.trans (this.trans hA)
  · intro l
    have := hr.v2.shell_ref hinp dst (shellTitle (depot₀ inp) l)
    rw [← AF5_Fm_eq] at this
    exact this

end HypG

/-! ## Part 2: Section F.5 on the awarded holdings cannot end in small crops or a significant chart

Both outcomes give the bank bound of a layout's last child, with demands below `N^{-100}` of its
held chart, now at the coefficient `2 N^{-610}` (`bank610_smallCrops`, `bank610_of_share`). The
failed restorations rule this out (`smallCrops_false610`, `sig_false610`). -/

section Bank610

open LeanCubic.UpperBound.OracleDenseAuditF5

variable {k : ℕ}

/-- **The bank bound at `2 N^{-610}` after small crops** (as
`OracleDenseFineNeutralStep.bank2_of_smallCrops`). -/
lemma bank610_of_smallCrops (hk : 1 ≤ k) {Ev c D Δ U : ℝ} (hU0 : 0 ≤ U) (hD : 0 ≤ D)
    (hcD : c ≤ 2 * D) (hDΔ : D * Δ ≤ 2 * dStar k * U) (hΔ : θf k / 2 ≤ Δ)
    (hEU : ypow k 84 * Ev ≤ U) :
    2 * ypow k 610 * (Ev + c) ≤ U := by
  have hθ := θf_pos hk
  unfold θf dStar at *
  have hd : ypow k 249 = ypow k 166 * ypow k 83 := ypow_add' k (by norm_num)
  have h1 : D * ypow k 83 ≤ 4 * ypow k 249 * U := by
    have := mul_le_mul_of_nonneg_left hΔ hD
    linarith
  have h2 : c * ypow k 83 ≤ (8 * ypow k 166 * U) * ypow k 83 := by
    have := mul_le_mul_of_nonneg_right hcD hθ.le
    rw [hd] at h1
    nlinarith
  have h3 : c ≤ 8 * ypow k 166 * U := le_of_mul_le_mul_right h2 hθ
  have e1 : ypow k 776 = ypow k 610 * ypow k 166 := ypow_add' k (by norm_num)
  have e2 : ypow k 610 = ypow k 526 * ypow k 84 := ypow_add' k (by norm_num)
  have h4 : ypow k 776 ≤ 1 / 1000 := (ypow_anti hk (show 1 ≤ 776 by norm_num)).trans
    (ypow_one_le hk)
  have h5 : ypow k 526 ≤ 1 / 1000 := (ypow_anti hk (show 1 ≤ 526 by norm_num)).trans
    (ypow_one_le hk)
  have h6 := (ypow_pos hk 610).le
  have h7 := (ypow_pos hk 526).le
  have h8 : ypow k 610 * c ≤ 8 * ypow k 776 * U := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left h3 h6
    linarith
  have h9 : ypow k 610 * Ev ≤ ypow k 526 * U := by
    rw [e2]
    have := mul_le_mul_of_nonneg_left hEU h7
    linarith
  have h10 : 8 * ypow k 776 * U ≤ 8 / 1000 * U := by nlinarith
  have h11 : ypow k 526 * U ≤ 1 / 1000 * U := mul_le_mul_of_nonneg_right h5 hU0
  nlinarith

/-- **The bank bound at `2 N^{-610}` of a held chart after small crops**. -/
theorem bank610_smallCrops {E : List (TK.WeightedSlot (Fin k))} {K j : ℕ} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    {c D Δ : ℝ} (hD : 0 ≤ D) (hcD : c ≤ 2 * D)
    (hDΔ : D * Δ ≤ 2 * dStar k * TK.wslotEffVal v E) (hΔ : θf k / 2 ≤ Δ) :
    2 * ypow k 610 * (v.val (TK.wslotSet E) + c) ≤ TK.wslotEffVal v E :=
  bank610_of_smallCrops hk (OracleDenseG3Restore.held_effVal_nonneg h hk v) hD hcD hDΔ hΔ
    (OracleDenseG3F5Bridge.held_effVal_ge h v hpw)

/-- `2 N^{-610} (N^{84} + 4 N^{600}) ≤ 1`. -/
lemma bank610_coef (hk : 1 ≤ k) :
    2 * ypow k 610 * ((ypow k 84)⁻¹ + 4 * (ypow k 600)⁻¹) ≤ 1 := by
  have h84 := ypow_pos hk 84
  have h600 := ypow_pos hk 600
  have e1 : ypow k 610 = ypow k 84 * ypow k 526 := ypow_add' k (by norm_num)
  have e2 : ypow k 610 = ypow k 600 * ypow k 10 := ypow_add' k (by norm_num)
  have h1 : ypow k 610 * (ypow k 84)⁻¹ = ypow k 526 := by
    rw [e1]; field_simp
  have h2 : ypow k 610 * (ypow k 600)⁻¹ = ypow k 10 := by
    rw [e2]; field_simp
  have h3 : ypow k 526 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h4 : ypow k 10 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  rw [show 2 * ypow k 610 * ((ypow k 84)⁻¹ + 4 * (ypow k 600)⁻¹) =
    2 * (ypow k 610 * (ypow k 84)⁻¹) + 8 * (ypow k 610 * (ypow k 600)⁻¹) by ring, h1, h2]
  linarith

/-- **The bank bound at `2 N^{-610}` of a chart that holds half of `N^{-600}` of its account.** -/
lemma bank610_of_share (hk : 1 ≤ k) {ev P c R : ℝ} (hev : 0 ≤ ev)
    (hR : 0 ≤ R) (hP : ypow k 84 * P ≤ ev)
    (hsh : ypow k 600 / 2 * (ev + c + R) ≤ 2 * ev) :
    2 * ypow k 610 * (P + c) ≤ ev := by
  have h84 := ypow_pos hk 84
  have h600 := ypow_pos hk 600
  have hP' : P ≤ (ypow k 84)⁻¹ * ev := by
    rw [inv_mul_eq_div, le_div_iff₀ h84]; linarith
  have hc' : c ≤ 4 * (ypow k 600)⁻¹ * ev := by
    have h1 : ypow k 600 / 2 * c ≤ 2 * ev := by
      nlinarith [mul_nonneg h600.le hev, mul_nonneg h600.le hR]
    have : c ≤ 4 * ev / ypow k 600 := by rw [le_div_iff₀ h600]; linarith
    rw [show 4 * (ypow k 600)⁻¹ * ev = 4 * ev / ypow k 600 by ring]; exact this
  have hcoef := bank610_coef hk
  have h610 : 0 ≤ 2 * ypow k 610 := by have := ypow_pos hk 610; positivity
  calc 2 * ypow k 610 * (P + c) ≤
        2 * ypow k 610 * ((ypow k 84)⁻¹ * ev + 4 * (ypow k 600)⁻¹ * ev) :=
        mul_le_mul_of_nonneg_left (by linarith) h610
    _ = 2 * ypow k 610 * ((ypow k 84)⁻¹ + 4 * (ypow k 600)⁻¹) * ev := by ring
    _ ≤ 1 * ev := mul_le_mul_of_nonneg_right hcoef hev
    _ = ev := one_mul ev

end Bank610

section Contra

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  SignedRecutWit F5DoneShape F5Extra)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore readRestore_spec obsEV obsEV_eq
  restoreReadCost)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol)

variable {n K k : ℕ}
variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- **Small crops cannot follow failed restorations.** -/
theorem smallCrops_false610 (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2) {hP} {sR sS : Fin k → ℝ} {acct : EnclosedAccount k}
    {held crops : List (TK.WeightedSlot (Fin k))} {dem : Fin k → ℝ}
    (hb : ∀ i, st.bErr i ≤ dem i) (hD : ∀ i, D_tr i ≤ dem i) (hdem0 : ∀ i, 0 ≤ dem i)
    (hx : F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS dem)
      (.smallCrops acct held crops)) : False := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨Δ, hΔ, hf⟩ := hx
  obtain ⟨u, hu, -, hcovS, hheldS, -, hEu, -⟩ := H.lastFacts dst.rev
  have hpw : ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := (List.pairwise_append.mp hcovS.rest_pw).1
  have hθ := θf_pos hk
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by linarith) hΔ
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  rw [hEu] at hpw hheldS
  refine H.keep610 dst.rev u hu (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · obtain ⟨-, hci, -⟩ := hf i
    have hci' : inp.mval V i pk.rem.toSet * Δ ≤ 2 * dStar k *
        TK.wslotEffVal (V (inp.reader i)) (lastHeld u) := by
      have : (mkF5NB inp hk r pk dst steps recut hP sR sS dem).srcE = lastHeld u := hEu
      rw [this] at hci
      have e : inp.mval V i (optSet (some pk.rem)) = inp.mval V i pk.rem.toSet := by
        rw [optSet_some]
      have : inp.mval V i (optSet (mkF5NB inp hk r pk dst steps recut hP sR sS
          dem).srcC) = inp.mval V i pk.rem.toSet := e
      rw [this] at hci
      linarith
    have hrem := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps dst.rev))).2.2.2 i)
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk i
    have hcb' : cR r i ≤ 2 * (V (inp.reader i)).val pk.rem.toSet := hcb
    have hle : listVal (V (inp.reader i)) (remNB inp hk r pk steps dst.rev) ≤
        2 * (V (inp.reader i)).val pk.rem.toSet := by unfold remNB; linarith [hrem.2.2]
    exact bank610_smallCrops hheldS hk (V (inp.reader i)) hpw
      ((V (inp.reader i)).val_nonneg _) hle hci' hΔ
  · have := (hf i).1
    have e : (mkF5NB inp hk r pk dst steps recut hP sR sS dem).srcE = lastHeld u := hEu
    rwa [e] at this
  · obtain ⟨hspos, -, hdi⟩ := hf i
    have e : (mkF5NB inp hk r pk dst steps recut hP sR sS dem).srcE = lastHeld u := hEu
    rw [e] at hspos hdi
    have hdem0 := hdem0 i
    have hds := OracleDenseF5Recut.dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have := OracleDenseF5Recut.small_arith (p := 0) (q := 0) (c := 0) hspos.le hKpos
      (hb i) (hD i) (by simp) le_rfl
      (by have := ypow_pos hk 166; nlinarith) hds (by simpa using dem_coef hk)
    linarith

/-- **A significant held chart after close shares cannot follow failed restorations.** -/
theorem sig_false610 (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2) {hP} {sR sS : Fin k → ℝ} {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {R : CakeSlot}
    {dem : Fin k → ℝ} (hb : ∀ i, st.bErr i ≤ dem i) (hD : ∀ i, D_tr i ≤ dem i)
    (hdem0 : ∀ i, 0 ≤ dem i)
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS dem)
      (.sharesClose acct held C R))
    (hsig : ∃ i, ypow k 600 * acct.effVal V inp i < sR i) : False := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht, -, hcovR, hheldR, -, hEt, -⟩ := H.lastFacts dst
  have hpw : ((recHeld (steps dst)).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := (List.pairwise_append.mp hcovR.rest_pw).1
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  have hp600 := ypow_pos hk 600
  set ev : Fin k → ℝ := fun a => TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) with hev
  set U : Fin k → ℝ := fun a => acct.effVal V inp a with hU_def
  have hUeq : ∀ a, U a = ev a + inp.mval V a pk.rem.toSet + inp.mval V a (d.anchor xR).toSet := by
    intro a
    show acct.effVal V inp a = _
    rw [hacct, d.effVal_retAcct G' xR 0 0 0 a]
    rw [show optSet d.C = pk.rem.toSet from optSet_some pk.rem]
    rfl
  have hev0 : ∀ a, 0 ≤ ev a := fun a => OracleDenseG3Restore.held_effVal_nonneg hheldR hk _
  have hheldv : ∀ a, TK.wslotEffVal (V (inp.reader a)) held = ev a := by
    intro a; rw [hheld, effVal_zeroStat]; rfl
  obtain ⟨i, hi⟩ := hsig
  rw [hsR i] at hi
  have hUi := hpos i
  have hgap : gGap k ≤ ypow k 600 / 2 := by
    unfold gGap
    have e : ypow k 19000 = ypow k 600 * ypow k 18400 := ypow_add' k (by norm_num)
    have h1 : ypow k 18400 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    rw [e]; nlinarith
  have hshr : ∀ a, ypow k 600 * U a ≤ 2 * ev a := by
    intro a
    have hUa := hpos a
    have h1 := (hshare a i).1
    rw [hheldv, hheldv] at h1
    have hi' : ypow k 600 < ev i / U i := by rw [lt_div_iff₀ hUi]; exact hi
    have h2 : ev i / U i - ev a / U a < gGap k := by
      have := (abs_lt.mp h1).1; linarith
    have h3 : ypow k 600 / 2 ≤ ev a / U a := by linarith
    rw [le_div_iff₀ hUa] at h3
    show ypow k 600 * acct.effVal V inp a ≤ 2 * ev a
    linarith
  have hevpos : ∀ a, 0 < ev a := by
    intro a
    have := hshr a
    have := mul_pos hp600 (hpos a)
    linarith
  rw [hEt] at hpw hheldR
  refine H.keep610 dst t ht (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · -- the bank bound, with half the significance
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hrem0 := (V (inp.reader a)).val_nonneg pk.rem.toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ (recHeld (steps dst)) = _; rw [hEt]
    have hP84 := OracleDenseG3F5Bridge.held_effVal_ge hheldR (V (inp.reader a)) hpw
    rw [← hevE] at hP84
    have hsh := hshr a
    rw [hUeq] at hsh
    have hm0 : 0 ≤ 2 * inp.mval V a pk.rem.toSet := mul_nonneg (by norm_num) (mval_nonneg a _)
    have hsh2 : ypow k 600 / 2 * (ev a + 2 * inp.mval V a pk.rem.toSet +
        inp.mval V a (d.anchor xR).toSet) ≤ 2 * ev a := by
      nlinarith [mul_nonneg hp600.le (hev0 a), mul_nonneg hp600.le hR0]
    have hb := bank610_of_share hk (hev0 a) hR0 hP84 hsh2
    have hrem := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps dst))).2.2.2 a)
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
    have h2000 : 0 ≤ 2 * ypow k 610 := by have := ypow_pos hk 610; positivity
    have hle : listVal (V (inp.reader a)) (remNB inp hk r pk steps dst) ≤
        2 * inp.mval V a pk.rem.toSet := by unfold remNB; linarith [hrem.2.2]
    rw [← hevE]
    have : 2 * ypow k 610 * (inp.mval V a (TK.wslotSet (lastHeld t)) +
        listVal (V (inp.reader a)) (remNB inp hk r pk steps dst)) ≤
        2 * ypow k 610 * ((V (inp.reader a)).val (TK.wslotSet (lastHeld t)) +
          2 * inp.mval V a pk.rem.toSet) :=
      mul_le_mul_of_nonneg_left (by unfold EnclosedLevelInput.mval at hle ⊢; linarith) h2000
    linarith
  · have := hevpos a
    show 0 < TK.wslotEffVal _ (lastHeld t)
    rw [← hEt]; exact this
  · -- the demands are below `N^{-100}` of the chart
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hrem0 := (V (inp.reader a)).val_nonneg pk.rem.toSet
    have hKR : KtaxF k * dem a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have hdem0 := hdem0 a
    have hsh := hshr a
    rw [hUeq] at hsh
    have hev' : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ (recHeld (steps dst)) = _; rw [hEt]
    rw [← hev']
    -- `K_tax dem ≤ R ≤ U ≤ 2 N^{600} ev`
    have hm0 : 0 ≤ inp.mval V a pk.rem.toSet := mval_nonneg a _
    have hRU : ypow k 600 * inp.mval V a (d.anchor xR).toSet ≤ 2 * ev a := by
      nlinarith [mul_nonneg hp600.le (hev0 a), mul_nonneg hp600.le hm0]
    have hp1245 := ypow_pos hk 1245
    have hdemR : dem a ≤ ypow k 1245 * inp.mval V a (d.anchor xR).toSet := by
      have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
      rw [hK] at hKR
      have := mul_le_mul_of_nonneg_left hKR hp1245.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp1245.ne', one_mul] at this
    have e : ypow k 1245 = ypow k 600 * (ypow k 100 * ypow k 545) := by
      rw [← ypow_add' k rfl, ← ypow_add' k rfl]
    have h545 : ypow k 545 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp100 := ypow_pos hk 100
    have hp545 := (ypow_pos hk 545).le
    have hq : 0 ≤ ypow k 100 * ypow k 545 := by positivity
    have hdem : dem a ≤ (ypow k 100 * ypow k 545) * (2 * ev a) := by
      rw [e] at hdemR
      have := mul_le_mul_of_nonneg_left hRU hq
      nlinarith
    have hb' := hb a
    have hD' := hD a
    have h2 : st.bErr a + D_tr a ≤ 2 * dem a := by linarith
    have h4 : 4 * ev a * (ypow k 100 * ypow k 545) ≤ ypow k 100 * ev a := by
      have := hev0 a
      nlinarith [mul_le_mul_of_nonneg_left h545 (mul_nonneg hp100.le this)]
    nlinarith

end Contra

section Unf

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol)

variable {n K k : ℕ}
variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- **The data of the unfunded exit are valid** once the held chart is at most `N^{-600}` of every
account, every account is the held chart, the remainder and the anchor, the anchor funds every
demand, and every row values the anchor below `N^{-83} c_i`. -/
theorem unfIn_valid610 (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2) {U RV : Fin k → ℝ}
    (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) ≤ ypow k 600 * U i)
    (hU : ∀ i, U i = TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) +
      inp.mval V i pk.rem.toSet + RV i)
    (hRdem : ∀ i, KtaxF k * demNB st D_tr i ≤ RV i)
    (hunf : ∀ i, RV i < ypow k 83 * cR r i) :
    PassOut.Valid C_w j₀ V inp blk r pk (.unfunded (unfIn inp st steps recut D_tr dst U)) := by
  intro hk'
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨t, ht, -, -, hheld, hM, hEt, hMt⟩ := H.lastFacts dst
  have htol : tolNB K k inp.j (steps dst) = lastTol K k inp.j t + xiTol k := by
    unfold tolNB; rw [ht]
  have hElen : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [hEt]
    exact OracleDenseF5Recut.lastHeld_length_le
      (H.children.Elen dst t (List.mem_of_getLast? ht))
  have hcap := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  refine ⟨H.cover dst, rfl, ?_, hM, hheld.refund_nonneg, fun e he => ?_, fun a => ?_, fun _ => ?_,
    hsmall, fun a => ?_, H.bErr_nonneg, fun a => le_max_left _ _, fun a => le_max_right _ _,
    fun a => lt_of_le_of_lt (hRdem a) (hunf a)⟩
  · show ∑ l, (parkE inp (fun _ => []) (recHeld (steps dst)) l).length ≤ _
    rw [sum_parkE_length]
    omega
  · rw [← floor_eq]; exact hheld.residual_floor e he
  · -- the posted probe of layout `dst`
    have h := H.probe dst t ht a
    show inp.G.rowShortfall (fun a l => postT V inp hk' r pk dst (recut dst) (fun _ => []) a l +
      TK.wslotRefundVal (V (inp.reader a)) (recHeld (steps dst)) l) (recMatch inp.M₀ (steps dst)) a ≤
        tolNB K k inp.j (steps dst) * TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) +
          st.bErr a + D_tr a
    rw [htol, hEt, hMt]
    exact h
  · show tolNB K k inp.j (steps dst) ≤ 1
    rw [htol]
    have h1 := OracleDenseF5ProbeBridge.lastTol_add_xi_le hinp hdense t
    have h2 := OracleDenseSmallEPayExits.atol_aff hinp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hα := a_tol_nonneg hk TK.A_trial inp.j
    have hα' : 0 ≤ a_tol TK.A_trial k inp.j / k := by positivity
    have : a_tol TK.A_trial k inp.j / k ≤ 1 := by
      have h3 : 8 * (1 : ℝ) * (a_tol TK.A_trial k inp.j / k) ≤
          8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) := by
        apply mul_le_mul_of_nonneg_right _ hα'
        nlinarith
      linarith
    linarith
  · -- the account is at most `3/2` of the reserve
    show U a ≤ 3 / 2 * cR r a
    have hs := hsmall a
    have hu := hU a
    have hrem : inp.mval V a pk.rem.toSet ≤ cR r a := by
      rw [cR_eq hinp hr a]
      exact (V (inp.reader a)).val_mono (rem_sub_C0 hpk.toValid)
    have hR := hunf a
    have hc := cR_nonneg' hinp hr a
    have h83 : ypow k 83 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have h600 : ypow k 600 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp600 := (ypow_pos hk 600).le
    have hU0 : 0 ≤ U a := by
      have := mval_nonneg (V := V) (inp := inp) a pk.rem.toSet
      have := OracleDenseG3Restore.held_effVal_nonneg hheld hk (V (inp.reader a))
      have hRV : 0 ≤ RV a := le_trans (mul_nonneg (KtaxF_pos hk).le ((H.D_nonneg a).trans (le_max_right _ _))) (hRdem a)
      linarith
    have h1 : U a ≤ ypow k 600 * U a + cR r a + ypow k 83 * cR r a := by linarith
    have h2 : ypow k 600 * U a ≤ 1 / 1000 * U a := mul_le_mul_of_nonneg_right h600 hU0
    have h3 : ypow k 83 * cR r a ≤ 1 / 1000 * cR r a := mul_le_mul_of_nonneg_right h83 hc
    linarith

end Unf

/-! ## Part 3: The fragmentation of grants on the awarded holdings

Every outcome of Section F.5 and of the funded exits holds grants built from the awarded holdings
of one layout. Up to order, such grants hold the family pieces of a block-ordered shape
(`OracleDenseF5Recut.famOf`) and the recut grants of the layout, and only `O(m)` further pieces:
the layout's other pieces, its arms (wherever the matching moved them), the packets, the held chart
and a few hosts. So we state the extended invariant once for grants that contain the family and the
recut grants and exceed them by at most `1500 m + 400` pieces (`fragNB_le`), and then check these
two conditions for every shape. -/

section FragGen

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5 (F5Data)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf)
open LeanCubic.UpperBound.OracleDenseF1Complete (RecutOK)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- What the fragmentation of grants on layout `a` needs beyond `NBHyp`: coarse child partitions,
the recut, and the joint blocks. -/
structure FragCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  co : OracleDenseFineRootTail.Coarse inp st
  rok : ∀ a, RecutOK V st blk a (steps a) (recut a)
  blocks : (Finset.univ.image blk).card ≤ Bmax K
  contig : ContigBlk (blk ∘ (stockOrder k).symm)

/-- **The extended invariant from a decomposition, with a payment** (as
`OracleDenseFinePayExits.frag_of_decomp_pay2_b`, from `NBHyp`). -/
theorem fragNB_decomp (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (a : Fin 2)
    {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.v2.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW fun l => g l ++ pay l)
    (hg : ∀ l, (g l).Perm (famOf r.v2.lay Fs Eh l ++ X l ++ recut a l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => g l ++ pay l := by
  have hinp := H.inp_valid
  have hdense := H.dense
  have hr := H.ready.v2
  have hrec := H.children.record a
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  have hst := H.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.v2.lay Fs Eh l ++ X l with hpl
  have hperm : ∀ l, (g l ++ pay l).Perm (pl l ++ (recut a l ++ pay l)) := by
    intro l
    refine ((hg l).append_right _).trans ?_
    simp only [hpl, List.append_assoc]
    exact List.Perm.refl _
  have hpw' : GrantsPW fun l => pl l ++ (recut a l ++ pay l) := hpw.perm hperm
  have hpwpl : GrantsPW pl := hpw'.split.1
  have hpwpp : GrantsPW fun l => pl l ++ pay l :=
    OracleDenseF1Complete.grantsPW_drop_mid (A := pl) (B := recut a) (C := pay) hpw'
  obtain ⟨hpwpl', hpwpay, hdpp⟩ := hpwpp.split
  obtain ⟨hruns, hlen⟩ := OracleDenseF5Recut.shapeRuns (blk := blk) hk hr.lay_ok hr.P_k hr.pos_eq
    (hr.base_raw hk) hFs hfc.contig Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hrunsU : blockRuns blk (fun l => pl l ++ pay l) ≤ blockRuns blk pl + blockRuns blk pay :=
    blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) hpwpl' hpwpay hdpp
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hshrink := H.children.shrink a
  have hstepFrag := H.children.frag a
  have hpost := (hfc.rok a).2.2
  rw [hsteps] at hrec hshrink hstepFrag hpost
  have hB := hfc.blocks
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 (hfc.co a) hrec hshrink blk hstepFrag hpost pl pay hpw'
    (fun l => (X l).length) (fun l => by
      have h1 := hlen l
      have h2 := hpaylen l
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 5 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 5 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact OracleDenseF5Recut.frag2_perm hfrag hperm

/-- **The extended invariant of grants that contain the family and the recut grants**, with a
payment, when they exceed them by at most `1500 m + 400` pieces. -/
theorem fragNB_le (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (a : Fin 2)
    {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.v2.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW fun l => g l ++ pay l)
    (hle : ∀ l, (famOf r.v2.lay Fs Eh l : Multiset CakeSlot) + (recut a l : Multiset CakeSlot) ≤
      (g l : Multiset CakeSlot))
    (hsum : ∑ l, (g l).length ≤ ∑ l, (famOf r.v2.lay Fs Eh l).length + ∑ l, (recut a l).length +
      (1500 * GlobalComplexity.stockM K inp.j + 400)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => g l ++ pay l := by
  set X : Fin k → List CakeSlot := fun l => (((g l : Multiset CakeSlot) -
    ((famOf r.v2.lay Fs Eh l : Multiset CakeSlot) + (recut a l : Multiset CakeSlot))).toList)
    with hXdef
  have hperm : ∀ l, (g l).Perm (famOf r.v2.lay Fs Eh l ++ X l ++ recut a l) :=
    fun l => OracleDenseF5Recut.perm_of_le (hle l)
  have hsp : ∑ l, (g l).length = ∑ l, (famOf r.v2.lay Fs Eh l).length +
      ∑ l, (X l).length + ∑ l, (recut a l).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hperm l).length_eq
    simpa only [List.length_append] using this
  exact fragNB_decomp H hfc a hFs Eh hEh X (by omega) hrunsP hpaylen hpw hperm

/-- **The extended invariant of grants that contain the family and the recut grants**, without a
payment. -/
theorem fragNB_le0 (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (a : Fin 2)
    {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.v2.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW g)
    (hle : ∀ l, (famOf r.v2.lay Fs Eh l : Multiset CakeSlot) + (recut a l : Multiset CakeSlot) ≤
      (g l : Multiset CakeSlot))
    (hsum : ∑ l, (g l).length ≤ ∑ l, (famOf r.v2.lay Fs Eh l).length + ∑ l, (recut a l).length +
      (1500 * GlobalComplexity.stockM K inp.j + 400)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk g := by
  have h := fragNB_le H hfc a hFs Eh hEh (pay := fun _ => [])
    (OracleDenseFinePayExits.blockRuns_nil_le blk hk hfc.contig) (fun _ => by simp)
    (g := g) (by simpa using hpw) hle hsum
  simpa using h

end FragGen

section HoldShape

open Classical
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf recMatch)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The arms that the stopped matching `M` places at title `l`. -/
noncomputable def armsNB (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) (l : Fin k) : List CakeSlot :=
  (Finset.univ.filter fun x => swapOwn r.v2.lay (flipE inp hk r pk M) x = l).toList.flatMap
    fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]

/-- **The pieces of the awarded holdings beyond the layout's pieces and the recut grants**: the
taken packets, the arms, and at the depot the other packets. -/
noncomputable def ZNB (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) (l : Fin k) : List CakeSlot :=
  tkAt inp hk r pk M l ++ armsNB inp hk r pk M l ++
    ((if l = depot₀ inp then nonNb inp r pk else []) ++
      (if l = depot₀ inp then untakenNb inp hk r pk M else []))

/-- **The holdings of Section F.5 in layout `a`**, as a multiset: the layout's pieces without the
arms, the recut grants, and the further pieces `ZNB`. -/
lemma holdNB_coe (a : Fin 2) (l : Fin k) :
    (holdNB inp hk r pk steps recut a l : Multiset CakeSlot) =
      (placedNoArms r.v2.lay a l : Multiset CakeSlot) + (recut a l : Multiset CakeSlot) +
        (ZNB inp hk r pk (recMatch inp.M₀ (steps a)) l : Multiset CakeSlot) := by
  unfold holdNB holdF5 awHold_nb awHold OracleLastStep2.ownedHold awBase calBase layX ZNB armsNB
  simp only [List.append_nil, ← Multiset.coe_add]
  abel

lemma holdNB_length (a : Fin 2) (l : Fin k) :
    (holdNB inp hk r pk steps recut a l).length =
      (placedNoArms r.v2.lay a l).length + (recut a l).length +
        (ZNB inp hk r pk (recMatch inp.M₀ (steps a)) l).length := by
  have h := congrArg Multiset.card (holdNB_coe (inp := inp) (hk := hk) (r := r) (pk := pk)
    (steps := steps) (recut := recut) a l)
  simpa only [Multiset.coe_card, Multiset.card_add] using h

lemma sum_ite_list_length (L : List CakeSlot) (d : Fin k) :
    ∑ l : Fin k, (if l = d then L else []).length = L.length := by
  rw [Finset.sum_eq_single d]
  · simp
  · intro l _ hl; simp [hl]
  · simp

lemma sum_tkAt_le (M : Fin k ≃ Fin k) :
    ∑ l, (tkAt inp hk r pk M l).length ≤ r.v2.lay.S.numForeground := by
  unfold tkAt
  simp only [List.length_map, Finset.length_toList]
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun s =>
    Taken inp hk r pk M s) (t := Finset.univ) (f := frontR inp hk r) (fun _ _ => Finset.mem_univ _)
  have e : ∀ l : Fin k, ((Finset.univ.filter fun s => Taken inp hk r pk M s).filter
      fun s => frontR inp hk r s = l).card =
      (Finset.univ.filter fun s => Taken inp hk r pk M s ∧ frontR inp hk r s = l).card := by
    intro l; rw [Finset.filter_filter]
  simp only [e] at h
  rw [← h]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma sum_armsNB (M : Fin k ≃ Fin k) :
    ∑ l, (armsNB inp hk r pk M l).length = 2 * r.v2.lay.S.numForeground := by
  have h := OracleDenseFinePayExits.sum_length_ownedHold (fun _ : Fin k => ([] : List CakeSlot))
    (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
    (swapOwn r.v2.lay (flipE inp hk r pk M))
  unfold OracleLastStep2.ownedHold at h
  simp only [List.nil_append, List.length_nil, Finset.sum_const_zero, zero_add,
    List.length_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  unfold armsNB
  rw [h]; ring

lemma nonNb_length_le : (nonNb inp r pk).length ≤ r.v2.lay.S.numForeground := by
  unfold nonNb
  simp only [List.length_map, Finset.length_toList]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma untakenNb_length_le (M : Fin k ≃ Fin k) :
    (untakenNb inp hk r pk M).length ≤ r.v2.lay.S.numForeground := by
  unfold untakenNb
  simp only [List.length_map, Finset.length_toList]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **The further pieces of the awarded holdings are at most `5 m_f`.** -/
lemma sum_ZNB_le (M : Fin k ≃ Fin k) :
    ∑ l, (ZNB inp hk r pk M l).length ≤ 5 * r.v2.lay.S.numForeground := by
  have e : ∀ l, (ZNB inp hk r pk M l).length = (tkAt inp hk r pk M l).length +
      (armsNB inp hk r pk M l).length + ((if l = depot₀ inp then nonNb inp r pk else []).length +
        (if l = depot₀ inp then untakenNb inp hk r pk M else []).length) := by
    intro l; unfold ZNB; simp only [List.length_append]
  rw [Finset.sum_congr rfl fun l _ => e l]
  simp only [Finset.sum_add_distrib, sum_ite_list_length]
  have h1 := sum_tkAt_le (inp := inp) (hk := hk) (r := r) (pk := pk) M
  have h2 := sum_armsNB (inp := inp) (hk := hk) (r := r) (pk := pk) M
  have h3 := nonNb_length_le (inp := inp) (r := r) (pk := pk)
  have h4 := untakenNb_length_le (inp := inp) (hk := hk) (r := r) (pk := pk) M
  omega

end HoldShape

section HoldCount

open Classical
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf recMatch)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The layout's pieces without the arms exceed the family by the depot's pieces and the home
pairs of the promoted and broken titles. -/
lemma placedNoArms_len_le (L : LayV2 k P) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) (l : Fin k) :
    (placedNoArms L a l).length ≤ (famOf L Fs Eh l).length +
      ((if l = L.d then 7 + L.depT.length else 0) + (if UnpromT L.S l then 0 else 2) +
        (if l ∈ Eh then 2 else 0)) := by
  unfold placedNoArms famOf extraV2
  by_cases hl : l = L.d
  · subst hl
    by_cases hu : UnpromT L.S L.d <;> by_cases he : L.d ∈ Eh <;> simp [hu, he] <;> omega
  · by_cases hu : UnpromT L.S l <;> by_cases he : l ∈ Eh <;> simp [hl, hu, he]

/-- **The holdings of Section F.5 exceed the family and the recut grants by `O(m)` pieces.** -/
theorem sum_holdNB_le (hr : r.Valid j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) :
    ∑ l, (holdNB inp hk r pk steps recut a l).length ≤
      ∑ l, (famOf r.v2.lay Fs Eh l).length + ∑ l, (recut a l).length +
        (1009 * r.v2.P.m + 31 + 2 * Eh.card) := by
  have hS := hr.v2.stock_valid
  have hprom := card_promTitles_le hS
  have hnf := OracleDenseC2Prelim.nf_le_m hS
  have hdep := hr.v2.depT_len
  have hZ := sum_ZNB_le (inp := inp) (hk := hk) (r := r) (pk := pk) (recMatch inp.M₀ (steps a))
  have h1 : ∑ l, (holdNB inp hk r pk steps recut a l).length =
      ∑ l, (placedNoArms r.v2.lay a l).length + ∑ l, (recut a l).length +
        ∑ l, (ZNB inp hk r pk (recMatch inp.M₀ (steps a)) l).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => holdNB_length a l
  have h2 : ∑ l, (placedNoArms r.v2.lay a l).length ≤ ∑ l, (famOf r.v2.lay Fs Eh l).length +
      (7 + r.v2.lay.depT.length + 2 * (promTitles r.v2.lay.S).card + 2 * Eh.card) := by
    refine (Finset.sum_le_sum fun l _ => placedNoArms_len_le r.v2.lay a Fs Eh l).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e2 : ∑ l : Fin k, (if UnpromT r.v2.lay.S l then 0 else 2) =
        2 * (promTitles r.v2.lay.S).card := by
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      unfold promTitles
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp_all
    have e3 : ∑ l : Fin k, (if l ∈ Eh then 2 else 0) = 2 * Eh.card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [e2, e3]
  omega

end HoldCount

section RebShape

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5 (F5Data)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf recMatch shellByPos)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The family of a title, with its broken backup, is among its base, its new shell grant and its
two home backups. -/
lemma famOf_EH_le {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) (l : Fin k) :
    (famOf L Fs Eh l : Multiset CakeSlot) + (if l ∈ Eh then {atom L.S (.home l 0)} else 0) ≤
      {L.base l} + (if l = L.d then 0 else {Fs l}) +
        ({atom L.S (.home l 0)} + {atom L.S (.home l 1)}) := by
  unfold famOf
  split_ifs <;>
  · rw [Multiset.le_iff_count]
    intro x
    simp only [← Multiset.coe_add, Multiset.coe_count, Multiset.count_add, Multiset.count_singleton,
      Multiset.count_zero, List.count_cons, List.count_nil, List.append_nil,
      List.nil_append, Multiset.coe_singleton]
    split_ifs <;> simp_all

/-- The layout's pieces at a title contain its base, its shell grant, its home pair and, at the
depot, any sub-multiset of its whole special slots. -/
lemma pNA_ge {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) (l : Fin k)
    (Hd : Multiset CakeSlot)
    (hHd : l = L.d → Hd ≤ (((extraV2 k L.S.numForeground a).map (atom L.S) : List CakeSlot) :
      Multiset CakeSlot)) :
    {L.base l} + {L.sg a l} + ({atom L.S (.home l 0)} + {atom L.S (.home l 1)}) +
        (if l = L.d then Hd else 0) ≤ (placedNoArms L a l : Multiset CakeSlot) := by
  unfold placedNoArms
  by_cases hl : l = L.d
  · rw [ite_eq_left hl, ite_eq_left hl]
    have e : (([L.base l, L.sg a l, atom L.S (.home l 0), atom L.S (.home l 1)] ++
        ((extraV2 k L.S.numForeground a).map (atom L.S) ++ L.depT.map Prod.fst) : List CakeSlot) :
          Multiset CakeSlot) = {L.base l} + {L.sg a l} +
          ({atom L.S (.home l 0)} + {atom L.S (.home l 1)}) +
          ((((extraV2 k L.S.numForeground a).map (atom L.S) : List CakeSlot) : Multiset CakeSlot) +
            ((L.depT.map Prod.fst : List CakeSlot) : Multiset CakeSlot)) := by
      simp only [← Multiset.coe_add, List.cons_append, List.nil_append, ← Multiset.cons_coe,
        ← Multiset.singleton_add]
      abel
    rw [e]
    exact add_le_add le_rfl ((hHd hl).trans (Multiset.le_add_right _ _))
  · rw [ite_eq_right hl, ite_eq_right hl]
    simp only [List.append_nil, add_zero, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil]
    exact le_of_eq (by abel)

/-- **The rebalanced grants of the retained layout**, as multisets: the new shell grant and, at the
depot, the anchor's suffix, in place of the old shell grant and the anchor host. -/
lemma reb_coeNB (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).rebGrants G' xR l : Multiset CakeSlot) +
        {r.v2.lay.sg dst l} + (if l = depot₀ inp then {r.v2.st.anchorHost} else 0) =
      {G' ((shellTitle (depot₀ inp)).symm l)} +
        (if l = depot₀ inp then {r.v2.st.anchorHost.suffixAt xR} else 0) +
        (holdNB inp hk r pk steps recut dst l : Multiset CakeSlot) := by
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd
  have hz : (d.titleOrder.symm l).val = 0 ↔ l = depot₀ inp := by
    rw [d.pos_zero_iff]
    show l = shellTitle (depot₀ inp) ⟨0, hk⟩ ↔ _
    rw [shellTitle_zero hk]
  have hS : d.shellGrants (d.titleOrder.symm l) = r.v2.lay.sg dst l := by
    show shellByPos inp r.v2.st dst ((shellTitle (depot₀ inp)).symm l) = _
    unfold shellByPos
    rw [Equiv.apply_symm_apply, (hr.v2.shells dst).1]
  have hperm := retGrantsNB_perm (pk := pk) (steps := steps) (recut := recut) hinp hr dst hP
    sR sS dem l
  rw [← Multiset.coe_eq_coe] at hperm
  rw [hperm]
  unfold F5Data.rebGrants F5Data.retGrants F5Data.shellPart
  rw [hS]
  have hA : d.anchorHost = r.v2.st.anchorHost := rfl
  have hG : G' (d.titleOrder.symm l) = G' ((shellTitle (depot₀ inp)).symm l) := rfl
  rw [hA, hG]
  by_cases hl : l = depot₀ inp
  · rw [ite_eq_left (hz.mpr hl), ite_eq_left (hz.mpr hl), ite_eq_left hl, ite_eq_left hl]
    simp only [List.cons_append, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    abel
  · rw [ite_eq_right (fun h => hl (hz.mp h)), ite_eq_right (fun h => hl (hz.mp h)),
      ite_eq_right hl, ite_eq_right hl]
    simp only [List.cons_append, List.nil_append, ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel

/-- The rebalanced grants have as many pieces as the holdings. -/
lemma sum_rebNB (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) :
    ∑ l, ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).rebGrants G' xR l).length =
      ∑ l, (holdNB inp hk r pk steps recut dst l).length := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrArg Multiset.card (reb_coeNB (pk := pk) (steps := steps) (recut := recut)
    (hP := hP) (sR := sR) (sS := sS) (dem := dem) hinp hr G' xR l)
  simp only [Multiset.card_add, Multiset.coe_card, Multiset.card_singleton] at h
  split_ifs at h <;> simp only [Multiset.card_singleton, Multiset.card_zero] at h <;> omega

/-- **The rebalanced grants contain the family, the recut grants and the hosts.** For the titles
of `Eh`, also the home backup `0`, and at the depot also the multiset `Hs` of whole special slots
other than the anchor host. -/
lemma famOf_le_rebNB (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (Eh : Finset (Fin k))
    (Hs : Multiset CakeSlot)
    (hHs : Hs + {r.v2.st.anchorHost} ≤
      (((extraV2 k r.v2.lay.S.numForeground dst).map (atom r.v2.lay.S) : List CakeSlot) :
        Multiset CakeSlot)) (l : Fin k) :
    (famOf r.v2.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) Eh l : Multiset CakeSlot) +
        (if l ∈ Eh then {atom r.v2.lay.S (.home l 0)} else 0) +
        (if l = depot₀ inp then Hs else 0) + (recut dst l : Multiset CakeSlot) ≤
      ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).rebGrants G' xR l :
        Multiset CakeSlot) := by
  have hd : r.v2.lay.d = depot₀ inp := hr.v2.lay_d
  have hid := reb_coeNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
    (sS := sS) (dem := dem) hinp hr G' xR l
  have hhold := holdNB_coe (inp := inp) (hk := hk) (r := r) (pk := pk) (steps := steps)
    (recut := recut) dst l
  set G := G' ((shellTitle (depot₀ inp)).symm l) with hGdef
  set A := r.v2.st.anchorHost
  set h0 := atom r.v2.lay.S (.home l 0)
  set h1 := atom r.v2.lay.S (.home l 1)
  set DA : Multiset CakeSlot := if l = depot₀ inp then {A} else 0 with hDA
  set DH : Multiset CakeSlot := if l = depot₀ inp then Hs else 0 with hDH
  set EH : Multiset CakeSlot := if l ∈ Eh then {h0} else 0 with hEH
  set DG : Multiset CakeSlot := if l = depot₀ inp then 0 else {G} with hDG
  set Fm' := famOf r.v2.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) Eh l
  set Z := ZNB inp hk r pk (recMatch inp.M₀ (steps dst)) l
  set reb := (mkF5NB inp hk r pk dst steps recut hP sR sS dem).rebGrants G' xR l
  -- the family with the broken backup
  have h1' : (Fm' : Multiset CakeSlot) + EH ≤ {r.v2.lay.base l} + DG + ({h0} + {h1}) := by
    have h := famOf_EH_le r.v2.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) Eh l
    rw [hd] at h
    exact h
  -- the layout's pieces contain the family, the shell grant and the depot's hosts
  have hDHA : DH + DA = if l = r.v2.lay.d then Hs + {A} else 0 := by
    rw [hDH, hDA, hd]; split_ifs <;> simp
  have h2 : {r.v2.lay.base l} + {r.v2.lay.sg dst l} + ({h0} + {h1}) + (DH + DA) ≤
      (placedNoArms r.v2.lay dst l : Multiset CakeSlot) := by
    rw [hDHA]
    exact pNA_ge r.v2.lay dst l (Hs + {A}) (fun _ => hHs)
  have hDG : DG ≤ {G} := by rw [hDG]; split_ifs <;> simp
  have h3 : ((Fm' : Multiset CakeSlot) + EH + DH + (recut dst l : Multiset CakeSlot)) +
      ({r.v2.lay.sg dst l} + DA) ≤ (reb : Multiset CakeSlot) + ({r.v2.lay.sg dst l} + DA) := by
    calc ((Fm' : Multiset CakeSlot) + EH + DH + (recut dst l : Multiset CakeSlot)) +
          ({r.v2.lay.sg dst l} + DA)
        = ((Fm' : Multiset CakeSlot) + EH) + (DH + DA) + {r.v2.lay.sg dst l} +
          (recut dst l : Multiset CakeSlot) := by abel
      _ ≤ ({r.v2.lay.base l} + DG + ({h0} + {h1})) + (DH + DA) + {r.v2.lay.sg dst l} +
          (recut dst l : Multiset CakeSlot) := by
          gcongr
      _ = DG + ({r.v2.lay.base l} + {r.v2.lay.sg dst l} + ({h0} + {h1}) + (DH + DA)) +
          (recut dst l : Multiset CakeSlot) := by abel
      _ ≤ {G} + (placedNoArms r.v2.lay dst l : Multiset CakeSlot) +
          (recut dst l : Multiset CakeSlot) := by
          gcongr
      _ ≤ {G} + (if l = depot₀ inp then {A.suffixAt xR} else 0) +
          ((placedNoArms r.v2.lay dst l : Multiset CakeSlot) + (recut dst l : Multiset CakeSlot) +
            (Z : Multiset CakeSlot)) := by
          rw [add_assoc ({G} : Multiset CakeSlot)]
          rw [add_assoc ({G} : Multiset CakeSlot)]
          refine add_le_add le_rfl ?_
          calc (placedNoArms r.v2.lay dst l : Multiset CakeSlot) + (recut dst l : Multiset CakeSlot)
              ≤ (placedNoArms r.v2.lay dst l : Multiset CakeSlot) +
                (recut dst l : Multiset CakeSlot) + (Z : Multiset CakeSlot) :=
                Multiset.le_add_right _ _
            _ ≤ _ := Multiset.le_add_left _ _
      _ = (reb : Multiset CakeSlot) + ({r.v2.lay.sg dst l} + DA) := by
          rw [← hhold, ← add_assoc, hid]
  exact (add_le_add_iff_right _).mp h3

/-- The rebalanced shells, by title, are a consecutive cut in the depot-first stock order. -/
lemma rebal_partNB (hr : r.Valid j₀ V inp) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} {G' : Fin k → CakeSlot}
    (hpart : IsConsecutiveShellPartition (mkF5NB inp hk r pk dst steps recut hP sR sS dem).hk
      (mkF5NB inp hk r pk dst steps recut hP sR sS dem).shell G') :
    IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      fun i => (fun t => G' ((shellTitle (depot₀ inp)).symm t)) (shellTitle r.v2.lay.d i) := by
  rw [hr.v2.lay_d]
  show IsConsecutiveShellPartition hk _
    (fun i => G' ((shellTitle (depot₀ inp)).symm (shellTitle (depot₀ inp) i)))
  simp only [Equiv.symm_apply_apply]
  exact hpart

/-- The depot of the audit data is the stock's depot. -/
lemma mkF5NB_depot {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} :
    (mkF5NB inp hk r pk dst steps recut hP sR sS dem).depot = depot₀ inp :=
  shellTitle_zero hk (depot₀ inp)

end RebShape

section CropNB

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5 (F5Data hostPart)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (srcRestOf swapGrants movePiece)
open LeanCubic.UpperBound.OracleDenseH1Recut (GrantsPW SlotsPW)

variable {k : ℕ}

/-- A nonempty piece occurs at most once in a list of pairwise disjoint pieces. -/
lemma count_le_one_of_pw {x : CakeSlot} (hx : x.toSet.Nonempty) :
    ∀ {L : List CakeSlot}, SlotsPW L → L.count x ≤ 1
  | [], _ => by simp
  | y :: L, h => by
      obtain ⟨hy, hL⟩ := List.pairwise_cons.mp h
      by_cases hxy : y = x
      · subst hxy
        have hn : y ∉ L := fun hm => by
          obtain ⟨z, hz⟩ := hx
          exact Set.disjoint_left.mp (hy y hm) hz hz
        rw [List.count_cons_self, List.count_eq_zero_of_not_mem hn]
      · rw [List.count_cons_of_ne hxy]
        exact count_le_one_of_pw hx hL

/-- A nonempty piece of one title occurs in no other title. -/
lemma count_eq_zero_of_title {g : Fin k → List CakeSlot} (hpw : GrantsPW g) {x : CakeSlot}
    (hx : x.toSet.Nonempty) {a l : Fin k} (hxa : x ∈ g a) (hl : l ≠ a) :
    Multiset.count x (g l : Multiset CakeSlot) = 0 := by
  rw [Multiset.coe_count, List.count_eq_zero]
  intro hm
  obtain ⟨z, hz⟩ := hx
  have h1 : z ∈ TK.slotListSet (g a) :=
    OracleDenseAuditG3.subset_slotListSet hxa hz
  have h2 : z ∈ TK.slotListSet (g l) :=
    OracleDenseAuditG3.subset_slotListSet hm hz
  exact Set.disjoint_left.mp (hpw.disj hl) h2 h1

/-- Moving a piece does not change the count of another piece. -/
lemma count_movePiece_ne {x Y : CakeSlot} (hx : x ≠ Y) (a b : Fin k) (g : Fin k → List CakeSlot)
    (l : Fin k) :
    Multiset.count x (movePiece Y a b g l : Multiset CakeSlot) =
      Multiset.count x (g l : Multiset CakeSlot) := by
  unfold movePiece
  split_ifs
  · rfl
  · rw [← Multiset.coe_erase, Multiset.count_erase_of_ne hx]
  · rw [← Multiset.cons_coe, Multiset.count_cons_of_ne hx]
  · rfl

lemma length_movePiece_le (Y : CakeSlot) (a b : Fin k) (g : Fin k → List CakeSlot) (l : Fin k) :
    (movePiece Y a b g l).length ≤ (g l).length + (if l = b then 1 else 0) := by
  unfold movePiece
  by_cases hab : a = b
  · rw [ite_eq_left hab]; omega
  · rw [ite_eq_right hab]
    by_cases hla : l = a
    · rw [ite_eq_left hla]
      exact List.length_erase_le.trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hla]
      by_cases hlb : l = b
      · rw [ite_eq_left hlb, ite_eq_left hlb]; simp
      · rw [ite_eq_right hlb, ite_eq_right hlb]; omega

lemma sum_movePiece_le (Y : CakeSlot) (a b : Fin k) (g : Fin k → List CakeSlot) :
    ∑ l, (movePiece Y a b g l).length ≤ ∑ l, (g l).length + 1 := by
  refine (Finset.sum_le_sum fun l _ => length_movePiece_le Y a b g l).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The remaining grants of the source layout have at most four more pieces. -/
lemma sum_srcRestOf_le (A T : CakeSlot) (B₀ B₁ : Fin k → CakeSlot) (d : Fin k)
    (g : Fin k → List CakeSlot) (lR lQ : Fin k) :
    ∑ l, (srcRestOf A T B₀ B₁ d g lR lQ l).length ≤ ∑ l, (g l).length + 4 := by
  have h1 : ∀ l, (srcRestOf A T B₀ B₁ d g lR lQ l).length ≤
      (swapGrants A T B₀ B₁ d g lR lQ l).length := fun l =>
    List.length_erase_le.trans List.length_erase_le
  refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
  unfold swapGrants
  have e1 := sum_movePiece_le A d lR g
  have e2 := sum_movePiece_le T d lQ (movePiece A d lR g)
  have e3 := sum_movePiece_le (B₀ lR) lR d (movePiece T d lQ (movePiece A d lR g))
  have e4 := sum_movePiece_le (B₁ lQ) lQ d (movePiece (B₀ lR) lR d
    (movePiece T d lQ (movePiece A d lR g)))
  omega

/-- **The remaining grants of the source layout keep every piece that is not moved.** If the
pieces `F l` of title `l`, together with the moved pieces of `l`, lie in the grants of `l`, then
`F l` lies in the remaining grants. The moved pieces are nonempty and occur once, since the grants
are pairwise disjoint. -/
lemma srcRest_ge {A T : CakeSlot} {B₀ B₁ : Fin k → CakeSlot} {d : Fin k}
    {g : Fin k → List CakeSlot} (hpw : GrantsPW g) (hA : A ∈ g d) (hT : T ∈ g d)
    (hB₀ : ∀ l, B₀ l ∈ g l) (hB₁ : ∀ l, B₁ l ∈ g l) (hAne : A.toSet.Nonempty)
    (hTne : T.toSet.Nonempty) (hB₀ne : ∀ l, (B₀ l).toSet.Nonempty)
    (hB₁ne : ∀ l, (B₁ l).toSet.Nonempty) (F : Fin k → Multiset CakeSlot) (lR lQ : Fin k)
    (hF : ∀ l, F l + (if l = d then {A} + {T} else 0) + (if l = lR then {B₀ lR} else 0) +
      (if l = lQ then {B₁ lQ} else 0) ≤ (g l : Multiset CakeSlot)) (l : Fin k) :
    F l ≤ (srcRestOf A T B₀ B₁ d g lR lQ l : Multiset CakeSlot) := by
  have hFg : F l ≤ (g l : Multiset CakeSlot) := by
    refine le_trans ?_ (hF l)
    rw [add_assoc, add_assoc]
    exact Multiset.le_add_right _ _
  -- a moved piece does not occur in `F l`
  have hzero : ∀ (x : CakeSlot) (a : Fin k), x.toSet.Nonempty → x ∈ g a →
      (l = a → F l + {x} ≤ (g l : Multiset CakeSlot)) → Multiset.count x (F l) = 0 := by
    intro x a hx hxa hle
    by_cases hla : l = a
    · have h1 := Multiset.count_le_of_le x (hle hla)
      rw [Multiset.count_add, Multiset.count_singleton_self] at h1
      have h2 : Multiset.count x (g l : Multiset CakeSlot) ≤ 1 := by
        rw [Multiset.coe_count]; exact count_le_one_of_pw hx (hpw.pw l)
      omega
    · have h1 := Multiset.count_le_of_le x hFg
      rw [count_eq_zero_of_title hpw hx hxa hla] at h1
      omega
  have hA0 : Multiset.count A (F l) = 0 := by
    refine hzero A d hAne hA fun hl => ?_
    have h := hF l
    rw [ite_eq_left hl] at h
    exact le_trans (by
      rw [show F l + ({A} + {T}) = F l + {A} + {T} by abel, add_assoc (F l + {A} + {T}),
        add_assoc (F l + {A})]
      exact Multiset.le_add_right _ _) h
  have hT0 : Multiset.count T (F l) = 0 := by
    refine hzero T d hTne hT fun hl => ?_
    have h := hF l
    rw [ite_eq_left hl] at h
    exact le_trans (by
      rw [show F l + ({A} + {T}) = F l + {T} + {A} by abel, add_assoc (F l + {T} + {A}),
        add_assoc (F l + {T})]
      exact Multiset.le_add_right _ _) h
  have hB₀0 : Multiset.count (B₀ lR) (F l) = 0 := by
    refine hzero (B₀ lR) lR (hB₀ne lR) (hB₀ lR) fun hl => ?_
    have h := hF l
    rw [ite_eq_left hl] at h
    exact le_trans (by
      rw [show F l + (if l = d then {A} + {T} else 0) + {B₀ lR} = F l + {B₀ lR} +
        (if l = d then {A} + {T} else 0) by abel, add_assoc (F l + {B₀ lR})]
      exact Multiset.le_add_right _ _) h
  have hB₁0 : Multiset.count (B₁ lQ) (F l) = 0 := by
    refine hzero (B₁ lQ) lQ (hB₁ne lQ) (hB₁ lQ) fun hl => ?_
    have h := hF l
    rw [ite_eq_left hl] at h
    exact le_trans (by
      rw [show F l + (if l = d then {A} + {T} else 0) + (if l = lR then {B₀ lR} else 0) +
        {B₁ lQ} = F l + {B₁ lQ} + ((if l = d then {A} + {T} else 0) +
          (if l = lR then {B₀ lR} else 0)) by abel]
      exact Multiset.le_add_right _ _) h
  rw [Multiset.le_iff_count]
  intro x
  by_cases hxA : x = A
  · subst hxA; rw [hA0]; exact Nat.zero_le _
  by_cases hxT : x = T
  · subst hxT; rw [hT0]; exact Nat.zero_le _
  by_cases hx0 : x = B₀ lR
  · subst hx0; rw [hB₀0]; exact Nat.zero_le _
  by_cases hx1 : x = B₁ lQ
  · subst hx1; rw [hB₁0]; exact Nat.zero_le _
  unfold srcRestOf swapGrants
  rw [← Multiset.coe_erase, ← Multiset.coe_erase, Multiset.count_erase_of_ne hxT,
    Multiset.count_erase_of_ne hxA, count_movePiece_ne hx1, count_movePiece_ne hx0,
    count_movePiece_ne hxT, count_movePiece_ne hxA]
  exact Multiset.count_le_of_le x hFg

end CropNB

section DoneFrag

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5 (F5Data hostPart F5Hyp)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseH1Recut (GrantsPW SlotsPW)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (DenseOutFrag2 DenseGrantsFrag2
  denseOutFrag2_discrepancy)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (srcRestOf)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf recMatch recHeld shellByPos homeB F5DoneShape)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- The family of a title with two broken home pairs, together with the moved backups, is among
its base, its shell grant and its two home backups. -/
lemma famOf_EH2_le {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (Fs : Fin k → CakeSlot)
    (lR lQ l : Fin k) :
    (famOf L Fs {lR, lQ} l : Multiset CakeSlot) +
        (if l = lR then {atom L.S (.home lR 0)} else 0) +
        (if l = lQ then {atom L.S (.home lQ 1)} else 0) ≤
      {L.base l} + (if l = L.d then 0 else {Fs l}) +
        ({atom L.S (.home l 0)} + {atom L.S (.home l 1)}) := by
  unfold famOf
  by_cases hR : l = lR
  · subst hR
    split_ifs <;>
    · rw [Multiset.le_iff_count]
      intro x
      simp only [← Multiset.coe_add, Multiset.coe_count, Multiset.count_add,
        Multiset.count_singleton, Multiset.count_zero, List.count_cons, List.count_nil,
        List.append_nil, List.nil_append, Multiset.coe_singleton]
      split_ifs <;> simp_all
  · by_cases hQ : l = lQ
    · subst hQ
      split_ifs <;>
      · rw [Multiset.le_iff_count]
        intro x
        simp only [← Multiset.coe_add, Multiset.coe_count, Multiset.count_add,
          Multiset.count_singleton, Multiset.count_zero, List.count_cons, List.count_nil,
          List.append_nil, List.nil_append, Multiset.coe_singleton]
        split_ifs <;> simp_all
    · split_ifs <;>
      · rw [Multiset.le_iff_count]
        intro x
        simp only [← Multiset.coe_add, Multiset.coe_count, Multiset.count_add,
          Multiset.count_singleton, Multiset.count_zero, List.count_cons, List.count_nil,
          List.append_nil, List.nil_append, Multiset.coe_singleton]
        split_ifs <;> simp_all

/-- **The two-crop account contains the source layout's family and recut grants.** -/
lemma crop_leNB (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) (l : Fin k) :
    (famOf r.v2.lay (r.v2.lay.sg dst.rev) {lR, lQ} l : Multiset CakeSlot) +
        (recut dst.rev l : Multiset CakeSlot) ≤
      ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).cropGrants lR lQ xR Q l :
        Multiset CakeSlot) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hd : r.v2.lay.d = depot₀ inp := hr.v2.lay_d
  set src := dst.rev with hsrc
  obtain ⟨u, hu, -, hcovS, -, -, -, -⟩ := H.lastFacts src
  have hpw : GrantsPW (holdNB inp hk r pk steps recut src) :=
    GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover hcovS)
  obtain ⟨hmA, hmT, hmB₀, hmB₁⟩ := holdNB_swap_mem (pk := pk) (steps := steps) (recut := recut)
    (hk := hk) hr src
  have hss : src.rev = dst := Fin.rev_rev dst
  rw [hss] at hmT
  obtain ⟨hne, -, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr.v2
  have hAne : r.v2.st.anchorHost.toSet.Nonempty := by rw [hr.v2.anchor]; exact hne 6
  set A := r.v2.st.anchorHost with hA
  set T := atom r.v2.lay.S (.sp (tI dst)) with hT
  -- the moved pieces lie at their titles, beside the family and the recut grants
  have hF : ∀ l, ((famOf r.v2.lay (r.v2.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
      (recut src l : Multiset CakeSlot)) + (if l = depot₀ inp then {A} + {T} else 0) +
      (if l = lR then {homeB r.v2 0 lR} else 0) + (if l = lQ then {homeB r.v2 1 lQ} else 0) ≤
      (holdNB inp hk r pk steps recut src l : Multiset CakeSlot) := by
    intro l
    rw [holdNB_coe]
    have h1 := famOf_EH2_le r.v2.lay (r.v2.lay.sg src) lR lQ l
    have hAT : l = r.v2.lay.d → {A} + {T} ≤ (((extraV2 k r.v2.lay.S.numForeground src).map
        (atom r.v2.lay.S) : List CakeSlot) : Multiset CakeSlot) := by
      intro _
      rw [hA, hr.v2.anchor, hT, ← hss, ← OracleDenseC2Prelim.tO_eq]
      unfold extraV2
      simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, ← Multiset.singleton_add]
      rw [Multiset.le_iff_exists_add]
      exact ⟨{atom r.v2.lay.S (.sp (wO src))} + ({atom r.v2.lay.S (.sp 2)} +
        ({atom r.v2.lay.S (.sp 3)} + ({atom r.v2.lay.S (.sp 7)} + ↑([] : List CakeSlot)))), by
          abel⟩
    have h2 := pNA_ge r.v2.lay src l ({A} + {T}) hAT
    have hsg : (if l = r.v2.lay.d then 0 else {r.v2.lay.sg src l} : Multiset CakeSlot) ≤
        {r.v2.lay.sg src l} := by split_ifs <;> simp
    have hB : (if l = lR then {homeB r.v2 0 lR} else 0 : Multiset CakeSlot) =
        (if l = lR then {atom r.v2.lay.S (.home lR 0)} else 0) := rfl
    have hB' : (if l = lQ then {homeB r.v2 1 lQ} else 0 : Multiset CakeSlot) =
        (if l = lQ then {atom r.v2.lay.S (.home lQ 1)} else 0) := rfl
    rw [hB, hB', ← hd]
    calc (famOf r.v2.lay (r.v2.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
          (recut src l : Multiset CakeSlot) + (if l = r.v2.lay.d then {A} + {T} else 0) +
          (if l = lR then {atom r.v2.lay.S (.home lR 0)} else 0) +
          (if l = lQ then {atom r.v2.lay.S (.home lQ 1)} else 0)
        = ((famOf r.v2.lay (r.v2.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
            (if l = lR then {atom r.v2.lay.S (.home lR 0)} else 0) +
            (if l = lQ then {atom r.v2.lay.S (.home lQ 1)} else 0)) +
          (if l = r.v2.lay.d then {A} + {T} else 0) + (recut src l : Multiset CakeSlot) := by
          abel
      _ ≤ ({r.v2.lay.base l} + (if l = r.v2.lay.d then 0 else {r.v2.lay.sg src l}) +
            ({atom r.v2.lay.S (.home l 0)} + {atom r.v2.lay.S (.home l 1)})) +
          (if l = r.v2.lay.d then {A} + {T} else 0) + (recut src l : Multiset CakeSlot) := by
          gcongr
      _ ≤ ({r.v2.lay.base l} + {r.v2.lay.sg src l} +
            ({atom r.v2.lay.S (.home l 0)} + {atom r.v2.lay.S (.home l 1)}) +
          (if l = r.v2.lay.d then {A} + {T} else 0)) + (recut src l : Multiset CakeSlot) := by
          gcongr
      _ ≤ (placedNoArms r.v2.lay src l : Multiset CakeSlot) + (recut src l : Multiset CakeSlot) := by
          gcongr
      _ ≤ _ := Multiset.le_add_right _ _
  have h := srcRest_ge hpw hmA hmT hmB₀ hmB₁ hAne (hne _)
    (fun l => OracleDenseF5Recut.v2_home_nonempty hinp hr.v2 (l, 0))
    (fun l => OracleDenseF5Recut.v2_home_nonempty hinp hr.v2 (l, 1))
    (fun l => (famOf r.v2.lay (r.v2.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
      (recut src l : Multiset CakeSlot)) lR lQ hF l
  refine h.trans ?_
  show _ ≤ ((hostPart _ _ lR lQ l ++ _ : List CakeSlot) : Multiset CakeSlot)
  rw [← Multiset.coe_add]
  exact Multiset.le_add_left _ _

/-- The two-crop account has at most seven more pieces than the source holdings. -/
lemma sum_cropNB {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) :
    ∑ l, ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).cropGrants lR lQ xR Q l).length ≤
      ∑ l, (holdNB inp hk r pk steps recut dst.rev l).length + 7 := by
  have e : ∀ l, ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).cropGrants lR lQ xR Q l).length =
      (if l = lR then 1 else 0) + (if l = lQ then 2 else 0) +
        (srcRestOf r.v2.st.anchorHost (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0)
          (homeB r.v2 1) (depot₀ inp) (holdNB inp hk r pk steps recut dst.rev) lR lQ l).length := by
    intro l
    show (hostPart _ _ lR lQ l ++ _).length = _
    rw [List.length_append, OracleDenseF5Recut.length_hostPart]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
    rfl
  rw [Finset.sum_congr rfl fun l _ => e l]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := sum_srcRestOf_le r.v2.st.anchorHost (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0)
    (homeB r.v2 1) (depot₀ inp) (holdNB inp hk r pk steps recut dst.rev) lR lQ
  omega

/-- **Every outcome of Section F.5 on the awarded holdings satisfies the extended fragmentation
invariant** (the analogue of `OracleDenseF5Recut.f5FragOK_of`). -/
theorem fragNB_done (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (dst : Fin 2)
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} {out : EnclosedLevelOutcome k}
    (hshape : F5DoneShape inp (mkF5NB inp hk r pk dst steps recut hP sR sS dem) out)
    (hsem : out.Sem C_w V inp) : DenseOutFrag2 K inp.j inp.G inp.reader blk out := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd_def
  have hpw := OracleDenseF1Complete.grantsPW_outGrants hsem
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hlenE : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := H.held_len dst
  -- the retained shapes
  have hreb : ∀ (G' : Fin k → CakeSlot) (xR : ℝ) (Y : Fin k → List CakeSlot),
      IsConsecutiveShellPartition d.hk d.shell G' →
      ∑ l, (Y l).length ≤ GlobalComplexity.stockM K inp.j + 10 →
      GrantsPW (fun l => d.rebGrants G' xR l ++ Y l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => d.rebGrants G' xR l ++ Y l) := by
    intro G' xR Y hpart hY hpwY
    have hFs := rebal_partNB hr hpart
    refine fragNB_le0 H hfc dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) hFs ∅
      (by simp) hpwY (fun l => ?_) ?_
    · have h := famOf_le_rebNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
        (sS := sS) (dem := dem) hinp hr G' xR ∅ 0 (by
          rw [zero_add, hr.v2.anchor]
          unfold extraV2
          simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, ← Multiset.singleton_add]
          rw [Multiset.le_iff_exists_add]
          exact ⟨{atom r.v2.lay.S (.sp (wO dst))} + ({atom r.v2.lay.S (.sp (tO dst))} +
            ({atom r.v2.lay.S (.sp 2)} + ({atom r.v2.lay.S (.sp 3)} + ({atom r.v2.lay.S (.sp 7)} +
              ↑([] : List CakeSlot))))), by abel⟩) l
      simp only [Finset.notMem_empty, ite_false, add_zero, ite_self] at h
      refine h.trans ?_
      rw [← Multiset.coe_add]
      exact Multiset.le_add_right _ _
    · have h1 := sum_holdNB_le (pk := pk) (steps := steps) (recut := recut) (hk := hk) hr dst
        (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅
      have h2 : ∑ l, (d.rebGrants G' xR l).length =
          ∑ l, (holdNB inp hk r pk steps recut dst l).length :=
        sum_rebNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
          (sS := sS) (dem := dem) hinp hr G' xR
      rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
      simp only [Finset.card_empty, mul_zero, add_zero] at h1
      rw [hm] at h1
      omega
  rcases hshape with ⟨D, i₁, i₂, rfl⟩ | ⟨G', xR, hpart, rfl⟩ | ⟨G', xR, sE, sC, sR', kind, hpart, rfl⟩ |
      ⟨lR, lQ, xR, Q, rate, sC, sR', sQ, kind, hQ, rfl⟩
  · exact denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂
  · -- a completion on the rebalanced grants
    unfold DenseOutFrag2 OracleDenseAuditG3.outGrants
    refine hreb G' xR _ hpart ?_ (by simpa [OracleDenseAuditG3.outGrants] using hpw)
    rw [mkF5NB_depot, sum_ite_list_length]
    have : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := by
      unfold F5Data.retRest; rw [List.length_append, List.length_map]
      have : d.C.toList.length ≤ 1 := by cases d.C <;> simp
      have hE : d.E = recHeld (steps dst) := rfl
      rw [hE]; omega
    simp only [List.length_append, List.length_singleton]
    omega
  · -- a division of the retained account
    unfold DenseOutFrag2 OracleDenseAuditG3.outGrants
    have h := hreb G' xR (fun _ => []) hpart (by simp)
      (by simpa [OracleDenseAuditG3.outGrants, F5Data.retAcct] using hpw)
    simpa [F5Data.retAcct] using h
  · -- a division of the two-crop account
    set src := dst.rev
    have hFs : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI src)))
        fun i => r.v2.lay.sg src (shellTitle r.v2.lay.d i) := by
      rw [hr.v2.lay_d]; exact (hr.v2.shells src).2 hk
    unfold DenseOutFrag2 OracleDenseAuditG3.outGrants
    have hEh : ({lR, lQ} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    refine fragNB_le0 H hfc src hFs {lR, lQ} hEh (by simpa [OracleDenseAuditG3.outGrants] using hpw)
      (fun l => crop_leNB H lR lQ xR Q l) ?_
    have h1 := sum_holdNB_le (pk := pk) (steps := steps) (recut := recut) (hk := hk) hr src
      (r.v2.lay.sg src) {lR, lQ}
    have h2 : ∑ l, (d.cropGrants lR lQ xR Q l).length ≤
        ∑ l, (holdNB inp hk r pk steps recut src l).length + 7 :=
      sum_cropNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
        (sS := sS) (dem := dem) lR lQ xR Q
    rw [hm] at h1
    show ∑ l, (d.cropGrants lR lQ xR Q l).length ≤ _
    omega

end DoneFrag

section PoolFrag

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5 (F5Data)
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseH1Recut (GrantsPW blockRuns)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (DenseGrantsFrag2)
open LeanCubic.UpperBound.OracleDenseFinePayExits (poolGrants HostIdx exBaseOf exHosts outOf)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf recMatch recHeld shellByPos)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

lemma hostIdx_ne_six {dst : Fin 2} {i : Fin 8} (h : HostIdx dst i) : i ≠ 6 := by
  have : ∀ (d : Fin 2) (i : Fin 8), HostIdx d i → i ≠ 6 := by unfold HostIdx; decide
  exact this dst i h

lemma hostIdx_mem_extra {nf : ℕ} {dst : Fin 2} {i : Fin 8} (h : HostIdx dst i) :
    AIdx.sp i ∈ extraV2 k nf dst := by
  have : ∀ (d : Fin 2) (i : Fin 8), HostIdx d i →
      i = wO d ∨ i = tO d ∨ i = 6 ∨ i = 2 ∨ i = 3 ∨ i = 7 := by unfold HostIdx; decide
  unfold extraV2
  simp only [List.mem_cons, AIdx.sp.injEq, List.not_mem_nil, or_false]
  exact this dst i h

/-- **The two hosts and the anchor host are three different whole special slots at the depot.** -/
lemma hosts_le_extra {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) {dst : Fin 2}
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) :
    (([atom S (.sp i₁), atom S (.sp i₂)] : List CakeSlot) : Multiset CakeSlot) +
        {atom S (.sp 6)} ≤
      (((extraV2 k S.numForeground dst).map (atom S) : List CakeSlot) : Multiset CakeSlot) := by
  have hsub : ([AIdx.sp i₁, AIdx.sp i₂, AIdx.sp 6] : List (AIdx k S.numForeground)).Subperm
      (extraV2 k S.numForeground dst) := by
    refine List.subperm_of_subset ?_ ?_
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, AIdx.sp.injEq, not_or]
        exact ⟨hi, hostIdx_ne_six h₁⟩
      · simp only [List.mem_singleton, AIdx.sp.injEq]
        exact hostIdx_ne_six h₂
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hostIdx_mem_extra h₁
      · exact hostIdx_mem_extra h₂
      · unfold extraV2; simp
  have h1 := Multiset.map_le_map (f := atom S) (Multiset.coe_le.mpr hsub)
  simp only [Multiset.map_coe] at h1
  refine le_of_eq_of_le ?_ h1
  simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, ← Multiset.singleton_add,
    Multiset.coe_nil, add_zero]
  abel

/-- The anchor host is a whole special slot at the depot. -/
lemma anchor_le_extra {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (dst : Fin 2) :
    (0 : Multiset CakeSlot) + {atom S (.sp 6)} ≤
      (((extraV2 k S.numForeground dst).map (atom S) : List CakeSlot) : Multiset CakeSlot) := by
  rw [zero_add, Multiset.singleton_le]
  unfold extraV2
  simp

/-- The pool grants contain the rebalanced grants. -/
lemma reb_le_pool (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    (d.rebGrants G' xR l : Multiset CakeSlot) ≤ (poolGrants d G' xR l : Multiset CakeSlot) := by
  unfold poolGrants
  rw [← Multiset.coe_add]
  exact Multiset.le_add_right _ _

lemma sum_pool (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) :
    ∑ l, (poolGrants d G' xR l).length =
      ∑ l, (d.rebGrants G' xR l).length + (d.E.map TK.WeightedSlot.slot).length := by
  unfold poolGrants
  simp only [List.length_append, Finset.sum_add_distrib, sum_ite_list_length]

/-- **The grants of the account on the pool, with a payment, satisfy the extended invariant.** -/
theorem fragPoolNB (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (dst : Fin 2)
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5NB inp hk r pk dst steps recut hP sR sS dem).hk
      (mkF5NB inp hk r pk dst steps recut hP sR sS dem).shell G')
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l =>
      poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l =>
      poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR l ++ pay l := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd_def
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hlenE : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := H.held_len dst
  have hFs := rebal_partNB hr hpart
  refine fragNB_le H hfc dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) hFs ∅
    (by simp) hrunsP hpaylen hpw (fun l => ?_) ?_
  · have h := famOf_le_rebNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
      (sS := sS) (dem := dem) hinp hr G' xR ∅ 0
      (by rw [hr.v2.anchor]; exact (anchor_le_extra r.v2.lay.S dst)) l
    simp only [Finset.notMem_empty, ite_false, add_zero, ite_self] at h
    exact h.trans (reb_le_pool d G' xR l)
  · have h1 := sum_holdNB_le (pk := pk) (steps := steps) (recut := recut) (hk := hk) hr dst
      (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅
    have h2 : ∑ l, (d.rebGrants G' xR l).length =
        ∑ l, (holdNB inp hk r pk steps recut dst l).length :=
      sum_rebNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
        (sS := sS) (dem := dem) hinp hr G' xR
    have h3 := sum_pool d G' xR
    have hE : (d.E.map TK.WeightedSlot.slot).length = (recHeld (steps dst)).length := by
      rw [List.length_map]; rfl
    simp only [Finset.card_empty, mul_zero, add_zero] at h1
    rw [hm] at h1
    omega

/-- **The backups and the hosts lie in the pool grants**, with the family and the recut grants of
every title outside the moved pieces. -/
lemma famOf_out_poolNB (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂)
    (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (Eh : Finset (Fin k)) (t : Fin k) :
    (famOf r.v2.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) Eh t : Multiset CakeSlot) +
        (recut dst t : Multiset CakeSlot) +
        outOf Eh (depot₀ inp) (fun t => atom r.v2.lay.S (.home t 0)) (atom r.v2.lay.S (.sp i₁))
          (atom r.v2.lay.S (.sp i₂)) t ≤
      (poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR t :
        Multiset CakeSlot) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have h := famOf_le_rebNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
    (sS := sS) (dem := dem) hinp hr G' xR Eh
    (([atom r.v2.lay.S (.sp i₁), atom r.v2.lay.S (.sp i₂)] : List CakeSlot) : Multiset CakeSlot)
    (by rw [hr.v2.anchor]; exact hosts_le_extra r.v2.lay.S hi h₁ h₂) t
  refine le_trans (le_of_eq ?_) (h.trans (reb_le_pool _ G' xR t))
  unfold outOf
  abel

/-- **The holdings of an exchange candidate on the pool grants, with a payment, satisfy the
extended invariant** (`OracleDenseFinePayExits.frag_exchHold2` on the awarded holdings). -/
theorem fragExchNB (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (dst : Fin 2)
    {hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst)}
    {sR sS dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5NB inp hk r pk dst steps recut hP sR sS dem).hk
      (mkF5NB inp hk r pk dst steps recut hP sR sS dem).shell G')
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (X Y : CakeSlot)
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t, t ∉ Eh → own (.inl t) = t)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l => OracleLastStep2.ownedHold
      (exBaseOf (poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR) (depot₀ inp)
        (fun t => atom r.v2.lay.S (.home t 0)) (atom r.v2.lay.S (.sp i₁))
        (atom r.v2.lay.S (.sp i₂)))
      (exHosts (poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR) (depot₀ inp)
        (fun t => atom r.v2.lay.S (.home t 0)) (atom r.v2.lay.S (.sp i₁))
        (atom r.v2.lay.S (.sp i₂)) X Y).piece own l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => OracleLastStep2.ownedHold
      (exBaseOf (poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR) (depot₀ inp)
        (fun t => atom r.v2.lay.S (.home t 0)) (atom r.v2.lay.S (.sp i₁))
        (atom r.v2.lay.S (.sp i₂)))
      (exHosts (poolGrants (mkF5NB inp hk r pk dst steps recut hP sR sS dem) G' xR) (depot₀ inp)
        (fun t => atom r.v2.lay.S (.home t 0)) (atom r.v2.lay.S (.sp i₁))
        (atom r.v2.lay.S (.sp i₂)) X Y).piece own l ++ pay l := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd_def
  set g := poolGrants d G' xR with hg_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set bk : Fin k → CakeSlot := fun t => atom r.v2.lay.S (.home t 0) with hbk_def
  set H₁ := atom r.v2.lay.S (.sp i₁)
  set H₂ := atom r.v2.lay.S (.sp i₂)
  set hold := OracleLastStep2.ownedHold (exBaseOf g (depot₀ inp) bk H₁ H₂)
    (exHosts g (depot₀ inp) bk H₁ H₂ X Y).piece own with hhold
  have hK0 : ∀ t, ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0) ≤
      (g t : Multiset CakeSlot) := by
    intro t
    have h := famOf_out_poolNB H (pk := pk) (hP := hP) (sR := sR) (sS := sS) (dem := dem) G' xR
      hi h₁ h₂ {t} t
    refine le_trans ?_ h
    unfold outOf
    rw [ite_eq_left (Finset.mem_singleton_self t)]
    exact Multiset.le_add_left _ _
  obtain ⟨hbk, hH₁, hH₂⟩ := OracleDenseFinePayExits.exch_mem hK0
  have hle : ∀ t, (famOf r.v2.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) ≤
      (hold t : Multiset CakeSlot) := by
    intro t
    have h1 := famOf_out_poolNB H (pk := pk) (hP := hP) (sR := sR) (sS := sS) (dem := dem) G' xR
      hi h₁ h₂ Eh t
    have h2 := OracleDenseFinePayExits.grants_le_hold (X := X) (Y := Y) hbk hH₁ hH₂ Eh own hown t
    exact (add_le_add_iff_right _).mp (h1.trans h2)
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hlenE : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := H.held_len dst
  have hFs := rebal_partNB hr hpart
  refine fragNB_le H hfc dst (Fs := Fs) hFs Eh hEh hrunsP hpaylen hpw hle ?_
  have h1 := sum_holdNB_le (pk := pk) (steps := steps) (recut := recut) (hk := hk) hr dst Fs Eh
  have h2 : ∑ l, (d.rebGrants G' xR l).length =
      ∑ l, (holdNB inp hk r pk steps recut dst l).length :=
    sum_rebNB (pk := pk) (steps := steps) (recut := recut) (hP := hP) (sR := sR)
      (sS := sS) (dem := dem) hinp hr G' xR
  have h3 : ∑ l, (g l).length =
      ∑ l, (d.rebGrants G' xR l).length + (d.E.map TK.WeightedSlot.slot).length := sum_pool d G' xR
  have hE : (d.E.map TK.WeightedSlot.slot).length = (recHeld (steps dst)).length := by
    rw [List.length_map]; rfl
  have hshold : ∑ t, (hold t).length + k + 2 = ∑ t, (g t).length + k + 6 := by
    rw [hhold, OracleDenseFinePayExits.sum_length_ownedHold,
      OracleDenseFinePayExits.sum_length_exPieces,
      ← OracleDenseFinePayExits.sum_length_exBaseOf hbk hH₁ hH₂]
    ring
  rw [hm] at h1
  omega

end PoolFrag

/-! ## Part 4: What a funded exit knows

After close shares on a held chart of at most `N^{-600}` of every account, the exits pay from the
pool `[pk.rem, R]` of the account that grants the held chart to the depot. This account is valid
and falls short by at most `3/4` of its tolerance (`poolFactsG`, the analogue of
`OracleDenseFinePayExits.FCtx.poolFacts` at `N^{-600}`). When some row's anchor holds at least
`N^{-83} c_w`, close shares give every row an anchor of at least `N^{-83} / 8` of its account, so
the attaining row's signal is funded in the sense of `OracleDenseFinePayExits.Funded`
(`funded_all`, `fundedNB`). -/

section Funding600

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseFinePayExits (ypow_small)

variable {k : ℕ}

/-- **Room for the account on the pool** with a held chart of at most `N^{-600}` of the account
(`OracleDenseFinePayExits.pool_room` at `N^{-996}`). -/
lemma pool_room600 (hk : 1 ≤ k) {α s c R E U : ℝ} (hα : ypow k 22 ≤ α) (hα1 : α ≤ 1)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hR0 : 0 ≤ R) (hU : U = s + c + R)
    (hs : s ≤ ypow k 600 * U) (hE : ypow k 84 * E ≤ s) :
    α / 2 * s + 24 * θf k * (c + R) + 2 * E ≤ α / 4 * (c + R) := by
  unfold θf
  have e1 : ypow k 83 = ypow k 22 * ypow k 61 := ypow_add' k (by norm_num)
  have e2 : ypow k 600 = ypow k 84 * (ypow k 22 * ypow k 494) := by
    rw [← ypow_add' k (rfl : 22 + 494 = 516), ← ypow_add' k (by norm_num : 84 + 516 = 600)]
  have h61 := ypow_small hk (show 1 ≤ 61 by norm_num)
  have h494 := ypow_small hk (show 1 ≤ 494 by norm_num)
  have h22 := ypow_pos hk 22
  have h84 := ypow_pos hk 84
  have h61p := (ypow_pos hk 61).le
  have h494p := (ypow_pos hk 494).le
  have h22le := ypow_le_one hk 22
  have h84le := ypow_le_one hk 84
  rw [e1]
  rw [e2] at hs
  generalize ypow k 22 = y at *
  generalize ypow k 61 = p at *
  generalize ypow k 494 = q at *
  generalize ypow k 84 = f at *
  subst hU
  set w := f * (y * q) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 1000 := by
    have : y * q ≤ 1 * (1 / 1000) := mul_le_mul h22le h494 h494p zero_le_one
    have : f * (y * q) ≤ 1 * (1 * (1 / 1000)) := mul_le_mul h84le this (by positivity) zero_le_one
    linarith
  have hcR : 0 ≤ c + R := by linarith
  have hs' : s ≤ 2 * w * (c + R) := by nlinarith
  have hyq : 0 ≤ y * q := by positivity
  have hE' : E ≤ 2 * (y * q) * (c + R) := by
    have h1 : f * E ≤ f * (2 * (y * q) * (c + R)) := by nlinarith
    exact le_of_mul_le_mul_left h1 h84
  have hsw : s ≤ 2 * (y * q) * (c + R) := by
    have : w ≤ y * q := by
      rw [hw]; nlinarith
    nlinarith
  have hαs : α / 2 * s ≤ s := by nlinarith
  have hyR : 0 ≤ y * (c + R) := by positivity
  have hq : q * (y * (c + R)) ≤ 1 / 1000 * (y * (c + R)) := mul_le_mul_of_nonneg_right h494 hyR
  have hp : p * (y * (c + R)) ≤ 1 / 1000 * (y * (c + R)) := mul_le_mul_of_nonneg_right h61 hyR
  have hαc : y / 4 * (c + R) ≤ α / 4 * (c + R) := mul_le_mul_of_nonneg_right (by linarith) hcR
  nlinarith

/-- **A funded row funds every row.** If some row's anchor holds `N^{-83}` of an upper bound of its
reserve, every held chart is at most `N^{-600}` of its account, and the anchors' shares agree
within `g_gap`, then every row's anchor holds at least `N^{-83} / 8` of its account and `N^{-85}`
of its reserve. -/
lemma funded_all (hk : 1 ≤ k) {s c R U : Fin k → ℝ} (hU : ∀ a, U a = s a + c a + R a)
    (hUpos : ∀ a, 0 < U a) (hs0 : ∀ a, 0 ≤ s a) (hc0 : ∀ a, 0 ≤ c a) (hR0 : ∀ a, 0 ≤ R a)
    (hs : ∀ a, s a ≤ ypow k 600 * U a) (hshR : ∀ a b, |R a / U a - R b / U b| < gGap k)
    {w : Fin k} {cw : ℝ} (hcw : c w ≤ cw) (hfund : ypow k 83 * cw ≤ R w) (u : Fin k) :
    ypow k 83 / 8 * U u ≤ R u ∧ ypow k 85 * c u ≤ R u := by
  have h83 := ypow_pos hk 83
  have h600 : ypow k 600 ≤ 1 / 1000 := ypow_small hk (by norm_num)
  have h83le : ypow k 83 ≤ 1 := ypow_le_one hk 83
  have hUw := hUpos w
  -- the funded row's anchor holds a quarter of `N^{-83}` of its account
  have hw : ypow k 83 / 4 * U w ≤ R w := by
    have h1 : ypow k 83 * c w ≤ R w := le_trans (mul_le_mul_of_nonneg_left hcw h83.le) hfund
    have h2 : ypow k 83 * s w ≤ ypow k 83 * (ypow k 600 * U w) :=
      mul_le_mul_of_nonneg_left (hs w) h83.le
    have h3 : ypow k 83 * (ypow k 600 * U w) ≤ ypow k 83 * (1 / 1000 * U w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h600 hUw.le) h83.le
    have h4 : ypow k 83 * R w ≤ R w := by nlinarith [hR0 w]
    have h5 := hU w
    nlinarith
  have hgap : gGap k ≤ ypow k 83 / 8 := by
    unfold gGap
    have e : ypow k 19000 = ypow k 83 * ypow k 18917 := ypow_add' k (by norm_num)
    have h1 : ypow k 18917 ≤ 1 / 1000 := ypow_small hk (by norm_num)
    rw [e]; nlinarith
  have hUu := hUpos u
  have hRw : ypow k 83 / 4 ≤ R w / U w := by rw [le_div_iff₀ hUw]; linarith
  have hsh := (abs_lt.mp (hshR u w)).1
  have hRu : ypow k 83 / 8 ≤ R u / U u := by linarith
  rw [le_div_iff₀ hUu] at hRu
  refine ⟨by linarith, ?_⟩
  have hcu : c u ≤ U u := by linarith [hU u, hs0 u, hR0 u]
  have e85 : ypow k 85 = ypow k 83 * ypow k 2 := ypow_add' k (by norm_num)
  have h2 : ypow k 2 ≤ 1 / 1000 := ypow_small hk (by norm_num)
  have h85 : ypow k 85 * c u ≤ ypow k 83 / 8 * c u := by
    rw [e85]
    have := hc0 u
    nlinarith [mul_nonneg h83.le this]
  have : ypow k 83 / 8 * c u ≤ ypow k 83 / 8 * U u :=
    mul_le_mul_of_nonneg_left hcu (by positivity)
  linarith

end Funding600

section PoolNB

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDenseG3Restore (held_effVal_nonneg)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (held_effVal_ge)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (mkSE)
open LeanCubic.UpperBound.OracleDenseF5Recut (F5Extra)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **The pool of a funded exit on the awarded holdings** (`OracleDenseFinePayExits.FCtx.poolFacts`
with a held chart of at most `N^{-600}` of the account). -/
theorem poolFactsG (hinp : inp.Valid j₀ V) {d : F5Data k} (hyp : F5Hyp V inp d) {C0 : CakeSlot}
    (hdC : d.C = some C0) {dem : Fin k → ℝ} (hdem : d.demand = dem) (hKt : d.Ktax = KtaxF k)
    {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot}
    {R : CakeSlot} {cV RV : Fin k → ℝ}
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hext : F5Extra V inp d (.sharesClose acct held C R))
    (hrebl : RebLeaf V inp d (.sharesClose acct held C R))
    (hcV : ∀ a, cV a = inp.mval V a (optSet C)) (hRV : ∀ a, RV a = inp.mval V a R.toSet)
    (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤ ypow k 600 * acct.effVal V inp i) :
    PoolFacts V inp C0 dem (mkSE d acct held C R cV RV) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨G', xR, hreb, hacct, hRR⟩ := hrebl
  obtain ⟨G'', xR'', -, -, -, hC, -, hRdem⟩ := hext
  have hCC : C = some C0 := hC.trans hdC
  subst hacct hRR hCC
  have hpoolEq : poolAcctOf (mkSE d (d.retAcct inp.G G' xR 0 0 0) held (some C0)
      (d.anchor xR) cV RV) = poolAcct inp.G d G' xR := by
    unfold poolAcctOf poolAcct poolL poolOf mkSE
    rw [hdC]
    rfl
  have hU : ∀ a, (d.retAcct inp.G G' xR 0 0 0).effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        inp.mval V a (d.anchor xR).toSet := fun a => d.effVal_retAcct G' xR 0 0 0 a
  have hoptC : ∀ a, inp.mval V a (optSet d.C) = inp.mval V a C0.toSet := by
    intro a; rw [hdC]; simp [optSet, TK.slotListSet_singleton]
  have hcV' : ∀ a, cV a = inp.mval V a (optSet d.C) := by
    intro a; rw [hcV a, hoptC a]; simp [optSet, TK.slotListSet_singleton]
  have hRdem' : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet := hRdem
  have hcV0 : ∀ a, cV a = inp.mval V a C0.toSet := by
    intro a; rw [hcV a]; simp [optSet, TK.slotListSet_singleton]
  have hpwE : ∀ a, ypow k 84 * inp.mval V a (TK.wslotSet d.E) ≤
      TK.wslotEffVal (V (inp.reader a)) d.E := by
    intro a
    have hpw : (d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
      have := hyp.cover.rest_pw
      unfold F5Data.retRest at this
      exact (pwDisj_append_iff.mp this).1
    exact held_effVal_ge hyp.held (V (inp.reader a)) hpw
  have hα := OracleDenseF5ProbeBridge.atol_ge hinp
  have hα1 : a_tol TK.A_trial k inp.j / k ≤ 1 := by
    have h := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 := a_tol_nonneg hk TK.A_trial inp.j
    rw [div_le_one (by positivity)]
    nlinarith
  have hroom : ∀ a, a_tol TK.A_trial k inp.j / k / 2 * TK.wslotEffVal (V (inp.reader a)) d.E +
      24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) +
      2 * inp.mval V a (TK.wslotSet d.E) ≤
      a_tol TK.A_trial k inp.j / k / 4 *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := fun a =>
    pool_room600 hk hα hα1 (held_effVal_nonneg hyp.held hk _) (mval_nonneg a _) (mval_nonneg a _)
      (hU a) (hsmall a) (hpwE a)
  have hvalid := poolAcct_valid hyp hreb hRdem' hroom
  have hcov := poolGrants_cover hyp hreb.part xR
  have hpoolOf : poolOf d xR = [C0, d.anchor xR] := by
    unfold poolOf; rw [hdC]; rfl
  rw [hpoolOf] at hcov
  have hpw2 : PwDisj [C0, d.anchor xR] := hcov.rest_pw
  have hval2 : ∀ a, inp.mval V a (TK.slotListSet [C0, d.anchor xR]) =
      cV a + inp.mval V a (d.anchor xR).toSet := by
    intro a
    have hdj : Disjoint (TK.slotListSet [C0]) (TK.slotListSet [d.anchor xR]) :=
      (pwDisj_append_iff (L₁ := [C0]) (L₂ := [d.anchor xR])).mp hpw2 |>.2.2
    have e : TK.slotListSet [C0, d.anchor xR] =
        TK.slotListSet ([C0] ++ [d.anchor xR]) := rfl
    rw [e, mval_append a hdj, TK.slotListSet_singleton, TK.slotListSet_singleton, hcV0 a]
  have hpos : ∀ a, 0 < cV a + RV a := by
    intro a
    have h1 := hsem.2.2.1 a
    rw [hU a] at h1
    have h2 := hsmall a
    rw [hU a] at h2
    have h3 := held_effVal_nonneg hyp.held hk (V (inp.reader a))
    have he : ypow k 600 ≤ 1 / 8 := (ypow_small hk (by norm_num)).trans (by norm_num)
    rw [hcV' a, hRV a]
    nlinarith
  refine ⟨rfl, ?_, ?_, ?_, hpos, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpoolEq]; exact hvalid
  · intro a
    rw [hpoolEq]
    have h := poolAcct_short hyp hreb hRdem' hroom a
    show _ ≤ 3 / 4 * (a_tol TK.A_trial k inp.j / k) * (cV a + RV a)
    rw [hcV' a, hRV a]
    exact h
  · intro a
    show inp.mval V a (TK.slotListSet [C0, d.anchor xR]) = cV a + RV a
    rw [hval2 a, hRV a]
  · rw [hpoolEq]; exact hcov
  · rw [hpoolEq]; show plainEntries (poolOf d xR) 0 = _; rw [hpoolOf]; rfl
  · intro a
    show _ = cV a + RV a
    rw [hpoolEq, poolAcct_effVal G' xR a, hcV' a, hRV a]
  · intro a
    show (d.retAcct inp.G G' xR 0 0 0).effVal V inp a = d.sRec a + cV a + RV a
    rw [hU a, ← hyp.sRec a, hcV' a, hRV a]
  · intro a
    show KtaxF k * dem a ≤ RV a
    rw [hRV a, ← hKt, ← hdem]; exact hRdem a
  · intro a; show 0 ≤ cV a; rw [hcV a]; exact mval_nonneg a _
  · intro a; show 0 ≤ RV a; rw [hRV a]; exact mval_nonneg a _


end PoolNB

/-! ## Part 5: The two funded payments on any pool

`OracleDenseFinePayExits` proves the private-price payment of Lemma D.1 (`fitExit_spec`) and the
signed exchange of Proposition 3.3.4 (`exchExit_spec`) for the pool `[C₀, R]` of the intact
layouts. Their proofs read the intact layouts only through the facts of the pool account
(`PoolFacts`), the fragmentation of its grants and of the exchange candidates' holdings, and the
memberships of the backups and the hosts. We restate both with these facts as hypotheses
(`fitExit_specG`, `exchExit_specG`). The exchange's hosts are stock slots within `5 η v_a(C₀)` of
every backup, and on the awarded holdings the pool holds the remainder, worth at least half of
`C₀`. So the installation error doubles, to `40 η`, which the range still absorbs. -/

section ExitsG

open Classical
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
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx)
open LeanCubic.UpperBound.OracleDenseProp334 (LPlan LCert gTable exZ exBase Placement PlOutcome)
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The private-price exit pays** (`OracleDenseFinePayExits.fitExit_spec` for any pool `[C0, R]`
whose account meets `PoolFacts`, given the fragmentation of its grants with and without a
payment). -/
theorem fitExit_specG (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {C0 : CakeSlot} {dem : Fin k → ℝ} {u : Fin k} {D : SmallEData k}
    (PF : PoolFacts V inp C0 dem D) (hcV : ∀ a, D.cV a = inp.mval V a C0.toSet)
    (hRV : ∀ a, D.RV a = inp.mval V a D.R.toSet) (hfund : Funded dem u D)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hfitb : dem u = (OracleDenseStockPrelim.fitC inp sv (inp.cls u)).b * sv u)
    (hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants)
    (hfragP : ∀ pay : Fin k → List CakeSlot,
      blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card → (∀ l, (pay l).length ≤ 4) →
      GrantsPW (fun l => (poolAcctOf D).grants l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => (poolAcctOf D).grants l ++ pay l)) :
    ExitOK C_w V inp blk (4 / 64) (fitExit inp D) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : 0 < k := hk
  unfold fitExit
  rw [dite_eq_left hk0]
  have hDC := PF.C_eq
  obtain ⟨hpw2, hset2, hcov2, hdisj2, hrun⟩ := runOther_facts (D := D) PF.cover
    (hcV _) (hRV _) hk
  set ro := runOther inp D C0 with hro_def
  have hbank : ∀ a, inp.mval V a (TK.slotListSet [ro.1, ro.2]) = D.cV a + D.RV a := by
    intro a; rw [hset2]; exact PF.pool_val a
  have hposB : ∀ a, 0 < inp.mval V a (TK.slotListSet [C0, D.R]) := fun a => by
    rw [PF.pool_val a]; exact PF.pos a
  -- the plan of Lemma D.1
  obtain ⟨hdu, hRu, hRc⟩ := hfund
  have hcomp : ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a (TK.slotListSet [ro.1, ro.2])) pl ∧
      pl.sc = gTable V inp (poolAcctOf D).grants := by
    have hshort : ∀ a, inp.G.rowShortfall ((poolAcctOf D).effScore V inp) (poolAcctOf D).M_acct a ≤
        a_tol TK.A_trial k inp.j / k * inp.mval V a (TK.slotListSet [C0, D.R]) := by
      intro a
      have h := PF.short a
      rw [PF.pool_val a]
      have hα0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
        have := a_tol_nonneg hk TK.A_trial inp.j
        have : (0 : ℝ) < k := by exact_mod_cast hk
        positivity
      have := (PF.pos a).le
      nlinarith
    have hb : (k : ℝ) * ypow k 2000 ≤
        sv (inp.clsRep (inp.cls u)) /
          inp.mval V (inp.clsRep (inp.cls u)) (TK.slotListSet [C0, D.R]) *
          (OracleDenseStockPrelim.fitC inp sv (inp.cls u)).b := by
      have e1 : sv (inp.clsRep (inp.cls u)) = sv u := by
        rw [hsv, hsv]; exact (OracleDensePayPlan.mval_cls hinp rfl _).symm
      have e2 : inp.mval V (inp.clsRep (inp.cls u)) (TK.slotListSet [C0, D.R]) =
          D.cV u + D.RV u := by
        rw [← OracleDensePayPlan.mval_cls hinp rfl _]; exact PF.pool_val u
      rw [e1, e2]
      have hB := PF.pos u
      have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
      have hfp := funded_pool (ypow_le_one hk 85) (PF.RV0 u) hRc
      have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
      have e3 : ypow k 1330 = ypow k 85 * ypow k 1245 := ypow_add' k (by norm_num)
      have hkb := k_ypow2000_le hk
      have h1 : sv u * (OracleDenseStockPrelim.fitC inp sv (inp.cls u)).b =
          dem u := by
        rw [hfitb]; ring
      rw [div_mul_eq_mul_div, h1, le_div_iff₀ hB]
      -- `dem u = R_u / K_tax`, and `t (c + R) ≤ 2 R`
      have h2 : dem u = D.RV u * ypow k 1245 := by
        rw [hRu, show KtaxF k * dem u * ypow k 1245 = (KtaxF k * ypow k 1245) * dem u by ring,
          hK, one_mul]
      rw [h2]
      have hp1245 := (ypow_pos hk 1245).le
      have : (k : ℝ) * ypow k 2000 * (D.cV u + D.RV u) ≤
          ypow k 1330 / 2 * (D.cV u + D.RV u) := mul_le_mul_of_nonneg_right hkb hB.le
      rw [e3] at this
      nlinarith
    obtain ⟨pl, hcert, hsc⟩ := fitPlan_pool hinp hdense PF.valid PF.E_eq PF.G_eq hposB hshort hsv
      (inp.cls u) hb
    refine ⟨pl, ?_, hsc⟩
    have : (fun a => inp.mval V a (TK.slotListSet [ro.1, ro.2])) =
        fun a => inp.mval V a (TK.slotListSet [C0, D.R]) := by
      funext a; rw [hset2]
    rw [this]; exact hcert
  have hpos : ∀ a, 0 < (poolAcctOf D).effVal V inp a := fun a => by
    rw [PF.effVal a]; exact PF.pos a
  have hsetE : TK.slotListSet [ro.1, ro.2] = TK.wslotSet (poolAcctOf D).E := by
    rw [hset2, PF.E_eq]; unfold TK.wslotSet; rw [OracleDenseAuditF5.map_slot_plain]
  have hrun' : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [ro.1, ro.2]) ≤
      inp.mval V inp.r_ref ro.1.toSet := by rw [hset2]; exact hrun
  have hread := readCost_le_of_frag2 hinp hfrag₀
  rw [hDC]
  show ExitOK C_w V inp blk (4 / 64) (payOnPool inp hk0 (poolAcctOf D) ro.1 ro.2)
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  refine SpecDep.mono (SpecDep.of_spec (payOnPool_spec C_w hCw0 hinp hdense hk0 PF.valid hpos hpw2
    hsetE hcov2 hrun' hcomp)) fun out q ⟨⟨hsem, hshape, hE⟩, hq⟩ => ⟨?_, ?_⟩
  · have hq' : (q : ℝ) ≤ (payOnPoolCost inp (poolAcctOf D) : ℝ) := by exact_mod_cast hq
    unfold payOnPoolCost at hq'
    push_cast at hq'
    have h1 := le_budget_of_A hCw hinp (q := (q : ℝ)) (by nlinarith)
    have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
    linarith
  · refine auditPost_of_shape2 hk hsem hshape (fun acct kind hout => ?_) (fun pay hpf hpw => ?_)
      hfrag₀
    · have h1 := hE acct kind hout
      have h2 : (poolAcctOf D).E.length = 2 := by rw [PF.E_eq]; rfl
      have h3 := hundred_le_divSlotCap K inp.j
      rw [h2] at h1
      omega
    · exact hfragP pay (blockRuns_payFam2 blk hk hcontig hdisj2 hpf) (payLen_of_fam2 hpf) hpw


/-- `k N^{-2000} + 80 k N^{-1411} ≤ N^{-1341}`. -/
lemma exch_floor_arith40 (hk : 1 ≤ k) :
    (k : ℝ) * ypow k 2000 + 2 * k * (40 * ypow k 1411) ≤ ypow k 1336 * ypow k 5 := by
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have e1 : ypow k 2000 = ypow k 1 * (ypow k 1341 * ypow k 658) := by
    rw [← ypow_add' k (rfl : 1341 + 658 = 1999), ← ypow_add' k (by norm_num : 1 + 1999 = 2000)]
  have e2 : ypow k 1411 = ypow k 1 * (ypow k 1341 * ypow k 69) := by
    rw [← ypow_add' k (rfl : 1341 + 69 = 1410), ← ypow_add' k (by norm_num : 1 + 1410 = 1411)]
  have e3 : ypow k 1336 * ypow k 5 = ypow k 1341 := (ypow_add' k (by norm_num)).symm
  have h658 := ypow_le_one hk 658
  have h69 := ypow_small hk (show 1 ≤ 69 by norm_num)
  have hp := (ypow_pos hk 1341).le
  have hp658 := (ypow_pos hk 658).le
  have hp69 := (ypow_pos hk 69).le
  rw [e1, e2, e3]
  have a1 : (k : ℝ) * (ypow k 1 * (ypow k 1341 * ypow k 658)) =
      (k * ypow k 1) * (ypow k 1341 * ypow k 658) := by ring
  have a2 : 2 * (k : ℝ) * (40 * (ypow k 1 * (ypow k 1341 * ypow k 69))) =
      80 * (k * ypow k 1) * (ypow k 1341 * ypow k 69) := by ring
  rw [a1, a2, hy]
  nlinarith

/-- `8 k² (3/4 · a_j / k + 2 N^{-1245} + 80 N^{-1411}) ≤ 1`. -/
lemma exch_aff_arith40 (hk : 1 ≤ k) (j : ℕ) :
    8 * (k : ℝ) ^ 2 * (3 / 4 * (a_tol TK.A_trial k j / k) + 2 * ypow k 1245 +
      2 * (40 * ypow k 1411)) ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hα := OracleDensePayPlan.a_tol_le hk j
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have e1 : ypow k 1245 = ypow k 1 * ypow k 1 * ypow k 1243 := by
    rw [← ypow_add' k (rfl : 1 + 1 = 2), ← ypow_add' k (by norm_num : 2 + 1243 = 1245)]
  have e2 : ypow k 1411 = ypow k 1 * ypow k 1 * ypow k 1409 := by
    rw [← ypow_add' k (rfl : 1 + 1 = 2), ← ypow_add' k (by norm_num : 2 + 1409 = 1411)]
  have h1243 := ypow_le_one hk 1243
  have h1409 := ypow_le_one hk 1409
  have hp1 := (ypow_pos hk 1243).le
  have hp2 := (ypow_pos hk 1409).le
  have e : 8 * (k : ℝ) ^ 2 * (3 / 4 * (a_tol TK.A_trial k j / k) + 2 * ypow k 1245 +
      2 * (40 * ypow k 1411)) = 6 * ((k : ℝ) * a_tol TK.A_trial k j) +
      16 * ((k * ypow k 1) * (k * ypow k 1)) * ypow k 1243 +
      640 * ((k * ypow k 1) * (k * ypow k 1)) * ypow k 1409 := by
    rw [e1, e2]; field_simp; ring
  rw [e, hy]
  nlinarith

/-- **The signed exchange pays** (`OracleDenseFinePayExits.exchExit_spec` for any pool `[C0, R]`
whose account meets `PoolFacts`, with `v_a(C₀) ≤ 2 c_a`, the memberships of the backups and the
hosts, and the fragmentation of the candidates' holdings). -/
theorem exchExit_specG (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {r : PrelimV2Ready n K k}
    (hr : r.Valid j₀ V inp) (hfine : r.lay.S.kind = .fine)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {C0 : CakeSlot} {dem : Fin k → ℝ} {dst : Fin 2} {u : Fin k} {D : SmallEData k}
    (PF : PoolFacts V inp C0 dem D) (hcV : ∀ a, D.cV a = inp.mval V a C0.toSet)
    (hRV : ∀ a, D.RV a = inp.mval V a D.R.toSet)
    (hC0 : ∀ a, inp.mval V a r.lay.S.C0.toSet ≤ 2 * D.cV a)
    (hfund : Funded dem u D)
    {w : ExtraWit k} {zR : Fin k → ℝ} (hs : SigOK V inp r dst dem u w zR)
    (hbk : ∀ t, atom r.lay.S (.home t 0) ∈ (poolAcctOf D).grants t)
    (hH₁ : atom r.lay.S (.sp w.s₁) ∈
      ((poolAcctOf D).grants (depot₀ inp)).erase (atom r.lay.S (.home (depot₀ inp) 0)))
    (hH₂ : atom r.lay.S (.sp w.s₂) ∈
      (((poolAcctOf D).grants (depot₀ inp)).erase (atom r.lay.S (.home (depot₀ inp) 0))).erase
        (atom r.lay.S (.sp w.s₁)))
    (hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants)
    (hfragC : ∀ (Eh : Finset (Fin k)), Eh.card ≤ 2 → ∀ own : Fin k ⊕ Fin 4 → Fin k,
      (∀ t, t ∉ Eh → own (.inl t) = t) → ∀ pay : Fin k → List CakeSlot,
      blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card → (∀ l, (pay l).length ≤ 4) →
      GrantsPW (fun l => OracleLastStep2.ownedHold
        (exBaseOf (poolAcctOf D).grants (depot₀ inp) (fun t => atom r.lay.S (.home t 0))
          (atom r.lay.S (.sp w.s₁)) (atom r.lay.S (.sp w.s₂)))
        (exHosts (poolAcctOf D).grants (depot₀ inp) (fun t => atom r.lay.S (.home t 0))
          (atom r.lay.S (.sp w.s₁)) (atom r.lay.S (.sp w.s₂)) w.X w.Y).piece own l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => OracleLastStep2.ownedHold
        (exBaseOf (poolAcctOf D).grants (depot₀ inp) (fun t => atom r.lay.S (.home t 0))
          (atom r.lay.S (.sp w.s₁)) (atom r.lay.S (.sp w.s₂)))
        (exHosts (poolAcctOf D).grants (depot₀ inp) (fun t => atom r.lay.S (.home t 0))
          (atom r.lay.S (.sp w.s₁)) (atom r.lay.S (.sp w.s₂)) w.X w.Y).piece own l ++ pay l)) :
    ExitOK C_w V inp blk (4 / 64) (exchExit inp r D u w zR) := by
  classical
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hk2 : 2 ≤ k := hinp.two_le_k
  have hk : 1 ≤ k := by omega
  have hk0 : 0 < k := hk
  have hk0R : (0 : ℝ) < k := by exact_mod_cast hk
  have hDC := PF.C_eq
  have hcVa : ∀ a, D.cV a = inp.mval V a C0.toSet := hcV
  obtain ⟨hpw2, hset2, hcov2, hdisj2, hrun⟩ := runOther_facts (D := D) PF.cover (hcVa _)
    (hRV _) hk
  have hbank : ∀ a, inp.mval V a (TK.slotListSet [(runOther inp D C0).1,
      (runOther inp D C0).2]) = D.cV a + D.RV a := by
    intro a; rw [hset2]; exact PF.pool_val a
  have hposB : ∀ a, 0 < inp.mval V a (TK.slotListSet [C0, D.R]) := fun a => by
    rw [PF.pool_val a]; exact PF.pos a
  -- the signed differences in units of the pool
  have hz_eq : ∀ a, zPoolE D zR a = (inp.mval V a w.Y.toSet - inp.mval V a w.X.toSet) /
      (D.cV a + D.RV a) := by
    intro a
    show -zR a / (D.cV a + D.RV a) = _
    rw [hs.z_eq a]; ring
  have hzcls : ∀ x y, inp.cls x = inp.cls y → zPoolE D zR x = zPoolE D zR y := by
    intro x y hxy
    rw [hz_eq x, hz_eq y, hcVa x, hcVa y, hRV x, hRV y]
    simp only [OracleDenseCompCalExit.mval_cls hxy]
  have hzro : zPoolE D zR w.ro = 0 := by rw [hz_eq, hs.eq, sub_self, zero_div]
  have hexZ : ∀ a, exZ V inp [(runOther inp D C0).1, (runOther inp D C0).2]
      (exHostsOf inp r D w) a = zPoolE D zR a := by
    intro a
    unfold exZ
    rw [hbank a, hz_eq a]
    rfl
  -- the signal of the attaining row
  obtain ⟨hdu, hRu, hRc⟩ := hfund
  have hB := PF.pos u
  have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
  have hN : N_prec k ^ 5 * ypow k 5 = 1 := by
    rw [← ypow_def, ← mul_pow, mul_inv_cancel₀ (by unfold N_prec; positivity), one_pow]
  have hzu : ypow k 1335 / 2 ≤ |zPoolE D zR u| := by
    have habs : |zPoolE D zR u| = |zR u| / (D.cV u + D.RV u) := by
      show |-zR u / (D.cV u + D.RV u)| = _
      rw [abs_div, abs_neg, abs_of_pos hB]
    rw [habs, le_div_iff₀ hB]
    have hfp := funded_pool (ypow_le_one hk 85) (PF.RV0 u) hRc
    have h5 := (ypow_pos hk 5).le
    have h1245 := (ypow_pos hk 1245).le
    have h1 : dem u * ypow k 5 ≤ |zR u| := by
      have := mul_le_mul_of_nonneg_right hs.dem_le h5
      calc dem u * ypow k 5 ≤ N_prec k ^ 5 * |zR u| * ypow k 5 := this
        _ = (N_prec k ^ 5 * ypow k 5) * |zR u| := by ring
        _ = |zR u| := by rw [hN, one_mul]
    have h2 : dem u = D.RV u * ypow k 1245 := by
      rw [hRu, show KtaxF k * dem u * ypow k 1245 = (KtaxF k * ypow k 1245) * dem u by ring,
        hK, one_mul]
    have e : ypow k 1335 = ypow k 85 * ypow k 1245 * ypow k 5 := by
      rw [← ypow_add' k (rfl : 85 + 1245 = 1330), ← ypow_add' k (by norm_num : 1330 + 5 = 1335)]
    rw [e]
    have h3 : ypow k 1245 * ypow k 5 * (ypow k 85 * (D.cV u + D.RV u)) ≤
        ypow k 1245 * ypow k 5 * (2 * D.RV u) :=
      mul_le_mul_of_nonneg_left hfp (by positivity)
    rw [h2] at h1
    nlinarith
  have hg : ypow k 1336 ≤ |zPoolE D zR u| / k := by
    have hy := k_mul_y hk
    rw [← ypow_one] at hy
    have e : ypow k 1336 = ypow k 1335 * ypow k 1 := ypow_add' k (by norm_num)
    rw [e, le_div_iff₀ hk0R]
    have hp := (ypow_pos hk 1335).le
    have : ypow k 1335 * ypow k 1 * k = ypow k 1335 * (k * ypow k 1) := by ring
    rw [this, hy]
    linarith
  have hgpos : 0 < |zPoolE D zR u| / k := lt_of_lt_of_le (ypow_pos hk 1336) hg
  have hzne : zPoolE D zR u ≠ zPoolE D zR w.ro := by
    rw [hzro]; intro h; rw [h, abs_zero] at hzu; linarith [ypow_pos hk 1335]
  obtain ⟨R_B, R_T, hret, hreachB, x, hx, y, hy, hxy⟩ :=
    exists_retained_pair_reach hzcls hs.reach hzne
  have hRex : ∃ R_T, RetOK inp w.ro (zPoolE D zR) (|zPoolE D zR u| / k) R_T := by
    refine ⟨R_T, R_B, hret, fun y' hy' => (hreachB y' hy').symm.trans hs.reach, ?_⟩
    rw [hzro, sub_zero] at hxy
    have hgle : |zPoolE D zR u| / k ≤ |zPoolE D zR x - zPoolE D zR y| := by
      rw [div_le_iff₀ hk0R]; linarith
    rcases le_total (zPoolE D zR y) (zPoolE D zR x) with h | h
    · exact ⟨y, hy, x, hx, by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hgle⟩
    · exact ⟨x, hx, y, hy, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hgle⟩
  -- reduce the exit
  unfold exchExit
  rw [dite_eq_left hk0, hDC]
  dsimp only
  rw [dite_eq_left hRex]
  obtain ⟨R_B', hret', hreach', i₁, hi₁, i₂, hi₂, hrange⟩ := Classical.choose_spec hRex
  -- the memberships of the backups and the hosts
  -- the placement is valid
  have hpos : ∀ a, 0 < (poolAcctOf D).effVal V inp a := fun a => by
    rw [PF.effVal a]; exact PF.pos a
  have hsetE : TK.slotListSet [(runOther inp D C0).1, (runOther inp D C0).2] =
      TK.wslotSet (poolAcctOf D).E := by
    rw [hset2, PF.E_eq]; unfold TK.wslotSet; rw [OracleDenseAuditF5.map_slot_plain]
  have hsub : TK.slotListSet [(runOther inp D C0).1, (runOther inp D C0).2] ⊆
      inp.W_slot.toSet := by
    rw [← hcov2.cover]; exact Set.subset_union_right
  have hpieces := piecesValid_exch (W := inp.W_slot)
    (P := [(runOther inp D C0).1, (runOther inp D C0).2]) hcov2 hbk hH₁ hH₂
    (X := w.X) (Y := w.Y) (fun _ => hs.X_sub) (fun _ => hs.Y_sub)
  set lam := lamOf K k (|zPoolE D zR u| / k) with hlam_def
  set R_T' := Classical.choose hRex with hRT'
  set P := exchPlacementR hk0 (poolAcctOf D) (runOther inp D C0).1
    [(runOther inp D C0).2] (exHostsOf inp r D w) R_T' (lam / (100 * ((K : ℝ) + 1))) lam
    with hP_def
  have hPv : P.Valid V inp := ⟨PF.valid, hpos, hpw2, hsetE, hsub, hpieces⟩
  -- the readings of the exchange
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hM₀ : inp.G.IsPerfectMatching (poolAcctOf D).M_acct := by
    have := PF.valid.matching; rw [PF.G_eq] at this; exact this
  have hold₀ := slotListSet_hold₀ hbk hH₁ hH₂ (X := w.X) (Y := w.Y) (fun _ => hs.X_sub)
    (fun _ => hs.Y_sub)
  have ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp [(runOther inp D C0).1,
      (runOther inp D C0).2] (exHostsOf inp r D w)) (poolAcctOf D).M_acct a ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) := by
    intro a
    have hfun : exBase V inp [(runOther inp D C0).1, (runOther inp D C0).2]
        (exHostsOf inp r D w) = fun a t => gTable V inp (poolAcctOf D).grants a t /
          inp.mval V a (TK.slotListSet [C0, D.R]) := by
      funext a t
      unfold exBase
      rw [hset2]
      congr 1
      exact congrFun (congrFun (gTable_congr hold₀) a) t
    rw [hfun]
    exact pool_table_short PF.valid PF.E_eq PF.G_eq hposB
      (fun a => by rw [PF.pool_val a]; exact PF.short a) a
  have hzB : ∀ a ∈ R_B', |exZ V inp [(runOther inp D C0).1,
      (runOther inp D C0).2] (exHostsOf inp r D w) a| ≤ ypow k 1245 := by
    intro a ha
    rw [hexZ a]
    have hBa := PF.pos a
    have habs : |zPoolE D zR a| = |zR a| / (D.cV a + D.RV a) := by
      show |-zR a / (D.cV a + D.RV a)| = _
      rw [abs_div, abs_neg, abs_of_pos hBa]
    rw [habs, div_le_iff₀ hBa]
    have h1 := hs.cover a (hreach' a ha)
    have h2 := PF.dem_le a
    have h3 := PF.cV0 a
    have h1245 := (ypow_pos hk 1245).le
    have h4 : KtaxF k * |zR a| ≤ D.cV a + D.RV a := by
      have := mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le one_pos (KtaxF_ge_one hk)).le
      linarith
    have := mul_le_mul_of_nonneg_left h4 h1245
    have e : ypow k 1245 * (KtaxF k * |zR a|) = |zR a| := by
      rw [← mul_assoc, mul_comm (ypow k 1245), hK, one_mul]
    linarith
  have hint : ∀ (s : Fin 8) (Z : CakeSlot), (Z.toSet ⊆ (atom r.lay.S (.sp s)).toSet) →
      ∀ a t, a ∈ inp.G.readers t ∨ a ∈ inp.G.readers (depot₀ inp) →
      |inp.mval V a (TK.slotListSet (restAround (atom r.lay.S (.sp s)) Z)) +
        inp.mval V a Z.toSet - inp.mval V a (atom r.lay.S (.home t 0)).toSet| ≤
      40 * ypow k 1411 / 4 * inp.mval V a (TK.slotListSet [(runOther inp D C0).1,
        (runOther inp D C0).2]) := by
    intro s Z hZ a t ha
    rw [mval_restAround (fun _ => hZ) a, hbank a]
    have h1 := host_interchange hinp hr hfine s t ha
    have h2 : inp.mval V a r.lay.S.C0.toSet ≤ 2 * (D.cV a + D.RV a) := by
      linarith [hC0 a, PF.RV0 a]
    have h3 := (ypow_pos hk 1411).le
    have h4 : 5 * ypow k 1411 * inp.mval V a r.lay.S.C0.toSet ≤
        5 * ypow k 1411 * (2 * (D.cV a + D.RV a)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hlampos : 0 < lam := by
    rw [hlam_def]; unfold lamOf; exact div_pos (div_pos hgpos (by positivity)) (by positivity)
  have hthr := OracleDenseSmallEPay.exchange_thresholds hk2 hinp.K_lt (g := |zPoolE D zR u| / k)
    hgpos.le (e_h := 40 * ypow k 1411) (by have := (ypow_pos hk 1411).le; positivity)
    ((exch_floor_arith40 hk).trans (mul_le_mul_of_nonneg_right hg (ypow_pos hk 5).le))
  have hpays : P.Pays V inp hM := by
    refine exchange_pays_rd hinp hdense hroute hk0 hPv hM (by rw [hset2]; exact hrun)
      (C_star := TK.C_star_trial) (by unfold TK.C_star_trial; norm_num)
      (OracleDenseFineCycleStage.scaleConditions_inp hinp hdense) hret' hgpos
      ⟨i₁, hi₁, i₂, hi₂, by rw [hexZ, hexZ]; exact hrange⟩ rfl
      (div_pos hlampos (by positivity)) le_rfl
      (by have := (ypow_pos hk 1411).le; positivity)
      (fun a t ha => hint w.s₁ w.X hs.X_sub a t ha) (fun a t ha => hint w.s₂ w.Y hs.Y_sub a t ha)
      hthr.1 hthr.2 hM₀ ht₀ hzB (by have := a_tol_nonneg hk TK.A_trial inp.j; positivity)
      (ypow_pos hk 1245).le (exch_aff_arith40 hk inp.j)
  have hspec := runPlacementOrd_spec2 C_w hCw0 hinp hdense hPv
    (S₂ := (runOther inp D C0).2) rfl (stockOrder k).symm
  -- the extended invariant of every candidate's holdings
  have hfragC : ∀ c (pay : Fin k → List CakeSlot),
      blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card → (∀ l, (pay l).length ≤ 4) →
      GrantsPW (fun l => P.hold c l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => P.hold c l ++ pay l) := by
    intro c pay hrunsP hpaylen hpw
    obtain ⟨Eh, hEh, hown⟩ := exOwnR_inl (exHostsOf inp r D w) R_T' c
    exact hfragC Eh hEh _ hown pay hrunsP hpaylen hpw
  have hreadC : ∀ c, (OracleDenseProp334.readCost inp (P.hold c) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
    intro c
    have hpw0 := GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hPv.cover c))
    have hpw : GrantsPW (fun l => P.hold c l ++ ([] : List CakeSlot)) := by simpa using hpw0
    have h := readCost_le_of_frag2 hinp (hfragC c (fun _ => []) (blockRuns_nil_le blk hk hcontig)
      (fun _ => by simp) hpw)
    simpa using h
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  refine SpecDep.map (SpecDep.of_spec hspec) fun o q ⟨⟨hsem, hpaysI, hshape, hE⟩, hq⟩ =>
    ⟨?_, ?_⟩
  · have hq' : (q : ℝ) ≤ (costNarrow inp P : ℝ) := by exact_mod_cast hq
    obtain ⟨c₁, -, hc₁⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Option (Fin k × Fin k)))
      ⟨none, Finset.mem_univ _⟩ (fun c => OracleDenseProp334.readCost inp (P.hold c))
    have hmax : (P.maxRead inp : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
      unfold Placement.maxRead; rw [hc₁]; exact hreadC c₁
    have h0 := hreadC P.c₀
    have e1 : P.others.length = 1 := rfl
    have e2 : P.pool.length = 2 := rfl
    unfold costNarrow Placement.payQ at hq'
    rw [e1, e2] at hq'
    push_cast at hq'
    have h1 := le_budget_of_A hCw hinp (q := (q : ℝ)) (by nlinarith)
    have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
    linarith
  · cases o with
    | done out =>
        show AuditPost C_w V inp blk out
        obtain ⟨c, hc⟩ := hshape
        rw [Equiv.symm_symm] at hc
        refine auditPost_of_shape2 hk hsem hc (fun acct kind hout => ?_)
          (fun pay hpf hpw => hfragC c pay (blockRuns_payFam2 blk hk hcontig hdisj2 hpf)
            (payLen_of_fam2 hpf) hpw) hfrag₀
        have h1 := hE out rfl acct kind hout
        have h2 : P.acct.E.length = 2 := by
          show (poolAcctOf D).E.length = 2; rw [PF.E_eq]; rfl
        have h3 := hundred_le_divSlotCap K inp.j
        rw [h2] at h1
        omega
    | declined =>
        exfalso
        obtain ⟨out, hout⟩ := hpaysI hM hpays
        cases hout


end ExitsG

/-! ## Part 6: The stage

The stage marks the anchor at every row's demand `max(b_i, D_i)` and finds the attaining row `u₀`
(as `OracleDenseFinePayExits.afterProbeF`).

* *A signed attainer* (`signedNB`): `u₀`'s demand is its transfer demand, with a witness on layout
  `a`. We want the exchange of Proposition 3.3.4 to find the witness's hosts whole at the depot,
  so we retain the layout `a.rev`. We read the witness's arms in every row. An excessive signed
  difference is a fresh measurement (`excDisc`). Otherwise we extend the anchor once, to cover
  `K_tax |z_a|` in every row linked to the witness's other row, as `OracleDenseFinePayExits` does.
* *A fit attainer*: we retain layout `0`.

Then Section F.5 runs on the awarded holdings with these marks (`afterMarksNB`). After close
shares, we read the anchor `R`. A held chart above `N^{-600}` of an account cannot occur. If every
row values `R` below `N^{-83} c_i`, the unfunded exit pays (`OracleDenseFineNeutralPass`).
Otherwise the attaining row is funded, and pays by Lemma D.1 (`fitExit`) or by the exchange
(`exchExit`), from the pool `[pk.rem, R]` (`smallENB`). -/

section Runner

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (unfundedExit)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseFinePayExits (ExtraWit nilF fitExit exchExit excDisc extMarks)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (markDem topOf f5Rest mkSE)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI wI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch shellByPos SignedRecutWit spI)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore obsEV)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ}

/-- The witness of a signed transfer demand, with its hosts: the child's working slot and the
spare host of its layout. -/
def toEW (w : SignedRecutWit k) : ExtraWit k := ⟨w.lay, w.r_other, wI w.lay, spI w.lay, w.X, w.Y⟩

variable (inp : EnclosedLevelInput n K k)

/-- **The stage after close shares on the awarded holdings**: read the anchor, check that the held
chart is small, take the unfunded exit when every row values the anchor below `N^{-83} c_i`, and
pay the funded attaining row `u` otherwise. -/
noncomputable def smallENB (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ) (dst : Fin 2) (u : Fin k)
    (sig : Option (ExtraWit k × (Fin k → ℝ))) (d : F5Data k) (cV : Fin k → ℝ)
    (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot)
    (R : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
    if ∃ i, ypow k 600 * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i then .pure (nilF inp)
    else if ∀ a, fR (inp.reader a) < ypow k 83 * cR r a then
      unfundedExit inp r pk (unfIn inp st steps recut D_tr dst
        fun a => d.sRec a + cV a + fR (inp.reader a))
    else match sig with
      | some (w, zR) => exchExit inp r.v2 (mkSE d acct held C R cV fun a => fR (inp.reader a)) u w zR
      | none => fitExit inp (mkSE d acct held C R cV fun a => fR (inp.reader a))

/-- **Section F.5 on the awarded holdings on the marks**, with the retained layout `dst`, the
demand `dem` and the final attainer `u`. -/
noncomputable def afterMarksNB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr dem marks : Fin k → ℝ) (dst : Fin 2) (u : Fin k)
    (sig : Option (ExtraWit k × (Fin k → ℝ))) : RWTree n (EnclosedLevelOutcome k) :=
  if hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst) then
    (readRestore inp ((recHeld (steps dst)).map TK.WeightedSlot.slot) (some pk.rem)
        (fun _ => [])).bind fun oR =>
    (readRestore inp ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (some pk.rem)
        (fun _ => [])).bind fun oS =>
      (f5Rest inp (mkF5NB inp hk r pk dst steps recut hP (obsEV inp (recHeld (steps dst)) oR)
          (obsEV inp (recHeld (steps dst.rev)) oS) dem) (fun _ => none) marks).bind fun o =>
        match o with
        | .done out => .pure out
        | .smallCrops _ _ _ => .pure (nilF inp)
        | .sharesClose acct held C R =>
            smallENB inp r pk st steps recut D_tr dst u sig
              (mkF5NB inp hk r pk dst steps recut hP (obsEV inp (recHeld (steps dst)) oR)
                (obsEV inp (recHeld (steps dst.rev)) oS) dem)
              (fun a => oR.fC (inp.reader a)) acct held C R
  else .pure (nilF inp)

/-- **The extended demand**: the demand, raised to `|z_i|` in the rows linked to `ro`. -/
noncomputable def extDemNB (dem : Fin k → ℝ) (ro : Fin k) (zR : Fin k → ℝ) : Fin k → ℝ :=
  fun i => max (dem i) (if (OracleDensePrelim.linkGraph inp).Reachable i ro then |zR i| else 0)

/-- The final attainer after the extension: the old attainer `u₀` if its new mark is the latest. -/
noncomputable def finalAtt (hk : 1 ≤ k) (dem' marks' : Fin k → ℝ) (u₀ : Fin k) : Fin k :=
  if marks' u₀ = marks' (topOf hk dem' marks') then u₀ else topOf hk dem' marks'

/-- **The signed attainer**: read the arms of `u₀`'s witness `w`, return a fresh measurement on
an excessive signed difference, and otherwise extend the anchor once and run Section F.5 with the
layout opposite to the witness retained. -/
noncomputable def signedNB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr marks : Fin k → ℝ) (u₀ : Fin k) (w : SignedRecutWit k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [w.X] (readerSet inp)).bind fun fX =>
  (TK.evalSlotListOnFinset [w.Y] (readerSet inp)).bind fun fY =>
    if hbad : ∃ a, Fm k * r.v2.full.sv a / (200 * k) <
        KtaxF k * |fX (inp.reader a) - fY (inp.reader a)| then
      .pure (excDisc inp r.v2.full.sv (toEW w) fX fY hbad.choose)
    else
      (extMarks inp r.v2.st.anchorHost (KtaxF k) (demNB st D_tr)
          (extDemNB inp (demNB st D_tr) w.r_other fun a => fX (inp.reader a) - fY (inp.reader a))
          marks).bind fun marks' =>
        afterMarksNB inp hk r pk st steps recut D_tr
          (extDemNB inp (demNB st D_tr) w.r_other fun a => fX (inp.reader a) - fY (inp.reader a))
          marks' w.lay.rev
          (finalAtt hk (extDemNB inp (demNB st D_tr) w.r_other
            fun a => fX (inp.reader a) - fY (inp.reader a)) marks' u₀)
          (some (toEW w, fun a => fX (inp.reader a) - fY (inp.reader a)))

/-- **Section F.5 on the awarded holdings, with its funded and unfunded exits.** Mark the anchor at
every row's demand, and run the signed stage for a signed attainer, or Section F.5 with layout `0`
retained for a fit attainer. -/
noncomputable def runNeutralPayF5AndUnfunded (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (wit : Fin k → Option (SignedRecutWit k)) :
    RWTree n (EnclosedLevelOutcome k) :=
  (markDem inp r.v2.st.anchorHost (KtaxF k) (demNB st D_tr)).bind fun marks =>
    if 0 < demNB st D_tr (topOf hk (demNB st D_tr) marks) ∧
        st.bErr (topOf hk (demNB st D_tr) marks) ≠ demNB st D_tr (topOf hk (demNB st D_tr) marks)
    then
      match wit (topOf hk (demNB st D_tr) marks) with
      | some w => signedNB inp hk r pk st steps recut D_tr marks (topOf hk (demNB st D_tr) marks) w
      | none => .pure (nilF inp)
    else afterMarksNB inp hk r pk st steps recut D_tr (demNB st D_tr) marks 0
      (topOf hk (demNB st D_tr) marks) none

end Runner

section MarksSpecNB

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (StrictPass rem_facts)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (unfundedExit unfundedExit_spec)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (markDem topOf f5Rest f5Rest_spec mkSE MarkOKD
  markOK_iff)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI wI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch shellByPos SignedRecutWit spI
  F5Extra)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore readRestore_spec obsEV obsEV_eq)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (GrantsPW blockRuns Bmax)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (DenseGrantsFrag2 ContigBlk)

variable {n K k : ℕ}

/-- **The constant of the level budget** of the stage: it covers Section F.5, the payments of
`OracleDenseFinePayExits` and the unfunded exit of `OracleDenseFineNeutralPass`. -/
noncomputable def C_w_neutral_pay_f5 : ℝ := 60000000000

lemma C_w_neutral_pay_f5_pos : 0 < C_w_neutral_pay_f5 := by
  unfold C_w_neutral_pay_f5; norm_num

lemma neutral_pay_consts {C_w : ℝ} (h : C_w_neutral_pay_f5 ≤ C_w) :
    OracleDenseF5Probe.C_w_f5_probe ≤ C_w ∧ OracleDenseF5Recut.C_w_f5_recut ≤ C_w ∧
      C_w_fine_prelim ≤ C_w ∧ 0 ≤ C_w := by
  unfold C_w_neutral_pay_f5 at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OracleDenseF5Probe.C_w_f5_probe; linarith
  · unfold OracleDenseF5Recut.C_w_f5_recut; linarith
  · unfold C_w_fine_prelim; linarith
  · linarith

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- What the exits need beyond `NBHyp` and `FragCtx`: the sites of the neutral rule, the strict
packet test, and the charging route. -/
structure ExitCtx (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : Prop where
  site : FineSiteFact inp (.ready r)
  strict : StrictPass r pk
  charge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)

lemma ExitCtx.route {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
    (h : ExitCtx j₀ inp r pk) : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp := by
  rcases h.charge with ⟨-, h⟩ | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- **Section F.5 on the awarded holdings on the marks meets the guarantee of the audit.** For any
demand that dominates the compression error and the transfer demand and fits the anchor, any
marks of this demand, any retained layout and any final attainer `u` whose mark is the latest,
with a fit error at `u` when there is no signed witness, and a good signed witness otherwise. -/
theorem afterMarksNB_spec (hCw : C_w_neutral_pay_f5 ≤ C_w)
    (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (hX : ExitCtx j₀ inp r pk)
    {dem : Fin k → ℝ} (hb : ∀ i, st.bErr i ≤ dem i) (hD : ∀ i, D_tr i ≤ dem i)
    (hfit : ∀ i, KtaxF k * dem i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.v2.st.anchorHost (KtaxF k) dem a (marks a))
    (dst : Fin 2) (u : Fin k) (hu : marks u = marks (topOf hk dem marks))
    (hupos : (∃ a, 0 < dem a) → 0 < dem u) (sig : Option (ExtraWit k × (Fin k → ℝ)))
    (hfitu : sig = none → 0 < dem u → st.bErr u = dem u)
    (hsigok : ∀ w zR, sig = some (w, zR) → SigOK V inp r.v2 dst dem u w zR)
    (x : ℕ) (hx : x ≤ 4 * k) :
    SpecDep V (fun out q => ((x + q : ℕ) : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarksNB inp hk r pk st steps recut D_tr dem marks dst u sig) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  obtain ⟨hCwp, hCwr, hCwf, hCw0⟩ := neutral_pay_consts hCw
  have hdem0 : ∀ i, 0 ≤ dem i := fun i => (H.D_nonneg i).trans (hD i)
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  have hP := OracleDenseF5Recut.shellByPos_part hr.v2 hk dst
  unfold afterMarksNB
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  have hH₁ := H.held_len dst
  have hH₂ := H.held_len dst.rev
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (some pk.rem) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (some pk.rem) (fun _ => [])
    (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  set c0 : Fin k → ℝ := fun a => oR.fC (inp.reader a) with hc0_def
  have hcV : ∀ a, c0 a = inp.mval V a pk.rem.toSet := by
    intro a; show oR.fC (inp.reader a) = _; rw [hoR.2.1 a, optSet_some]
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd_def
  have hF : F5Hyp V inp d := mkF5NB_hypG H dst hP hsR hsS hb hD hdem0 hfit
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = topOf hk dem marks := rfl
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (f5Rest_spec C_w hCw0 hF hinp hdense hmd)
    (f5Rest_reb hF hinp hmd))).bind fun o m₃ ⟨⟨⟨⟨hosem, hoext⟩, hleaf⟩, hrebl⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := fine_cost_le hCwr hinp hdense (m₃ := x + m₃) (m₅ := 0)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 (by simp; positivity)
    push_cast at h ⊢
    linarith
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, fragNB_done H hfc dst hoext hosem, fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (by simp) (by simp) acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false610 H dst hb hD hdem0 hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallENB
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G'', xR'', -, hacct'', -, hC, hRR'', hRdem⟩ := hoext
      have hRtop : R = d.anchor (marks (topOf hk dem marks)) := hleaf acct held C R rfl
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct'', d.effVal_retAcct G'' xR'' 0 0 0 i, hF.sRec i, hfR i, hRR'', hcV i]
        show _ + inp.mval V i (optSet (some pk.rem)) + _ = _
        rw [optSet_some]
      have hpos := hosem.2.2.1
      have hshare := hosem.2.2.2
      have hcVC : ∀ a, c0 a = inp.mval V a (optSet C) := by
        intro a; rw [hC]; show oR.fC (inp.reader a) = _; exact hoR.2.1 a
      by_cases hsig : ∃ i, ypow k 600 * (d.sRec i + c0 i + fR (inp.reader i)) < d.sRec i
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        exact sig_false610 H dst hb hD hdem0 hsR hosem hext ⟨i, by rw [hU i]; exact hi⟩
      rw [ite_eq_right hsig]
      push Not at hsig
      have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) ≤
          ypow k 600 * acct.effVal V inp i := by
        intro i
        have := hsig i
        rw [hF.sRec i] at this
        rw [hU i, hF.sRec i]
        exact this
      by_cases hunf : ∀ a, fR (inp.reader a) < ypow k 83 * cR r a
      · -- no demand is funded: the unfunded exit
        rw [ite_eq_left hunf]
        have hval := unfIn_valid610 H dst (U := fun a => d.sRec a + c0 a + fR (inp.reader a))
          (RV := fun a => fR (inp.reader a)) (fun i => ?_) (fun i => ?_) (fun i => ?_) hunf
        · refine (unfundedExit_spec hCwf hinp hdense hfc.blocks hfc.contig hr hX.site H.regime
            H.pk_valid hX.strict hval hX.charge).mono fun out m₅ ⟨h5, hpost⟩ => ⟨?_, hpost⟩
          have := hcost m₄ m₅ hm₄ h5
          simpa only [Nat.add_assoc] using this
        · exact le_trans (le_of_eq (hF.sRec i).symm) (hsig i)
        · show d.sRec i + c0 i + fR (inp.reader i) = _
          rw [hF.sRec i, hcV i]
          rfl
        · show KtaxF k * demNB st D_tr i ≤ fR (inp.reader i)
          rw [hfR i]
          have h1 := hRdem i
          rw [hRR''] at h1 ⊢
          have h2 : demNB st D_tr i ≤ dem i := max_le (hb i) (hD i)
          have h3 := mul_le_mul_of_nonneg_left h2 hKpos.le
          exact h3.trans h1
      · -- a funded row: the funded exits
        rw [ite_eq_right hunf]
        obtain ⟨wr, hwr⟩ : ∃ a, ypow k 83 * cR r a ≤ fR (inp.reader a) := by
          by_contra hc
          push Not at hc
          exact hunf hc
        obtain ⟨G', xR, hreb, hacct, hRR⟩ := hrebl
        set D := mkSE d acct held C R c0 fun a => fR (inp.reader a) with hD_def
        have PF : PoolFacts V inp pk.rem dem D :=
          poolFactsG hinp hF (C0 := pk.rem) rfl rfl rfl hosem hext ⟨G', xR, hreb, hacct, hRR⟩
            hcVC hfR (fun i => hsmall i)
        have hcVD : ∀ a, D.cV a = inp.mval V a pk.rem.toSet := hcV
        have hRVD : ∀ a, D.RV a = inp.mval V a D.R.toSet := hfR
        -- the attaining row is funded
        have hfa := fun v => funded_all hk (s := d.sRec) (c := c0) (R := fun a => fR (inp.reader a))
          (U := fun a => acct.effVal V inp a) hU hpos
          (fun a => by rw [hF.sRec a]; exact OracleDenseG3Restore.held_effVal_nonneg hF.held hk _)
          (fun a => by rw [hcV a]; exact mval_nonneg a _)
          (fun a => by rw [hfR a]; exact mval_nonneg a _)
          (fun a => by rw [hU a]; exact hsig a)
          (fun a b => by rw [hfR a, hfR b]; exact (hshare a b).2.2)
          (w := wr) (cw := cR r wr)
          (by rw [hcV wr]; exact (rem_facts hinp hr H.regime H.pk_valid wr).2.2) hwr v
        have hRupos : 0 < fR (inp.reader u) := by
          have h1 := (hfa u).1
          have h2 := hpos u
          have h3 := ypow_pos hk 83
          have : 0 < ypow k 83 / 8 * acct.effVal V inp u := by positivity
          linarith
        have hex : ∃ a, 0 < dem a := by
          by_contra hnone
          obtain ⟨-, -, hzero⟩ := anchor_facts hF hmd
          have hx := hzero hnone
          rw [htop] at hx
          have hR0u : fR (inp.reader u) = 0 := by
            rw [hfR u, hRtop, hx]; exact OracleDenseF5ProbeBridge.mval_anchor_left d u
          linarith
        have hdu := hupos hex
        have hRu : fR (inp.reader u) = KtaxF k * dem u := by
          obtain ⟨h1, -, h3⟩ := (hmd u).1 hdu
          rw [hfR u, hRtop, ← hu]
          exact prefix_val _ d.anchorHost h1 h3 (hF.demand_host u)
        have hfund : Funded dem u D := ⟨hdu, hRu, (hfa u).2⟩
        -- the grants of the account on the pool
        have hgr : (poolAcctOf D).grants = poolGrants d G' xR := by
          funext l
          show acct.grants l ++ _ = _
          rw [hacct]
          rfl
        have hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants := by
          have hpw := GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover PF.cover)
          rw [hgr] at hpw ⊢
          have h := fragPoolNB H hfc dst hreb.part (pay := fun _ => [])
            (blockRuns_nil_le blk hk hfc.contig) (fun _ => by simp) (by simpa using hpw)
          simpa using h
        have hcost' : ∀ (out : EnclosedLevelOutcome k) (m₅ : ℕ), (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
            AuditPost C_w V inp blk out →
            ((x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
              (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ AuditPost C_w V inp blk out := by
          intro out m₅ h5 hpost
          exact ⟨hcost m₄ m₅ hm₄ (by linarith), hpost⟩
        cases sig with
        | none =>
            dsimp only
            have hfitb : dem u = (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls u)).b *
                r.v2.full.sv u := by
              rw [← hfitu rfl hdu, H.bErr_eq u]
            refine (fitExit_specG hCwp hinp hdense hfc.contig PF hcVD hRVD hfund
              (sv := r.v2.full.sv) hr.v2.sv_eq hfitb hfrag₀ ?_).mono
              fun out m₅ ⟨h5, hpost⟩ => ?_
            · intro pay hruns hlen hpw
              rw [hgr] at hpw ⊢
              exact fragPoolNB H hfc dst hreb.part hruns hlen hpw
            · have := hcost' out m₅ h5 hpost
              simpa only [Nat.add_assoc] using this
        | some p =>
            obtain ⟨w, zR⟩ := p
            dsimp only
            have hs := hsigok w zR rfl
            have hC0 : ∀ a, inp.mval V a r.v2.lay.S.C0.toSet ≤ 2 * D.cV a := by
              intro a
              rw [hcVD a, ← OracleDenseFineNeutral.cR_eq hinp hr a]
              exact (rem_facts hinp hr H.regime H.pk_valid a).2.1
            have hK0 : ∀ t, ({atom r.v2.lay.S (.home t 0)} : Multiset CakeSlot) +
                (if t = depot₀ inp then ↑[atom r.v2.lay.S (.sp w.s₁), atom r.v2.lay.S (.sp w.s₂)]
                  else 0) ≤ ((poolAcctOf D).grants t : Multiset CakeSlot) := by
              intro t
              have h := famOf_out_poolNB H (pk := pk) (hP := hP) (sR := sR) (sS := sS) (dem := dem)
                G' xR hs.hne hs.h₁ hs.h₂ {t} t
              rw [hgr]
              refine le_trans ?_ h
              unfold outOf
              rw [ite_eq_left (Finset.mem_singleton_self t)]
              exact Multiset.le_add_left _ _
            obtain ⟨hbk, hH₁, hH₂⟩ := exch_mem hK0
            refine (exchExit_specG hCwp hinp hdense hr.v2 H.regime.1 hX.route hfc.contig PF hcVD
              hRVD hC0 hfund hs hbk hH₁ hH₂ hfrag₀ ?_).mono fun out m₅ ⟨h5, hpost⟩ => ?_
            · intro Eh hEh own hown pay hruns hlen hpw
              rw [hgr] at hpw ⊢
              exact fragExchNB H hfc dst hreb.part hs.hne hs.h₁ hs.h₂ w.X w.Y Eh hEh own hown hruns
                hlen hpw
            · have := hcost' out m₅ h5 hpost
              simpa only [Nat.add_assoc] using this

end MarksSpecNB

section SignedSpecNB

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (markDem markDem_spec topOf MarkOKD)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI wI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch shellByPos SignedRecutWit spI
  spareHost)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_probe)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- **What a witness of a transfer demand of row `i` records**: the other row is the child's
representative of `i`, the arms lie in the child's working slot and in the spare host, they are
worth the same to the other row, and the demand is at most `C_probe` times row `i`'s signed
difference. -/
structure WitFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (st : DensePrelimState n K k) (D_tr : Fin k → ℝ)
    (w : SignedRecutWit k) (i : Fin k) : Prop where
  ro : w.r_other = rch st w.lay i
  X_sub : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet
  Y_sub : w.Y.toSet ⊆ (spareHost r.v2 w.lay).toSet
  eq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet
  le : D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|

lemma C_probe_le_N5 (hk : 1 ≤ k) : C_probe k ≤ N_prec k ^ 5 := by
  unfold C_probe
  rw [← ypow_def, inv_pow, inv_inv]
  have hN : (1 : ℝ) ≤ N_prec k := by
    unfold N_prec; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact pow_le_pow_right₀ hN (by norm_num)

lemma one_le_N5 (hk : 1 ≤ k) : (1 : ℝ) ≤ N_prec k ^ 5 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (1 : ℝ) ≤ N_prec k := by unfold N_prec; nlinarith
  exact one_le_pow₀ hN

/-- **The witness of a signed attainer is good**, with the child links of the posted state. -/
lemma witOK_of (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hlinkS : OracleDenseEqualCompComplete.ChildLink inp st) {w : SignedRecutWit k} {u : Fin k}
    (hw : WitFacts V inp r st D_tr w u) {Dv : ℝ} (hDv : Dv = D_tr u) :
    WitOK V inp r.v2 (toEW w) u Dv := by
  have hr := H.ready
  refine ⟨(OracleDenseF5ProbeBridge.spI_ne_wI w.lay).symm, ?_, ?_, ?_, hw.Y_sub, hw.eq, ?_, ?_⟩
  · have : ∀ l : Fin 2, HostIdx l.rev (wI l) := by unfold HostIdx; decide
    exact this w.lay
  · have : ∀ l : Fin 2, HostIdx l.rev (spI l) := by unfold HostIdx; decide
    exact this w.lay
  · show w.X.toSet ⊆ (atom r.v2.lay.S (.sp (wI w.lay))).toSet
    rw [← hr.v2.W_slot w.lay, ← H.same.W_slot w.lay]; exact hw.X_sub
  · show (OracleDensePrelim.linkGraph inp).Reachable u w.r_other
    rw [hw.ro]; exact hlinkS w.lay u
  · rw [hDv]
    exact hw.le.trans (mul_le_mul_of_nonneg_right (C_probe_le_N5 hk) (abs_nonneg _))

/-- **The signed stage meets the guarantee** within the budget of the stage. -/
theorem signedNB_spec (hCw : C_w_neutral_pay_f5 ≤ C_w)
    (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (hX : ExitCtx j₀ inp r pk)
    (hlinkS : OracleDenseEqualCompComplete.ChildLink inp st) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.v2.st.anchorHost (KtaxF k) (demNB st D_tr) a (marks a))
    {u₀ : Fin k} (hu₀ : u₀ = topOf hk (demNB st D_tr) marks) (hpos : 0 < demNB st D_tr u₀)
    (hsgn : st.bErr u₀ ≠ demNB st D_tr u₀) {w : SignedRecutWit k}
    (hw : WitFacts V inp r st D_tr w u₀) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (signedNB inp hk r pk st steps recut D_tr marks u₀ w) := by
  have hinp := H.inp_valid
  have hr := H.ready
  obtain ⟨hCwp, -, -, hCw0⟩ := neutral_pay_consts hCw
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  set dem := demNB st D_tr with hdem_def
  have hDu : D_tr u₀ = dem u₀ := by
    rcases max_choice (st.bErr u₀) (D_tr u₀) with h | h
    · exact absurd h.symm hsgn
    · exact h.symm
  have hwok : WitOK V inp r.v2 (toEW w) u₀ (dem u₀) := witOK_of H hlinkS hw hDu.symm
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (H.D_nonneg a).trans (le_max_right _ _)
  unfold signedNB
  refine (SpecDep.of_spec (readSlot_spec V inp w.X)).bind fun fX mX ⟨hfX, hmX⟩ => ?_
  refine (SpecDep.of_spec (readSlot_spec V inp w.Y)).bind fun fY mY ⟨hfY, hmY⟩ => ?_
  have hfX' : ∀ a, fX (inp.reader a) = inp.mval V a (toEW w).X.toSet := hfX
  have hfY' : ∀ a, fY (inp.reader a) = inp.mval V a (toEW w).Y.toSet := hfY
  by_cases hbad : ∃ a, Fm k * r.v2.full.sv a / (200 * k) <
      KtaxF k * |fX (inp.reader a) - fY (inp.reader a)|
  · rw [dite_eq_left hbad]
    refine .pure ⟨?_, excDisc_post hinp hr.v2 hwok hfX' hfY' hbad.choose_spec⟩
    have h := le_budget_of_A hCwp hinp (q := ((k + (mX + (mY + 0)) : ℕ) : ℝ)) (by
      have hkA := OracleDenseF1Complete.k_le_A hinp
      have hA1 := OracleDenseF1Complete.one_le_A hinp
      have : ((k + (mX + (mY + 0)) : ℕ) : ℝ) ≤ 3 * k := by
        have : k + (mX + (mY + 0)) ≤ 3 * k := by omega
        exact_mod_cast this
      linarith)
    linarith
  rw [dite_eq_right hbad]
  push Not at hbad
  set zR : Fin k → ℝ := fun a => fX (inp.reader a) - fY (inp.reader a) with hzR_def
  have hzR : ∀ a, zR a = inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet := fun a => by
    simp only [zR, hfX a, hfY a]
  set dem' := extDemNB inp dem w.r_other zR with hdem'_def
  have hle : ∀ a, dem a ≤ dem' a := fun a => le_max_left _ _
  have hdem'0 : ∀ a, 0 ≤ dem' a := fun a => (hdem0 a).trans (hle a)
  have hfit0 : ∀ a, KtaxF k * dem a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (st.bErr a) (D_tr a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (H.same.bErr_fit' hr.v2 a) (H.D_fit a)
  have hfit' : ∀ a, KtaxF k * dem' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (dem a) _ ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le]
    refine max_le (hfit0 a) ?_
    split_ifs
    · rw [← hr.v2.sv_eq a]; exact hbad a
    · rw [mul_zero]; exact div_nonneg (mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le)
        (by positivity)
  have hhost' : ∀ a, KtaxF k * dem' a ≤ inp.mval V a r.v2.st.anchorHost.toSet := by
    intro a
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr.v2 a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
      mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (hfit' a).trans (this.trans hA)
  refine (SpecDep.of_spec (extMarks_spec (V := V) (inp := inp) r.v2.st.anchorHost hKpos hdem0 hle hm
    hhost')).bind fun marks' mE ⟨⟨hm', hkeep, hmono⟩, hmE⟩ => ?_
  -- the final attainer
  have hzero : ∀ a, ¬ 0 < dem a → marks a ≤ marks u₀ := by
    intro a ha
    rw [(hm a).2 ha]
    exact ((hm u₀).1 hpos).1
  have hfa := final_attainer hk hu₀ hpos hle hkeep hmono hzero
  set u₁ := finalAtt hk dem' marks' u₀ with hu₁_def
  have hu₁ : marks' u₁ = marks' (topOf hk dem' marks') := hfa.1
  have hpos₁ : 0 < dem' u₁ := hfa.2.1
  have hu₁or : u₁ = u₀ ∨ dem u₁ < dem' u₁ := hfa.2.2
  have hN5 := one_le_N5 hk
  -- the witness of the final attainer
  have hsig : SigOK V inp r.v2 w.lay.rev dem' u₁ (toEW w) zR := by
    refine ⟨hwok.hne, hwok.h₁, hwok.h₂, hwok.X_sub, hwok.Y_sub, hwok.eq, hzR, ?_, ?_, ?_⟩
    · rcases hu₁or with h | h
      · show (OracleDensePrelim.linkGraph inp).Reachable u₁ w.r_other
        rw [show u₁ = u₀ from h]; exact hwok.reach
      · show (OracleDensePrelim.linkGraph inp).Reachable u₁ w.r_other
        by_contra hn
        have : dem' u₁ = dem u₁ := by
          show max (dem u₁) (if (OracleDensePrelim.linkGraph inp).Reachable u₁ w.r_other
            then |zR u₁| else 0) = _
          rw [ite_eq_right hn]
          exact max_eq_left (hdem0 u₁)
        linarith
    · rcases hu₁or with h | h
      · rw [show u₁ = u₀ from h]
        show max (dem u₀) _ ≤ _
        refine max_le ?_ ?_
        · have h' : dem u₀ ≤ N_prec k ^ 5 * |zR u₀| := by rw [hzR u₀]; exact hwok.le
          exact h'
        · split_ifs
          · exact le_mul_of_one_le_left (abs_nonneg _) hN5
          · exact mul_nonneg (by positivity) (abs_nonneg _)
      · have hmax : dem' u₁ = (if (OracleDensePrelim.linkGraph inp).Reachable u₁ w.r_other
            then |zR u₁| else 0) := by
          show max (dem u₁) _ = _
          rcases max_choice (dem u₁) (if (OracleDensePrelim.linkGraph inp).Reachable u₁ w.r_other
            then |zR u₁| else 0) with hc | hc
          · have : dem' u₁ = dem u₁ := hc
            linarith
          · exact hc
        rw [hmax]
        split_ifs
        · exact le_mul_of_one_le_left (abs_nonneg _) hN5
        · exact mul_nonneg (by positivity) (abs_nonneg _)
    · intro a ha
      have ha' : (OracleDensePrelim.linkGraph inp).Reachable a w.r_other := ha
      show |zR a| ≤ max (dem a) _
      rw [ite_eq_left ha']
      exact le_max_right _ _
  have hspec := afterMarksNB_spec hCw H hfc hX (dem := dem')
    (fun i => (le_max_left _ _).trans (hle i)) (fun i => (le_max_right _ _).trans (hle i)) hfit'
    hm' w.lay.rev u₁ hu₁ (fun _ => hpos₁) (some (toEW w, zR)) (fun h => by cases h)
    (fun w' zR' h => by
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hsig)
    (k + (mX + (mY + mE))) (by omega)
  refine hspec.mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
  have e : k + (mX + (mY + (mE + q))) = k + (mX + (mY + mE)) + q := by omega
  rw [e]; exact hq

end SignedSpecNB

section TopSpec

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (StrictPass)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseFinePayExits (nilF)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (markDem markDem_spec topOf SamePhys)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch SignedRecutWit spareHost)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost ChildrenOK RecutOK NoLift)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol C_probe)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

/-- **The stage meets the guarantee of the audit within `21/64` of the level budget**, from the
hand-over `NBHyp`, the context of the fragmentation and of the exits, the child links of the posted
state, and the witnesses of the transfer demands. -/
theorem runNeutralPayF5AndUnfunded_specNB (hCw : C_w_neutral_pay_f5 ≤ C_w)
    (H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (hfc : FragCtx C_w j₀ V inp blk st steps recut) (hX : ExitCtx j₀ inp r pk)
    (hlinkS : OracleDenseEqualCompComplete.ChildLink inp st)
    {wit : Fin k → Option (SignedRecutWit k)}
    (hwit : ∀ i, 0 < D_tr i → ∃ w, wit i = some w ∧ WitFacts V inp r st D_tr w i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runNeutralPayF5AndUnfunded inp hk r pk st steps recut D_tr wit) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  set dem := demNB st D_tr with hdem_def
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (H.D_nonneg a).trans (le_max_right _ _)
  have hfit0 : ∀ a, KtaxF k * dem a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (st.bErr a) (D_tr a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (H.same.bErr_fit' hr.v2 a) (H.D_fit a)
  have hhost : ∀ a, KtaxF k * dem a ≤ inp.mval V a r.v2.st.anchorHost.toSet := by
    intro a
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr.v2 a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
      mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (hfit0 a).trans (this.trans hA)
  unfold runNeutralPayF5AndUnfunded
  refine (SpecDep.of_spec (markDem_spec V inp r.v2.st.anchorHost hKpos.le hdem0 hhost)).bind
    fun marks m₀ ⟨hm, hm₀⟩ => ?_
  set u₀ := topOf hk dem marks with hu₀_def
  have hfin : ∀ q : ℕ, ((k + q : ℕ) : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₀ + q : ℕ) : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro q hq
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    linarith
  by_cases hsg : 0 < dem u₀ ∧ st.bErr u₀ ≠ dem u₀
  · rw [ite_eq_left hsg]
    obtain ⟨hpos, hsgn⟩ := hsg
    have hDu : 0 < D_tr u₀ := by
      rcases max_choice (st.bErr u₀) (D_tr u₀) with h | h
      · exact absurd h.symm hsgn
      · have : dem u₀ = D_tr u₀ := h
        linarith
    obtain ⟨w, hw, hwf⟩ := hwit u₀ hDu
    rw [hw]
    dsimp only
    exact (signedNB_spec hCw H hfc hX hlinkS hm rfl hpos hsgn hwf).mono
      fun out q ⟨hq, hpost⟩ => ⟨hfin q hq, hpost⟩
  · rw [ite_eq_right hsg]
    have hfitu : 0 < dem u₀ → st.bErr u₀ = dem u₀ := by
      intro h; by_contra hne; exact hsg ⟨h, hne⟩
    have hupos : (∃ a, 0 < dem a) → 0 < dem u₀ := fun hex =>
      (OracleDenseFinePayExits.topOf_spec hk dem marks hex).1
    exact (afterMarksNB_spec hCw H hfc hX (dem := dem) (fun i => le_max_left _ _)
      (fun i => le_max_right _ _) hfit0 hm 0 u₀ rfl hupos none (fun _ => hfitu)
      (fun _ _ h => by cases h) k (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨hfin q hq, hpost⟩

/-- The posted children keep the classes of the ready hand-off's children, so their
representatives are the same (`OracleDenseFineNeutralPost.PostedExt.Valid.child_eq`). -/
lemma rch_eq_of_posted {extP : OracleDenseFineNeutralPost.PostedExt n K k}
    (h : extP.Valid j₀ V inp hk r pk st) (a : Fin 2) (i : Fin k) :
    rch st a i = rch r.v2.st a i := by
  unfold rch
  rw [h.child_eq a]

/-- **Section F.5 on the awarded holdings, with its funded and unfunded exits, returns an outcome
with the guarantee of the audit within `21/64` of the level budget.** The hypotheses are those of
the restoration at bank exponent `610` (`OracleDenseFineNeutralRestore610.F5In`), and `hrch`: the
posted children have the representatives of the ready hand-off's children, as
`rch_eq_of_posted` shows for the posted state of `OracleDenseFineNeutralPost`. -/
theorem runNeutralPayF5AndUnfunded_spec (hCw : C_w_neutral_pay_f5 ≤ C_w)
    {wit : Fin k → Option (SignedRecutWit k)}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K)
    (hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    (hr : r.Valid j₀ V inp) (hsite : OracleDenseFineNeutral.FineSiteFact inp (.ready r))
    (hreg : OracleDenseFineNeutral.RegimeR inp r) (hpk : pk.Valid V inp r)
    (hstrict : OracleDenseFineNeutralPay.StrictPass r pk)
    (hst : st.Valid j₀ V inp) (hsame : OracleDenseF5ProbeBridge.SamePhys r.v2 st)
    (hcoarse : OracleDenseFineRootTail.Coarse inp st)
    (hbErr : ∀ i, st.bErr i =
      (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i)
    (hch : OracleDenseF1Complete.ChildrenOK C_w j₀ V inp blk st steps)
    (hok : ∀ a, OracleDenseF1Complete.RecutOK V st blk a (steps a) (recut a))
    (_hnl : ∀ a, OracleDenseF1Complete.NoLift V inp (steps a))
    (hlast : ∀ a, ∃ t, (steps a).getLast? = some t ∧
      OracleDenseAuditF5.HeldOK K inp.j (OracleDenseHandOff.lastHeld t) ∧
      inp.G.IsPerfectMatching (OracleDenseHandOff.lastMatch t))
    (hcover : ∀ a, OracleDenseFineNeutralPass.C0CoverP C_w j₀ V inp blk r
      (OracleDenseFineNeutralPost.layX inp a (recut a)
        (OracleDenseFineNeutralPass.parkE inp (fun _ => [])
          (OracleDenseF5Recut.recHeld (steps a)))))
    (_hcover_nb : ∀ a, SlotCover inp.W_slot
      (OracleDenseFineNeutralPost.awHoldNb inp hk r pk
        (OracleDenseFineNeutralPost.layX inp a (recut a) (fun _ => []))
        (OracleDenseF5Recut.recMatch inp.M₀ (steps a)))
      ((OracleDenseF5Recut.recHeld (steps a)).map TK.WeightedSlot.slot ++
        OracleDenseFineNeutralPost.remSlotsNb inp hk r pk
          (OracleDenseF5Recut.recMatch inp.M₀ (steps a))))
    (hD_nonneg : ∀ i, 0 ≤ D_tr i)
    (hD_fit : ∀ i, OracleDenseF1Transfer.KtaxF k * D_tr i ≤
      OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hwit : ∀ i, 0 < D_tr i → ∃ w, wit i = some w ∧
      w.r_other = OracleDenseF1Transfer.rch st w.lay i ∧ inp.reader w.r_other ≠ inp.reader i ∧
      w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧
      w.Y.toSet ⊆ (OracleDenseF5Recut.spareHost r.v2 w.lay).toSet ∧
      Disjoint w.X.toSet w.Y.toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      D_tr i ≤ OracleDenseF5Probe.C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|)
    (hprobe : ∀ a t, (steps a).getLast? = some t → ∀ i,
      inp.G.rowShortfall (fun a' l =>
        OracleDenseFineNeutralPass.postT V inp hk r pk a (recut a) (fun _ => []) a' l +
          TK.wslotRefundVal (V (inp.reader a')) (OracleDenseHandOff.lastHeld t) l)
        (OracleDenseHandOff.lastMatch t) i ≤
      (OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k) *
        TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t) + st.bErr i + D_tr i)
    (hawarded : ∀ a t, (steps a).getLast? = some t → ∀ i,
      inp.G.rowShortfall (OracleDenseAuditF5.effScoreOf V inp
        (OracleDenseFineNeutralPost.awHoldNb inp hk r pk
          (OracleDenseFineNeutralPost.layX inp a (recut a) (fun _ => []))
          (OracleDenseF5Recut.recMatch inp.M₀ (steps a)))
        (OracleDenseHandOff.lastHeld t)) (OracleDenseHandOff.lastMatch t) i ≤
      (OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k) *
        TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t) + st.bErr i + D_tr i +
        2 * (k * OracleDenseFineNeutral.eBack k) * OracleDenseAuditG3.listVal (V (inp.reader i))
          (OracleDenseFineNeutralPost.remSlotsNb inp hk r pk
            (OracleDenseF5Recut.recMatch inp.M₀ (steps a))))
    (hkeep610 : ∀ a t, (steps a).getLast? = some t →
      (∀ i, 2 * OracleDenseAuditF5.ypow k 610 *
        (inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) +
          OracleDenseAuditG3.listVal (V (inp.reader i))
            (OracleDenseFineNeutralPost.remSlotsNb inp hk r pk
              (OracleDenseF5Recut.recMatch inp.M₀ (steps a)))) ≤
        TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) →
      (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) →
      (∀ i, st.bErr i + D_tr i ≤
        OracleDenseAuditF5.ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) →
      False)
    (hrch : ∀ a i, OracleDenseF1Transfer.rch st a i = OracleDenseF1Transfer.rch r.v2.st a i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runNeutralPayF5AndUnfunded inp hk r pk st steps recut D_tr wit) := by
  have H : NBHyp C_w j₀ V inp blk hk r pk st steps recut D_tr :=
    ⟨hinp, hdense, hr, hreg, hpk, hsame, hst, hbErr, hch, hlast, hcover, hD_nonneg, hD_fit,
      hprobe,
      fun a t ht i => by
        unfold awNB remNB
        rw [OracleDenseFineNeutralStep.effScore_aw_eq, OracleDenseFineNeutralStep.remSlots_eq]
        exact hawarded a t ht i,
      fun a t ht hb hpos hsm => by
        refine hkeep610 a t ht (fun i => ?_) hpos hsm
        have h := hb i
        unfold remNB at h
        rw [OracleDenseFineNeutralStep.remSlots_eq] at h
        exact h⟩
  have hfc : FragCtx C_w j₀ V inp blk st steps recut := ⟨hcoarse, hok, hB, hc⟩
  have hX : ExitCtx j₀ inp r pk := ⟨hsite, hstrict, hcharge⟩
  have hlinkS : OracleDenseEqualCompComplete.ChildLink inp st := by
    intro a i
    rw [hrch a i]
    exact hlink a i
  refine runNeutralPayF5AndUnfunded_specNB hCw H hfc hX hlinkS (fun i hi => ?_)
  obtain ⟨w, hw, hro, -, hXW, hYS, -, heq, hle⟩ := hwit i hi
  exact ⟨w, hw, ⟨hro, hXW, hYS, heq, hle⟩⟩

end TopSpec


end LeanCubic.UpperBound.OracleDenseFineNeutralPayF5
