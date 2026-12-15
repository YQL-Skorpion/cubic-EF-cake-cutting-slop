import LeanCubic.UpperBound.OracleDenseF5ProbeBridge
import LeanCubic.UpperBound.OracleDenseSmallEPay
import LeanCubic.UpperBound.OracleDenseCompCalExit
import LeanCubic.UpperBound.OracleDensePayPlan
import LeanCubic.UpperBound.OracleDenseFineCycleStage

/-!
# The payment exits after close shares on a small held chart

`OracleDenseF5ProbeBridge` runs the probe and Section F.5 on the recut grants, and leaves the two
payments after close shares on a small held chart as exits: the private-price payment of
Lemma D.1 and the signed exchange of Proposition 3.3.4. This module builds both payments, the
funded exit of Lemma C.3 for a failed calibration, and a runner that uses them. We want the
runner to keep the guarantee of the bridge, namely an outcome with `AuditPost` within `(16/64)`
of the level budget, while only the auxiliary and the calibrated exits stay callbacks
(`runProbeAndF5WithExits_spec`).

## The idea

The payments pay from the anchor `R` alone. So we grant the held chart and the reserve to the
depot and keep `R` as the whole held chart (`anchAcct`). This needs room in the account's
tolerance, which comes from the rebalancing of Section F.5 (it costs half the tolerance and
`12 θ (c^0 + R)`), and from the funding test of Section F.5: the signal of the attaining row `u`
is funded when `c_u ≤ t_F R_u`, i.e. `g ≥ t c₀` in the paper. A funded signal makes the reserve
and the held chart negligible beside the anchor in every row, since the shares agree. A payment
from one slot hands out one consecutive family in the stock's order, which keeps the extended
fragmentation invariant (`frag_of_decomp_pay_b`).

For the exchange, the witness of a signed demand lies on two whole special slots of the depot of
the retained layout, and every title holds its home backup. The stock makes the hosts
interchangeable with the backups only in the readers of the backup's title and of the depot, and
the anchor covers the signed differences only in the rows linked to the witness. Both suffice
once the exchanges are confined to the titles of one retained component, whose readers lie in
the component (`exchange_pays_rd`). To make the anchor cover the selected class, the runner
extends the anchor once before Section F.5, as the paper does.

## What the module proves

1. *The rebalancing certificate* (Part 1). A close-shares outcome of `f5Rest` holds the retained
   account of grants whose boundary shifts passed (`f5Rest_reb`).
2. *The account on the anchor* (Parts 2 and 3). It is valid when the held chart and the reserve
   leave room in half the tolerance (`anchAcct_valid`), which a funded signal guarantees
   (`funded_row`, `anchRoom_of`). An unfunded signal leaves every demand below `4 / t_F` times its
   reserve over `K_tax` (`unfunded_row`).
3. *The extended invariant* (Parts 4 and 9). The grants of the account on the anchor, with or
   without a payment (`frag_anchGrants_pay`, `frag_anchGrants`), and the holdings of every
   exchange candidate (`frag_exchHold`), decompose like the retained grants.
4. *Lemma D.1* (Parts 5, 6 and 14). `payOnAnchor_spec` pays any plan certified on the true table.
   On the heavy private incidences of a class, the table on the anchor is the entrance table
   scaled by `σ_c(W) / R_c` plus title offsets, so the entrance fit gives a `privatePrice` batch
   (`fitPlan_exists`), and `fitExit_spec` returns `AuditPost` within `(4/64)` of the budget.
5. *Proposition 3.3.4* (Parts 7, 8, 10 to 12). The restricted placement `exchPlacementR`, its
   installation error in the readers of the moved titles (`exchErrR`), and `exchange_pays_rd`.
   The hosts are split around their arms (`restAround`, `piecesValid_exch`). The walk pigeonhole
   finds the retained pair inside the selected class (`exists_retained_pair_reach`), the stock
   bounds the installation error by `e_h = 160 e₀ t_F` (`home_pub_close`, `exch_floor`), and
   `exchExit_spec` returns `AuditPost` within `(4/64)` of the budget.
6. *The runner* (Parts 13 and 14). After the marking, a signed attainer's witness decides
   the retained layout. The runner reads both arms, returns an excessive difference in the
   selected class as a discrepancy (`excDisc_post`), and re-cuts the anchor host for the rows
   whose demand grows (`extendMarks_spec`). Then either the attaining row grew, or the anchor ends
   at the old attainer's mark, so a row of the class is covered by `K_tax C_probe` times its
   difference of the arms (`afterProbeX_spec`). The close-shares stage dispatches on the funding
   test (`smallEStageX_spec`).
7. *Lemma C.3* (Part 16). At fine stock, a funded auxiliary demand `|v_u(Z) - c_u|` separates `u`
   from the calibration attainer `w` (`v_w(Z) = c_w`) by `1 / (4 K_tax) - g_gap`, so
   `OracleDenseCompCalExit.runC3FundedV2` returns a measured division without a query
   (`c3AuxExit_spec`), with the extended invariant of its grants (`frag_c3Grants`).
8. *The comparable calibrated exit at `N^{-250}`* (Part 15, `runComparableCalExit_spec_250`).

## Where this departs from the prompt

* *The pool is the anchor alone, not `C ⊔ R`.* A payment from two slots is not one consecutive
  family, and the account on `C ⊔ R` would need its shortfall below `a_j / k` of `c + R` while the
  sharesClose account only has it below `a_j / k` of `s + c + R`. With the anchor alone,
  `z_a = (v_a(Y) - v_a(X)) / R_a` and the extension gives `|z_a| ≤ 1 / K_tax` in the class.
* *The funding test is `c_u ≤ t_F R_u` with `t_F = N^{-800}`*, the paper's `g ≥ t c₀`. Then
  `e_h = 160 e₀ t_F ≤ 160 N^{-1298}`, far below the range `g_E = N^{-1249} / k` that the
  witness and the multiplier `C_probe = N^4` give, and an unfunded call hands every demand at
  most `4 N^{-445}` times its reserve to the calibrated exit. The significance threshold stays
  `e_* = N^{-996}`, since the probe's contradiction of a significant chart needs it.
* *`runComparableCalExit_spec_250` is a corollary*: `runComparableCalExit_spec` already accepts
  every allowance `t₀` with `16 k² t₀ ≤ 1`; the hypothesis `N^{-400}` of the prompt was only its
  example.
* *Lemma C.3 needs neither `passed = false` nor the failed witness.* The funded anchor is a quarter
  of `u`'s account, so `u` itself is separated from the attainer `w`, in the direction of the sign
  of `v_u(Z) - c_u`. We cut the calibration host at the left end of `Z`, so that the depot holds
  `Z` followed by the rest of the host, as `runC3FundedV2` requires.
* *The exchange candidates are confined by `exCond`*, not by a subtype: a pair outside `R_T` keeps
  the saved layout and its model, so it pays like the base payment.
* *The witness may lie on any two whole special slots of the depot* other than the anchor host
  (`HostIdx`: the other layout's working slot and shell, both spares, the calibration host). The
  probe's witness uses the working slot and the spare of its layout (`probeWit_ok`).
* *The runner has its own stage after the marking* (`afterMarksX`), since the context of the
  bridge's exits (`PSmallECtx`) does not record the rebalancing certificate.

## What the module assumes

`RunHypX` adds three facts to the hypotheses of the bridge.
* The route of the call, which `route_of_master` derives from the facts of the depth recursion.
* The children's classes are linked rows (`child_link`), true by construction of the children's
  readers but not recorded in `PrelimV2Ready.Valid`.
* The compression error is the fit error alone (`fit_bErr`), as after
  `OracleDenseSmallEPay.zeroMErrStage`. Its state does not meet `PrelimV2Ready.Valid.matched_free`,
  so feeding it to the bridge remains the open step noted in `OracleDenseSmallEPay`.

The auxiliary and the calibrated exits remain callbacks (`ExitCallbacks.Valid`), and
`c3AuxExit_spec` discharges the auxiliary exit at fine stock when the auxiliary demand is the
calibration difference.
-/

namespace LeanCubic.UpperBound.OracleDenseSmallEPayExits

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

/-! ## Part 1: The rebalancing certificate of a close-shares outcome

A close-shares outcome of Section F.5 records the retained account, but not the passed boundary
shifts that produced it (`RebalOK`). We need them, since they bound the shortfall of the retained
grants by half the tolerance plus `12 θ (c^0 + R)`, which leaves room for the accounts that the
exits build. So we restate the rest of the stage with this certificate (`f5Rest_reb`). -/

section Reb

variable {n K k : ℕ}

/-- A close-shares outcome holds the retained account after a passed rebalancing (`RebalOK`),
with the anchor cut at the mark `xR`. -/
def RebLeaf (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    F5Outcome k → Prop
  | .sharesClose acct _ _ R => ∃ G' xR, RebalOK V inp d G' xR ∧
      acct = d.retAcct inp.G G' xR 0 0 0 ∧ R = d.anchor xR
  | _ => True

/-- The share stage returns close shares only with its own rebalanced grants and anchor. -/
def ShareLeaf (G : BipOpenGraph (Fin k) (Fin k)) (d : F5Data k) (G' : Fin k → CakeSlot)
    (xR : ℝ) : F5Outcome k → Prop
  | .sharesClose acct _ _ R => acct = d.retAcct G G' xR 0 0 0 ∧ R = d.anchor xR
  | _ => True

open OracleDenseNarrowPay in
lemma leaves_shareStage_acct (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (G' : Fin k → CakeSlot) (xR : ℝ) (RV : Fin k → ℝ) :
    Leaves (ShareLeaf inp.G d G' xR) (shareStage inp d (fun _ => none) G' xR RV) := by
  classical
  unfold shareStage
  refine (Leaves.triv _).bind fun fC _ => ?_
  dsimp only
  split_ifs
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact (Leaves.triv _).bind fun sv _ => .pure ⟨rfl, rfl⟩
  · exact .pure ⟨rfl, rfl⟩

lemma leaves_cropStage_reb (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (xR : ℝ) (RV : Fin k → ℝ) (u i : Fin k) (Q : CakeSlot) (w : ℝ) :
    OracleDenseNarrowPay.Leaves (RebLeaf V inp d) (cropStage inp d xR RV u i Q w) := by
  classical
  unfold cropStage
  refine (OracleDenseNarrowPay.Leaves.triv _).bind fun fQ _ =>
    (OracleDenseNarrowPay.Leaves.triv _).map fun fC _ => ?_
  split_ifs
  · unfold cropDecide
    dsimp only
    split_ifs <;> trivial
  · trivial

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k} {j₀ : ℕ}

/-- **The rest of the stage records its rebalancing.** On a valid marking, a close-shares outcome
of `f5Rest` holds the retained account of grants whose boundary shifts passed (`RebalOK`). -/
theorem f5Rest_reb (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOK V inp d a (marks a)) :
    RWTree.Spec V (RebLeaf V inp d) (16 * k + 4 * inp.activeEdges.card + 4)
      (f5Rest inp d (fun _ => none) marks) := by
  classical
  have hk := d.hk
  set act := inp.activeEdges.card
  set Bshare := k + ((k + act) + (8 * k + act + 3)) with hBshare
  set Bc4 := 2 * (k + act) + 2 * k with hBc4
  have hfinal : k + (1 + (k + (Bc4 + Bshare))) ≤ 16 * k + 4 * act + 4 := by omega
  refine RWTree.Spec.mono_budget ?_ hfinal
  unfold f5Rest
  obtain ⟨hdem, hupos, hnone⟩ := anchor_facts h hm
  set u := anchorTop d marks with hu_def
  set xR := marks u with hxR_def
  refine (readSlot_spec V inp (d.anchor xR)).bind fun fR hfR => ?_
  have hRV : ∀ a, (fun a => fR (inp.reader a)) a = inp.mval V a (d.anchor xR).toSet := hfR
  -- the share stage after a passed rebalancing
  have hshare : ∀ G', RebalOK V inp d G' xR → RWTree.Spec V (RebLeaf V inp d) Bshare
      (shareStage inp d (fun _ => none) G' xR fun a => fR (inp.reader a)) := by
    intro G' hreb
    have hs := OracleDenseNarrowPay.spec_and_leaves
      (OracleDenseF5Recut.shareStage_extra (V := V) (inp := inp) (d := d) hreb.part hdem
        (RV := fun a => fR (inp.reader a)))
      (leaves_shareStage_acct inp d G' xR fun a => fR (inp.reader a))
    refine hs.mono_post fun o ho => ?_
    obtain ⟨-, hleaf⟩ := ho
    cases o with
    | sharesClose acct held C R => exact ⟨G', xR, hreb, hleaf.1, hleaf.2⟩
    | done _ => trivial
    | smallCrops _ _ _ => trivial
  split_ifs with hex
  · obtain ⟨hdu, hRu⟩ := hupos hex
    refine (readSlotIn_spec V (inp.reader u) inp.W_slot).bind fun Wu hWu => ?_
    have hrun := spec_runFin (V := V) k
      (fun t x => x = (V (inp.reader u)).val (d.shellGrants t).toSet) (fun _ => 1)
      (fun t => readSlotIn (inp.reader u) (d.shellGrants t))
      (fun t => readSlotIn_spec V (inp.reader u) (d.shellGrants t))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrun
    refine hrun.bind fun sh hsh => ?_
    have hWpos : 0 < Wu := by rw [hWu]; exact hinp.mval_pos u
    split_ifs with hbad
    · exact RWTree.Spec.pure trivial
    · push Not at hbad
      have hF : 0 < Fm k * Wu := mul_pos (Fm_pos hk) hWpos
      have hvalR : ∀ i, (fun a => fR (inp.reader a)) i =
          (rawBank inp).normVal V i (d.anchor xR).toSet := by
        intro i; rw [rawBank_normVal]; exact hRV i
      have hRu_pos : 0 < (rawBank inp).normVal V u (d.anchor xR).toSet := by
        rw [rawBank_normVal, hRu]; exact mul_pos h.Ktax_pos hdu
      have hRu_le : (rawBank inp).normVal V u (d.anchor xR).toSet ≤ Fm k * Wu / (100 * k) := by
        rw [rawBank_normVal, hRu, hWu]; exact h.demand_fit u
      have hShell : ∀ t : Fin k, 0 < t.val →
          Fm k * Wu / (4 * k) ≤ (rawBank inp).normVal V u (d.shellGrants t).toSet := by
        intro t ht
        rw [rawBank_normVal]
        have := hbad t ht
        rw [hsh t] at this
        exact this
      have hDisj : Disjoint (d.anchor xR).toSet d.shell.toSet :=
        h.anchor_shell.mono_left (d.anchorHost.prefixAt_subset _)
      have hc4 := TK.withdrawAnchorMemo_spec d.hk (rawBank inp) V inp.G d.titleOrder d.shell
        d.shellGrants d.hPart hDisj hF hvalR hRu_pos hRu_le hShell h.c0_nonneg (θf_pos hk)
        (θf_le_third hk)
      have hbudget : 2 * (∑ l, ((inp.G.readers l).image (rawBank inp).buyerIdx).card) + 2 * k ≤
          Bc4 := by
        have := sum_image_readers_le inp (G := inp.G) subset_rfl
        change 2 * (∑ l, ((inp.G.readers l).image inp.reader).card) + 2 * k ≤ _
        omega
      refine (hc4.mono_budget hbudget).bind fun o ho => ?_
      cases o with
      | failed t Q w i =>
          obtain ⟨-, hQt, -, -, -, -, -, -, hQpos, -, -⟩ := ho
          have hQsub : Q.toSet ⊆ d.shell.toSet := hQt.trans (d.hPart.subset_shell t)
          simp only [rawBank_normVal] at hQpos
          exact ((OracleDenseNarrowPay.spec_and_leaves
            (OracleDenseF5Recut.cropStage_extra h hRV hdem hQsub hQpos)
            (leaves_cropStage_reb V inp d _ _ _ _ Q w)).mono_post fun _ h => h.2).mono_budget
            (by omega)
      | passed G' =>
          obtain ⟨hpart, -, hpair⟩ := ho
          have hreb : RebalOK V inp d G' xR := by
            refine ⟨hpart, fun a l₁ l₂ h1 h2 => ?_⟩
            have := hpair (fun _ _ => 0) a l₁ l₂ h1 h2
            simp only [rawBank_normVal] at this
            rw [abs_le] at this ⊢
            constructor <;> linarith [this.1, this.2]
          exact hshare G' hreb
  · have hx : xR = d.anchorHost.leftEnd := hnone hex
    have hreb : RebalOK V inp d d.shellGrants xR := by rw [hx]; exact rebal_empty h
    exact (hshare _ hreb).mono_budget (by omega)

end Reb

/-! ## Part 2: The account on the anchor alone

After close shares on a small held chart, the exits pay from the anchor `R` alone. So we grant the
held chart and the reserve to the depot and keep `R` as the whole held chart (`anchAcct`). Since
both are a negligible part of `R` in a funded row (Part 3), the shortfall of the new grants still
fits the tolerance `a_j / k` of `R` (`anchAcct_valid`): the rebalanced grants fall short by at most
half the tolerance of the old account and `12 θ (c^0 + R)`, the forgotten refunds cost at most the
held chart, and the new depot grants cost at most the held chart and the reserve. -/

section AnchAcct

variable {n K k : ℕ}

/-- **Moving the head of the remainder to one title** keeps a cover. -/
theorem slotCover_moveTo {W : CakeSlot} {g : Fin k → List CakeSlot} {A B : List CakeSlot}
    (l₀ : Fin k) (h : SlotCover W g (A ++ B)) :
    SlotCover W (fun l => g l ++ if l = l₀ then A else []) B := by
  have hsub : ∀ l, TK.slotListSet (if l = l₀ then A else []) ⊆ TK.slotListSet A := by
    intro l; split_ifs <;> simp
  have hA : PwDisj A := (pwDisj_append_iff.mp h.rest_pw).1
  have hB : PwDisj B := (pwDisj_append_iff.mp h.rest_pw).2.1
  have hAB : Disjoint (TK.slotListSet A) (TK.slotListSet B) := (pwDisj_append_iff.mp h.rest_pw).2.2
  have hgA : ∀ l, Disjoint (TK.slotListSet (g l)) (TK.slotListSet A) := fun l =>
    (h.grants_rest_disj l).mono_right (by rw [TK.slotListSet_append]; exact Set.subset_union_left)
  have hgB : ∀ l, Disjoint (TK.slotListSet (g l)) (TK.slotListSet B) := fun l =>
    (h.grants_rest_disj l).mono_right (by rw [TK.slotListSet_append]; exact Set.subset_union_right)
  refine ⟨?_, hB, ?_, ?_, ?_⟩
  · intro l
    refine pwDisj_append_iff.mpr ⟨h.grants_pw l, ?_, (hgA l).mono_right (hsub l)⟩
    split_ifs
    · exact hA
    · exact pwDisj_nil
  · intro l₁ l₂ hne
    simp only [TK.slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (h.grants_disj hne) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact (hgA l₁).mono_right (hsub l₂)
    · exact ((hgA l₂).mono_right (hsub l₁)).symm
    · by_cases h1 : l₁ = l₀
      · have h2 : l₂ ≠ l₀ := fun h2 => hne (h1.trans h2.symm)
        simp [h2]
      · simp [h1]
  · intro l
    rw [TK.slotListSet_append]
    exact Disjoint.union_left (hgB l) (hAB.mono_left (hsub l))
  · have hc := h.cover
    simp only [TK.slotListSet_append, Set.iUnion_union_distrib] at hc ⊢
    rw [← hc]
    have : (⋃ l, TK.slotListSet (if l = l₀ then A else [])) = TK.slotListSet A := by
      apply Set.Subset.antisymm (Set.iUnion_subset hsub)
      intro x hx
      exact Set.mem_iUnion.mpr ⟨l₀, by simpa using hx⟩
    rw [this, Set.union_assoc]

/-- The grants of the account on the anchor: the rebalanced grants, and at the depot also the held
chart and the reserve. -/
def anchGrants (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) : Fin k → List CakeSlot :=
  fun l => d.rebGrants G' xR l ++ if l = d.depot then d.retRest else []

/-- **The account on the anchor alone.** -/
def anchAcct (G : BipOpenGraph (Fin k) (Fin k)) (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) :
    EnclosedAccount k :=
  ⟨anchGrants d G' xR, [OracleDenseProp334.tailEntry (d.anchor xR)], G, d.M⟩

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k} {j₀ : ℕ}

/-- The cover of the account on the anchor. -/
lemma anchGrants_cover (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (xR : ℝ) :
    SlotCover inp.W_slot (anchGrants d G' xR) [d.anchor xR] :=
  slotCover_moveTo d.depot (h.rebalanced_cover hG' xR)

lemma anchAcct_effVal (G : BipOpenGraph (Fin k) (Fin k)) (G' : Fin k → CakeSlot) (xR : ℝ)
    (a : Fin k) : (anchAcct G d G' xR).effVal V inp a = inp.mval V a (d.anchor xR).toSet := by
  unfold EnclosedAccount.effVal anchAcct
  exact OracleDenseProp334.effVal_tail _ _

lemma anchAcct_effScore (G : BipOpenGraph (Fin k) (Fin k)) (G' : Fin k → CakeSlot) (xR : ℝ)
    (a l : Fin k) :
    (anchAcct G d G' xR).effScore V inp a l = inp.score V (anchGrants d G' xR) a l := by
  unfold EnclosedAccount.effScore anchAcct
  simp only
  rw [OracleDenseProp334.refundVal_tail, add_zero]

/-- The physical value of the held chart. -/
noncomputable def ePh (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (a : Fin k) : ℝ :=
  inp.mval V a (TK.wslotSet d.E)

/-- The score of the new grants: the rebalanced score, and at the depot the held chart and the
reserve. -/
lemma score_anchGrants (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (xR : ℝ) (a l : Fin k) :
    inp.score V (anchGrants d G' xR) a l = inp.score V (d.rebGrants G' xR) a l +
      (if l = d.depot then ePh V inp d a + inp.mval V a (optSet d.C) else 0) := by
  have hcov := h.rebalanced_cover hG' xR
  have hdisj : Disjoint (TK.slotListSet (d.rebGrants G' xR l))
      (TK.slotListSet (if l = d.depot then d.retRest else [])) := by
    have h1 := hcov.grants_rest_disj l
    refine h1.mono_right ?_
    split_ifs
    · rw [TK.slotListSet_append]; exact Set.subset_union_left
    · simp
  unfold EnclosedLevelInput.score
  unfold anchGrants
  rw [mval_append a hdisj]
  split_ifs with hl
  · have hpw : PwDisj d.retRest := (pwDisj_append_iff.mp hcov.rest_pw).1
    have hEC : Disjoint (TK.slotListSet (d.E.map TK.WeightedSlot.slot))
        (TK.slotListSet d.C.toList) := by
      unfold F5Data.retRest at hpw
      exact (pwDisj_append_iff.mp hpw).2.2
    have : inp.mval V a (TK.slotListSet d.retRest) = ePh V inp d a + inp.mval V a (optSet d.C) := by
      unfold F5Data.retRest ePh optSet TK.wslotSet
      exact mval_append a hEC
    rw [this]; ring
  · simp [EnclosedLevelInput.mval]

/-- **The account on the anchor is valid** when the held chart, its effective value and the
reserve leave room in half the tolerance of the anchor. -/
theorem anchAcct_valid (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {G' : Fin k → CakeSlot} {xR : ℝ}
    (hreb : RebalOK V inp d G' xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet)
    (hroom : ∀ a, a_tol TK.A_trial k inp.j / k / 2 *
        (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C)) +
        24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) +
        2 * ePh V inp d a + inp.mval V a (optSet d.C) ≤
      a_tol TK.A_trial k inp.j / k / 2 * inp.mval V a (d.anchor xR).toSet) :
    (anchAcct inp.G d G' xR).Valid V inp := by
  have hk := d.hk
  have hcov := anchGrants_cover h hreb.part xR
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, h.match_ret, ?_, ?_⟩
  · show SlotCover inp.W_slot (anchGrants d G' xR)
      ([OracleDenseProp334.tailEntry (d.anchor xR)].map TK.WeightedSlot.slot)
    simpa [OracleDenseProp334.tailEntry] using hcov
  · intro e he l
    simp only [anchAcct, List.mem_singleton] at he
    subst he; simp [OracleDenseProp334.tailEntry]
  · intro e he
    simp only [anchAcct, List.mem_singleton] at he
    subst he
    rw [OracleDenseProp334.tailEntry_residual]
    exact floor_le_one hk
  · intro e he
    simp only [anchAcct, List.mem_singleton] at he
    subst he; simp [OracleDenseProp334.tailEntry]
  · rw [show anchAcct inp.G d G' xR = ⟨anchGrants d G' xR,
      [OracleDenseProp334.tailEntry (d.anchor xR)], inp.G, d.M⟩ from rfl,
      OracleDenseProp334.refundTitles_tail]
    simp
  · intro a b hab hnot; exact absurd hab hnot
  · -- the shortfall
    intro a
    have hM := h.match_ret a
    have hpwE : (d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
      have := h.cover.rest_pw
      unfold F5Data.retRest at this
      exact (pwDisj_append_iff.mp this).1
    have hrefle : ∀ l, TK.wslotRefundVal (V (inp.reader a)) d.E l ≤ ePh V inp d a :=
      fun l => held_refundVal_le h.held hk (V (inp.reader a)) hpwE l
    have hrefnn : ∀ l, 0 ≤ TK.wslotRefundVal (V (inp.reader a)) d.E l :=
      fun l => held_refundVal_nonneg h.held (V (inp.reader a)) l
    have hE0 : 0 ≤ ePh V inp d a := mval_nonneg a _
    have hc0 : 0 ≤ inp.mval V a (optSet d.C) := mval_nonneg a _
    have hR0 : 0 ≤ inp.mval V a (d.anchor xR).toSet := mval_nonneg a _
    have hne : (inp.G.neighbors a).Nonempty := ⟨d.M a, inp.G.mem_neighbors.mpr hM⟩
    have hbound : inp.G.rowShortfall ((anchAcct inp.G d G' xR).effScore V inp) d.M a ≤
        inp.G.rowShortfall (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M a +
          12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) +
          2 * ePh V inp d a + inp.mval V a (optSet d.C) := by
      conv_lhs => unfold BipOpenGraph.rowShortfall
      rw [dite_eq_left hne]
      refine Finset.sup'_le hne _ fun l hl => ?_
      have hl' := inp.G.mem_neighbors.mp hl
      have hsc : ∀ l', (anchAcct inp.G d G' xR).effScore V inp a l' =
          effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E a l' -
            TK.wslotRefundVal (V (inp.reader a)) d.E l' -
            anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchor xR).toSet d.shellGrants
              G' a l' +
            (if l' = d.depot then ePh V inp d a + inp.mval V a (optSet d.C) else 0) := by
        intro l'
        rw [anchAcct_effScore, score_anchGrants h hreb.part xR a l',
          show d.rebGrants G' xR = d.retGrants G' [d.anchorHost.suffixAt xR] from rfl,
          h.score_rebalanced hreb.part xR a l']
        unfold effScoreOf F5Data.anchor
        ring
      rw [hsc, hsc]
      have h1 := inp.G.sub_le_rowShortfall
        (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M hl'
      have h2 := (abs_le.mp (hreb.pair a l (d.M a) hl' hM)).1
      have h3 := hrefle (d.M a)
      have h4 := hrefnn l
      have h5 : (if l = d.depot then ePh V inp d a + inp.mval V a (optSet d.C) else 0) ≤
          ePh V inp d a + inp.mval V a (optSet d.C) := by split_ifs <;> linarith
      have h6 : 0 ≤ (if d.M a = d.depot then ePh V inp d a + inp.mval V a (optSet d.C) else 0) := by
        split_ifs <;> linarith
      linarith
    refine hbound.trans ?_
    rw [anchAcct_effVal]
    have hshort := h.short_ret a
    have hθ := θ_le_atol hk (le_trans (le_max_left _ _) hinp.K_cutoff) hinp.K_lt hdense
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hc0le := h.c0_le a
    have hRd := hRdem a
    have hs0 := h.held.effVal_nonneg hk (V (inp.reader a))
    set α := a_tol TK.A_trial k inp.j with hα
    have hα0 : 0 ≤ α / k / 2 := by have := a_tol_nonneg hk TK.A_trial inp.j; positivity
    have hθ0 : 0 ≤ θf k := (θf_pos hk).le
    have e1 : 12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) ≤
        24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
      nlinarith
    have e2 : α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        d.Ktax * d.demand a) ≤ α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E +
          inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    have e3 := hroom a
    have hsplit : α / k * inp.mval V a (d.anchor xR).toSet =
        α / k / 2 * inp.mval V a (d.anchor xR).toSet +
          α / k / 2 * inp.mval V a (d.anchor xR).toSet := by ring
    rw [hsplit]
    nlinarith

end AnchAcct

/-! ## Part 3: The arithmetic of a funded attainer

Section F.5 calls the attaining signal *funded* when `g ≥ t c₀`, i.e. when the anchor of the
attaining row `u` holds at least `1 / t_F` times its reserve, `c_u ≤ t_F R_u` with
`t_F = N^{-800}`. In a funded row the anchor is at least half of the account, so the agreeing
shares give every row an anchor of at least a quarter of its account, a reserve of at most
`8 t_F` times its anchor, and a held chart of at most `4 e_*` times its anchor
(`funded_row`). This is the room that the account on the anchor needs (`anchRoom_of`). When the
signal is not funded, every row's demand is at most `4 / t_F` times its reserve, over `K_tax`
(`unfunded_row`). -/

section Funded

variable {k : ℕ}

/-- The funding ratio `t_F = N^{-800}`: a signal is funded when `c_u ≤ t_F R_u`. -/
noncomputable def tFund (k : ℕ) : ℝ := ypow k 800

/-- The significance threshold `e_* = N^{-996}` of a held chart. -/
noncomputable def eStarX (k : ℕ) : ℝ := ypow k 996

lemma tFund_pos (hk : 1 ≤ k) : 0 < tFund k := ypow_pos hk 800
lemma eStarX_pos (hk : 1 ≤ k) : 0 < eStarX k := ypow_pos hk 996

lemma tFund_le (hk : 1 ≤ k) : tFund k ≤ 1 / 1000 :=
  (ypow_anti hk (by norm_num : 1 ≤ 800)).trans (ypow_one_le hk)

lemma eStarX_le (hk : 1 ≤ k) : eStarX k ≤ 1 / 1000 :=
  (ypow_anti hk (by norm_num : 1 ≤ 996)).trans (ypow_one_le hk)

lemma gGap_le_tFund (hk : 1 ≤ k) : gGap k ≤ tFund k / 8 := by
  have e : ypow k 19000 = ypow k 800 * ypow k 18200 := ypow_add' k (by norm_num)
  have h1 : ypow k 18200 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp := (ypow_pos hk 800).le
  unfold gGap tFund; rw [e]; nlinarith

/-- **A row of a funded call.** If the attaining row `u` has `c_u ≤ t R_u`, every held chart is at
most `e` of its account, and the shares agree within `g ≤ t / 8`, then every row `a` has
`U_a ≤ 4 R_a`, `c_a ≤ 8 t R_a` and `s_a ≤ 4 e R_a`. -/
lemma funded_row {e t g sa ca Ra Ua su cu Ru Uu : ℝ} (he : e ≤ 1 / 8) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 8) (hg : g ≤ t / 8) (hUa : 0 < Ua) (hUu : 0 < Uu)
    (hUueq : Uu = su + cu + Ru) (hsa0 : 0 ≤ sa) (hsu0 : 0 ≤ su)
    (hcu0 : 0 ≤ cu) (hsa : sa ≤ e * Ua) (hsu : su ≤ e * Uu)
    (hR : |Ra / Ua - Ru / Uu| < g) (hc : |ca / Ua - cu / Uu| < g) (hfund : cu ≤ t * Ru) :
    Ua ≤ 4 * Ra ∧ ca ≤ 8 * t * Ra ∧ sa ≤ 4 * e * Ra := by
  have hRu : 7 / 9 * Uu ≤ Ru := by nlinarith
  have h1 : 7 / 9 ≤ Ru / Uu := by rw [le_div_iff₀ hUu]; linarith
  have h2 := (abs_lt.mp hR).1
  have h3 : 1 / 4 ≤ Ra / Ua := by linarith
  have hRa : Ua ≤ 4 * Ra := by rw [le_div_iff₀ hUa] at h3; linarith
  have h4 : cu / Uu ≤ t := by
    rw [div_le_iff₀ hUu]
    have : Ru ≤ Uu := by nlinarith
    nlinarith
  have h5 := (abs_lt.mp hc).2
  have h6 : ca / Ua ≤ 2 * t := by linarith
  have hca : ca ≤ 2 * t * Ua := by rwa [div_le_iff₀ hUa] at h6
  refine ⟨hRa, by nlinarith, by nlinarith⟩

/-- **A row of an unfunded call.** If the attaining row `u` has `t R_u < c_u`, every held chart is
at most `e ≤ 1/8` of its account, and the shares agree within `g ≤ t / 8`, then every row has
`R_a ≤ (4 / t) c_a`. -/
lemma unfunded_row {e t g ca Ra Ua su cu Ru Uu : ℝ} (he : e ≤ 1 / 8) (ht0 : 0 < t)
    (ht : t ≤ 1 / 8) (hg : g ≤ t / 8) (hUa : 0 < Ua) (hUu : 0 < Uu)
    (hUueq : Uu = su + cu + Ru) (hRu0 : 0 ≤ Ru) (hsu : su ≤ e * Uu)
    (hR : |Ra / Ua - Ru / Uu| < g) (hc : |ca / Ua - cu / Uu| < g) (hunf : t * Ru < cu) :
    t * Ra ≤ 4 * ca := by
  -- the reserve is a share of at least `t / 2` of `u`'s account
  have hcu : t / 2 * Uu ≤ cu := by
    have hcu0 : 0 ≤ cu := le_trans (mul_nonneg ht0.le hRu0) hunf.le
    have h0 : t * Uu ≤ t * (e * Uu) + t * cu + t * Ru := by
      have : Uu ≤ e * Uu + cu + Ru := by linarith
      nlinarith
    have h1 : t * (e * Uu) ≤ t * (1 / 8 * Uu) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ht0.le
    have h2 : t * cu ≤ 1 / 8 * cu := mul_le_mul_of_nonneg_right ht hcu0
    nlinarith
  have h1 : t / 2 ≤ cu / Uu := by rw [le_div_iff₀ hUu]; linarith
  have h2 := (abs_lt.mp hc).1
  have h3 : t / 4 ≤ ca / Ua := by linarith
  have h4 := (abs_lt.mp hR).2
  have h5 : t * (Ru / Uu) ≤ cu / Uu := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hUu]; linarith
  have h6 : t * (Ra / Ua) ≤ 4 * (ca / Ua) := by nlinarith
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hUa] at h6
  exact h6

/-- **Room for the account on the anchor.** With `s_a ≤ 4 e_* R_a`, `c_a ≤ 8 t_F R_a` and a
physical held chart `E_a ≤ N^{84} s_a`, the shortfall terms of `anchAcct_valid` fit half the
tolerance of the anchor. -/
lemma anchRoom_of (hk : 1 ≤ k) {α s c E R : ℝ} (hα : ypow k 22 ≤ α) (hα1 : α ≤ 1)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hR0 : 0 ≤ R)
    (hs : s ≤ 4 * eStarX k * R) (hc : c ≤ 8 * tFund k * R) (hE : ypow k 84 * E ≤ s) :
    α / 2 * (s + c) + 24 * θf k * (c + R) + 2 * E + c ≤ α / 2 * R := by
  unfold eStarX tFund at *
  unfold θf
  have e1 : ypow k 83 = ypow k 22 * ypow k 61 := ypow_add' k (by norm_num)
  have e2 : ypow k 800 = ypow k 22 * ypow k 778 := ypow_add' k (by norm_num)
  have e3 : ypow k 996 = ypow k 84 * (ypow k 22 * ypow k 890) := by
    rw [← ypow_add' k (rfl : 22 + 890 = 912), ← ypow_add' k (by norm_num : 84 + 912 = 996)]
  have h61 : ypow k 61 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h778 : ypow k 778 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h890 : ypow k 890 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h22 := ypow_pos hk 22
  have h84 := ypow_pos hk 84
  have h61p := (ypow_pos hk 61).le
  have h778p := (ypow_pos hk 778).le
  have h890p := (ypow_pos hk 890).le
  have h22le := ypow_le_one hk 22
  have h84le := ypow_le_one hk 84
  rw [e1]
  rw [e2] at hc
  rw [e3] at hs
  generalize ypow k 22 = y at *
  generalize ypow k 61 = p at *
  generalize ypow k 778 = q at *
  generalize ypow k 890 = r at *
  generalize ypow k 84 = f at *
  -- `E ≤ 4 y r R`
  have hyR : 0 ≤ y * R := mul_nonneg h22.le hR0
  have hE' : E ≤ 4 * (y * r) * R := by
    have h1 : s ≤ 4 * (y * r) * R := by
      have : f * (y * r) ≤ 1 * (y * r) := mul_le_mul_of_nonneg_right h84le (by positivity)
      nlinarith
    have : f * E ≤ f * (4 * (y * r) * R) := by nlinarith
    exact le_of_mul_le_mul_left this h84
  have hc' : c ≤ y * R / 125 := by
    have : q * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h778 hyR
    nlinarith
  have hs' : s ≤ y * R / 125 := by
    have h1 : f * (y * r) ≤ 1 * (y * r) := mul_le_mul_of_nonneg_right h84le (by positivity)
    have h2 : r * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h890 hyR
    have h3 : f * (y * r) * R ≤ y * r * R := by nlinarith
    nlinarith
  have hE'' : E ≤ y * R / 250 := by
    have h2 : r * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h890 hyR
    nlinarith
  have hθ : 24 * (y * p) * (c + R) ≤ y * R / 20 := by
    have h1 : c + R ≤ 2 * R := by nlinarith
    have h2 : p * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h61 hyR
    have h3 : 24 * (y * p) * (c + R) ≤ 24 * (y * p) * (2 * R) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hsc : α / 2 * (s + c) ≤ y * R / 125 := by
    have h1 : s + c ≤ 2 * (y * R / 125) := by linarith
    have h2 : α / 2 * (s + c) ≤ 1 / 2 * (s + c) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hαR : y / 2 * R ≤ α / 2 * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  nlinarith

end Funded

/-! ## Part 4: The extended invariant of the grants of an exit

Every exit pays from the anchor alone, in the stock's order, on top of grants that decompose like
those of the retained account. So the payment is a second consecutive family besides the shell
grants, which adds at most one run per joint block (`frag_of_decomp_pay_b`). The grants of the
account on the anchor are the rebalanced grants with the held chart and the reserve at the depot
(`frag_anchGrants`). -/

section Frag

open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- The runs of a payment family in the stock's order: one per joint block. -/
lemma blockRuns_payFam {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (hcg : ContigBlk (blk ∘ (stockOrder k).symm)) {pay : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay) :
    blockRuns blk pay ≤ (Finset.univ.image blk).card := by
  classical
  obtain ⟨X, F, hF, hset, -⟩ := hpay
  have hc : blockRuns blk pay = blockRuns blk (famGrants F (stockOrder k) ∅) := by
    refine blockRuns_congr blk fun b => ?_
    ext x
    simp only [mem_grantUnion, hset, famGrants, Finset.notMem_empty, ↓reduceIte,
      TK.slotListSet_singleton]
  rw [hc]
  have := blockRuns_famGrants_le hF blk (stockOrder k) hcg ∅
  simpa using this

/-- **The extended invariant from a decomposition, with a payment.** As `frag_of_decomp_b`, for
grants `g` followed by a payment `pay` that is one consecutive family in the stock's order. -/
theorem frag_of_decomp_pay_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    (hshrink : ∀ t ∈ steps a, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ steps a, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out)
    (hpost : RecutPost V (st.layout a).child.G (st.layout a).child.reader blk
      (listGrants (steps a)) (recut a))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcg : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW fun l => g l ++ pay l)
    (hg : ∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => g l ++ pay l := by
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hc.ready
  have hrec := hc.record a
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  have hst := hc.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.lay Fs Eh l ++ X l with hpl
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
    (hr.base_raw hk) hFs hcg Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hrunsP := blockRuns_payFam blk hk hcg hpay
  have hrunsU : blockRuns blk (fun l => pl l ++ pay l) ≤ blockRuns blk pl + blockRuns blk pay :=
    blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) hpwpl' hpwpay hdpp
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hpaylen : ∀ l, (pay l).length ≤ 2 := by
    obtain ⟨-, -, -, -, hl⟩ := hpay
    intro l
    have := hl l
    split_ifs at this <;> omega
  rw [hsteps] at hrec hshrink hstepFrag hpost
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 hco hrec hshrink blk hstepFrag hpost pl pay hpw'
    (fun l => (X l).length) (fun l => by
      have h1 := hlen l
      have h2 := hpaylen l
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 4 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 4 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact OracleDenseF5Recut.frag2_perm hfrag hperm

end Frag

section FragAnch

open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The held chart and the reserve of the retained layout are at most `divSlotCap (j+1) + 4`
slots. -/
lemma retRest_len (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} :
    (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).retRest.length ≤
      divSlotCap K (inp.j + 1) + 4 := by
  have h1 := hh.ctx.recHeld_len hh.children.Elen dst
  unfold F5Data.retRest
  rw [List.length_append, List.length_map]
  have : (layReserve r.st dst).toList.length ≤ 1 := by cases layReserve r.st dst <;> simp
  show (recHeld (steps dst)).length + (layReserve r.st dst).toList.length ≤ _
  omega

/-- **The grants of the account on the anchor, with a payment in the stock's order, satisfy the
extended invariant.** -/
theorem frag_anchGrants_pay (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l =>
      anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l =>
      anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++ pay l := by
  classical
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR
  have hX := OracleDenseF5Recut.sum_Xret_le hr dst Fs suf
  have hlenR : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := retRest_len hh
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  refine frag_of_decomp_pay_b (Fs := Fs) hc dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (OracleDenseF5Recut.rebal_part hr hpart) ∅ (by simp)
    (fun l => Xret inp r dst Fs suf l ++ (if l = depot₀ inp then d.retRest else [])) ?_ hpay hpw
    (fun l => ?_)
  · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then d.retRest else []).length = d.retRest.length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e]
    omega
  · have h := OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
    unfold anchGrants
    rw [OracleDenseF5Recut.mkF5Data_depot hk]
    refine (h.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- **The grants of the account on the anchor satisfy the extended invariant.** -/
theorem frag_anchGrants (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    (hpw : GrantsPW (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) := by
  have h0 := OracleDenseFinePrelim.payFam_nil hk
  have hpw' : GrantsPW fun l =>
      anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++
        (fun _ : Fin k => ([] : List CakeSlot)) l := by simpa using hpw
  have := frag_anchGrants_pay hh hpart h0 hpw'
  simpa using this

end FragAnch

/-! ## Part 5: Paying a certified batch from the anchor

The exits of Lemma D.1 and of Lemma C.3 pay on the grants of an account whose held chart is the
anchor alone. `payOnAnchor` reads the table of the grants, the anchor in every row and in the
reference row, and pays a plan certified on the recorded table, in the stock's order
(`OracleDenseNarrowPay.payLayoutNarrow`). When some plan is certified on the true table, every
outcome is verified, has the shape of a one-slot payment, and holds at most three slots
(`payOnAnchor_spec`). -/

section PayOnAnchor

open LeanCubic.UpperBound.OracleDenseProp334 (LPlan LCert PayLayout readHold readBank readCost
  gTable ScOK tailEntry readHold_spec readBank_spec)
open LeanCubic.UpperBound.OracleDenseFinePrelim (NarrowShape)

variable {n K k : ℕ}

open Classical in
/-- **Pay a certified batch from the anchor `R`**, on the grants of the account `acct`. -/
noncomputable def payOnAnchor (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (R : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (readHold inp acct.grants).bind fun T =>
  (readBank inp [R]).bind fun bank =>
  (readSlotIn (inp.reader inp.r_ref) R).bind fun rr =>
    if hpl : ∃ pl : LPlan k, LCert inp bank pl ∧ pl.sc = T then
      OracleDenseNarrowPay.payLayoutNarrow inp ⟨hk, acct, acct.grants, R, [], bank, rr⟩
        { Classical.choose hpl with titleEquiv := (stockOrder k).symm }
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- Queries of `payOnAnchor`. -/
noncomputable def payOnAnchorCost (inp : EnclosedLevelInput n K k) (acct : EnclosedAccount k) : ℕ :=
  readCost inp acct.grants + (1 * k + (1 + (6 * k + inp.activeEdges.card + 6)))

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Paying from the anchor.** If the account is valid, holds exactly the anchor, every row values
the anchor positively, and some plan is certified on the true table, then every outcome is
verified, has the shape of a one-slot payment in the stock's order on the account's grants, and
holds at most three slots if it is an account. -/
theorem payOnAnchor_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k) {acct : EnclosedAccount k}
    {R : CakeSlot} (hacct : acct.Valid V inp) (hE : acct.E = [tailEntry R])
    (hpos : ∀ a, 0 < inp.mval V a R.toSet)
    (hcomp : ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a R.toSet) pl ∧
      pl.sc = gTable V inp acct.grants) :
    RWTree.Spec V (fun out => out.Sem C_w V inp ∧
        NarrowShape hk (stockOrder k) acct.grants acct.grants out ∧
        ∀ acct' kind, out = .earlyDivision acct' kind → acct'.E.length ≤ 3)
      (payOnAnchorCost inp acct) (payOnAnchor inp hk acct R) := by
  classical
  have hcov : SlotCover inp.W_slot acct.grants [R] := by
    have := hacct.cover; rw [hE] at this; simpa [tailEntry] using this
  unfold payOnAnchor payOnAnchorCost
  refine (readHold_spec V inp (fun t => hcov.grants_pw t)).bind fun T hT => ?_
  refine (readBank_spec V inp (pwDisj_singleton R)).bind fun bank hbank => ?_
  refine (readSlotIn_spec V _ R).bind fun rr hrr => ?_
  have hbank' : bank = fun a => inp.mval V a R.toSet := by
    funext a; rw [hbank a, TK.slotListSet_singleton]
  subst hT hbank'
  have hpl : ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a R.toSet) pl ∧
      pl.sc = gTable V inp acct.grants := hcomp
  rw [dite_eq_left hpl]
  set pl := Classical.choose hpl with hpl_def
  obtain ⟨hcert, hsc⟩ := Classical.choose_spec hpl
  set L : PayLayout k := ⟨hk, acct, acct.grants, R, [], fun a => inp.mval V a R.toSet, rr⟩
  have hL : L.Valid V inp := by
    refine ⟨hacct, fun a => ?_, pwDisj_singleton R, ?_, hcov, fun a => ?_, hrr, ?_⟩
    · unfold EnclosedAccount.effVal; rw [hE, OracleDenseProp334.effVal_tail]; exact hpos a
    · show TK.slotListSet [R] = TK.wslotSet acct.E
      rw [hE]; simp [TK.wslotSet, tailEntry]
    · show inp.mval V a R.toSet = inp.mval V a (TK.slotListSet [R])
      rw [TK.slotListSet_singleton]
    · show ypow k 40 * inp.mval V inp.r_ref R.toSet ≤ rr
      rw [hrr]
      have h1 := ypow_le_one hk 40
      have h2 : 0 ≤ inp.mval V inp.r_ref R.toSet := (hpos _).le
      show ypow k 40 * inp.mval V inp.r_ref R.toSet ≤ (V (inp.reader inp.r_ref)).val R.toSet
      change ypow k 40 * inp.mval V inp.r_ref R.toSet ≤ inp.mval V inp.r_ref R.toSet
      nlinarith
  have hsc' : ScOK V inp L { pl with titleEquiv := (stockOrder k).symm } := by
    intro a b hab
    show pl.sc a b = inp.score V acct.grants a b
    rw [hsc]; unfold gTable; rw [ite_eq_left hab]
  have hcert' := OracleDenseFinePrelim.lcert_order hcert (stockOrder k).symm
  have hspec := OracleDenseNarrowPay.payLayoutNarrow_spec C_w hCw hinp hdense hL hsc' hcert'
    (by show 0 + 2 ≤ 100 * k + 10; omega)
  have hleaves := OracleDenseFinePrelim.leaves_payLayoutNarrow_one inp L rfl
    { pl with titleEquiv := (stockOrder k).symm }
  have hcomb := OracleDenseNarrowPay.spec_and_leaves hspec hleaves
  refine (hcomb.mono_post ?_).mono_budget ?_
  · intro out ho
    obtain ⟨⟨hsem, hfrag⟩, hshape⟩ := ho
    refine ⟨hsem, by simpa using hshape, fun acct' kind hout => ?_⟩
    subst hout
    have h1 := hfrag.1
    have hE1 : L.acct.E.length = 1 := by show acct.E.length = 1; rw [hE]; rfl
    rw [hE1] at h1
    simpa using h1
  · unfold OracleDenseNarrowPay.payCostNarrow OracleDenseProp334.payCost
    have h0 : L.others.length = 0 := rfl
    rw [h0]
    omega

end PayOnAnchor

/-! ## Part 6: The private-price plan of Lemma D.1 on the anchor

On the heavy private incidences of a class `c`, each new grant has one value throughout the class,
and the class reads the anchor in one measure. So the table in units of the anchor is the
normalized entrance table scaled by `σ_c(W) / R_c`, plus title offsets, and the entrance fit of
`c` gives a batch of reciprocal-degree weight above `1/8` with forcing loss
`b σ_c(W) / R_c` (`OptimalPrivateFit.exists_payable_subset`). Its deletion is charged by
`PhaseLeafEvent.privatePrice`, and the account's shortfall `a_j / k` makes the minimum subsidies
cheap, so the batch is a certified plan (`fitPlan_exists`). -/

section FitPlan

open LeanCubic.UpperBound.OracleDenseProp334 (LPlan LCert gTable tailEntry lplan_exists)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `8 k² (a_j / k) ≤ 1`. -/
lemma atol_aff (hinp : inp.Valid j₀ V) : 8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) ≤ 1 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := OracleDensePayPlan.a_tol_le hk inp.j
  have e : 8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) = 8 * ((k : ℝ) * a_tol TK.A_trial k inp.j) := by
    field_simp
  rw [e]; linarith

/-- The shortfall of an account held on the anchor alone, in units of the anchor. -/
lemma anchor_short {acct : EnclosedAccount k} {R : CakeSlot}
    (hacct : acct.Valid V inp) (hE : acct.E = [tailEntry R]) (hG : acct.G_div = inp.G)
    (hpos : ∀ a, 0 < inp.mval V a R.toSet) (a : Fin k) :
    inp.G.rowShortfall (fun a l => gTable V inp acct.grants a l / inp.mval V a R.toSet)
      acct.M_acct a ≤ a_tol TK.A_trial k inp.j / k := by
  have hM : inp.G.IsPerfectMatching acct.M_acct := by
    have := hacct.matching; rw [hG] at this; exact this
  have h1 := OracleDensePayPlan.rowShortfall_div_le inp.G (gTable V inp acct.grants)
    (fun a => inp.mval V a R.toSet) acct.M_acct (hpos a) (hM a)
  have h2 : inp.G.rowShortfall (gTable V inp acct.grants) acct.M_acct a =
      acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a := by
    rw [hG]
    refine OracleDensePlacements.rowShortfall_congr (fun a' t ht => ?_) hM a
    unfold gTable EnclosedAccount.effScore
    rw [ite_eq_left ht, hE, OracleDenseProp334.refundVal_tail, add_zero]
  have h3 := hacct.shortfall a
  have hU : acct.effVal V inp a = inp.mval V a R.toSet := by
    unfold EnclosedAccount.effVal; rw [hE, OracleDenseProp334.effVal_tail]; rfl
  rw [hU] at h3
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (hpos a)]
  exact h3

/-- **The private-price plan from the entrance fit, on the anchor.** If the account holds the
anchor alone, and the fit error of class `c` in units of the anchor is at least `k N^{-2000}`, a
plan deleting a heavy private batch of the class is certified on the true table. -/
theorem fitPlan_exists (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {acct : EnclosedAccount k} {R : CakeSlot} (hacct : acct.Valid V inp)
    (hE : acct.E = [tailEntry R]) (hG : acct.G_div = inp.G) (hpos : ∀ a, 0 < inp.mval V a R.toSet)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (c : Fin inp.numCls)
    (hb : (k : ℝ) * ypow k 2000 ≤ sv (inp.clsRep c) / inp.mval V (inp.clsRep c) R.toSet *
      (OracleDenseStockPrelim.fitC inp sv c).b) :
    ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a R.toSet) pl ∧
      pl.sc = gTable V inp acct.grants := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set T : Fin k → Fin k → ℝ := fun a l => gTable V inp acct.grants a l / inp.mval V a R.toSet
    with hT
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp T
  set M := OracleDensePrelim.optMatch inp T
  have hsupp : inp.G.IsSupportingSubsidy T M (inp.G.minSubsidy T M) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne T hMmem hopt
  set r := inp.clsRep c
  have hsr : 0 < sv r := by rw [hsv]; exact hinp.mval_pos r
  set lam := sv r / inp.mval V r R.toSet with hlam
  have hlam_pos : 0 < lam := div_pos hsr (hpos r)
  set fit := OracleDenseStockPrelim.fitC inp sv c
  set fit' := chooseOptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp c)
    (OracleDensePrelim.dLev inp) (fun i l => lam * OracleDensePrelim.normTable inp sv i l)
  have hb' : fit'.b = lam * fit.b := OracleDensePayPlan.optimalPrivateFit_b_smul fit hlam_pos fit'
  have hbpos : 0 < fit'.b := by
    rw [hb']; exact lt_of_lt_of_le (mul_pos hk0 (ypow_pos hk 2000)) hb
  set cf : Fin k → ℝ := fun l => inp.mval V r (TK.slotListSet (acct.grants l)) /
    inp.mval V r R.toSet with hcf
  have hshift : ∀ e ∈ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp c)
      (OracleDensePrelim.dLev inp),
      T e.1 e.2 = lam * OracleDensePrelim.normTable inp sv e.1 e.2 + 0 + cf e.2 := by
    intro e he
    have hmem := BipOpenGraph.mem_heavyPrivateEdges.mp he
    have hcls : inp.cls e.1 = c := by simpa [OracleDenseStockPrelim.clsSet] using hmem.2.1
    have hbk : inp.mval V e.1 R.toSet = inp.mval V r R.toSet :=
      OracleDensePayPlan.mval_cls hinp hcls _
    have hsve : sv e.1 = sv r := by rw [hsv, hsv]; exact OracleDensePayPlan.mval_cls hinp hcls _
    have hgr : inp.mval V e.1 (TK.slotListSet (acct.grants e.2)) =
        inp.mval V r (TK.slotListSet (acct.grants e.2)) := OracleDensePayPlan.mval_cls hinp hcls _
    have hedge : (e.1, e.2) ∈ inp.G.edges := hmem.1
    have hsv0 : sv r ≠ 0 := hsr.ne'
    have hR0 : inp.mval V r R.toSet ≠ 0 := (hpos r).ne'
    simp only [hT, hcf, gTable, ite_eq_left hedge, EnclosedLevelInput.score,
      OracleDensePrelim.normTable, hbk, hgr, hlam, hsve]
    field_simp
    ring
  obtain ⟨B, hBsub, -, hwt, -, hloss, -⟩ := fit'.exists_payable_subset (A_true := T)
    (r := fun _ => (0 : ℝ)) (c := cf) hbpos (fun e he => hshift e he) hMmem hsupp
  have hBH : B ⊆ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp c)
      (OracleDensePrelim.dLev inp) :=
    hBsub.trans (fit'.payableEdges_subset _ _ _)
  have hBG : B ⊆ inp.G.edges := fun e he => (BipOpenGraph.mem_heavyPrivateEdges.mp (hBH he)).1
  have hBne : B.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  have hcut : levelCutoff K inp.j = OracleDensePrelim.dLev inp := by
    unfold levelCutoff OracleDensePrelim.dLev
    simp [hdense]
  have hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      ⟨inp.G.edges \ B⟩ inp.j := by
    refine OracleDenseStockPrelim.privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hBG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt.le
    rw [hcut]
    exact (BipOpenGraph.mem_heavyPrivateEdges.mp (hBH he)).2.2.2
  have hM₀ : inp.G.IsPerfectMatching acct.M_acct := by
    have := hacct.matching; rw [hG] at this; exact this
  have ht0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp (sc := gTable V inp acct.grants)
    (bk := fun a => inp.mval V a R.toSet) hBG hBne (η := fit'.b) (by rw [hb']; exact hb)
    (fun i l hil => hloss (i, l) hil) hM₀ ht0 (atol_aff hinp)
    (fun a => anchor_short hacct hE hG hpos a) (Or.inl ⟨inp.j, le_rfl, hev⟩)
  exact ⟨pl, hcert, hsc⟩

end FitPlan

/-! ## Part 7: The signed exchange of Proposition 3.3.4, restricted to one retained component

`OracleDenseProp334.exchange_pays` asks the arms' signed difference `z` to be small in every row,
and every host to be interchangeable with every backup in every row. The witness of Section F.5
controls `z` only in the selected class, and the stock controls the backups only in the readers
of their titles and of the depot (`hHomeBackupBound`). Both suffice once the exchanges are
confined to pairs of titles of the retained component `(R_B, R_T)`: an exchange at titles `j, h`
changes only the incidences at `j`, `h` and the depot, whose readers are the readers of the
three titles, and the readers of a title of `R_T` lie in `R_B`. So the placement
`exchPlacementR` treats every other pair like the saved layout, and `exchange_pays_rd` proves
that it pays with these restricted hypotheses. -/

section ExchangeR

open LeanCubic.UpperBound.OracleDenseProp334

variable {k : ℕ}

open Classical in
/-- The exchanges confined to distinct titles of `R_T`. -/
noncomputable def exCond (R_T : Finset (Fin k)) (jh : Fin k × Fin k) : Prop :=
  jh.1 ∈ R_T ∧ jh.2 ∈ R_T ∧ jh.1 ≠ jh.2

open Classical in
/-- Owners of the restricted candidates: an exchange at a pair of distinct titles of `R_T`, the
saved layout otherwise. -/
noncomputable def exOwnR (Hs : OracleLastStep2.ExchangeHosts k) (R_T : Finset (Fin k)) :
    Option (Fin k × Fin k) → Fin k ⊕ Fin 4 → Fin k
  | none => Hs.own₀
  | some jh => if exCond R_T jh then Hs.own₁ jh.1 jh.2 else Hs.own₀

open Classical in
/-- The signed shift of a restricted candidate. -/
noncomputable def exShiftR (R_T : Finset (Fin k)) (z : Fin k → ℝ) :
    Option (Fin k × Fin k) → Fin k → Fin k → ℝ
  | none => fun _ _ => 0
  | some jh => if exCond R_T jh then exShift z (some jh) else fun _ _ => 0

open Classical in
/-- **The exchange placement confined to `R_T`.** -/
noncomputable def exchPlacementR (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (R_T : Finset (Fin k))
    (η lam : ℝ) : Placement k 2 (Fin k ⊕ Fin 4) (Option (Fin k × Fin k)) where
  hk := hk
  acct := acct
  run := run
  others := others
  base := Hs.base
  piece := Hs.piece
  own := exOwnR Hs R_T
  c₀ := none
  probes := ![Hs.X, Hs.Y]
  thr := fun c => match c with
    | none => η
    | some jh => if exCond R_T jh then lam else η
  mdl := fun T₀ bank pv c a t =>
    T₀ a t / bank a + exShiftR R_T (fun a => (pv 1 a - pv 0 a) / bank a) c a t

lemma abs_exShiftR_le (R_T : Finset (Fin k)) (z : Fin k → ℝ) (c : Option (Fin k × Fin k))
    (a t : Fin k) : |exShiftR R_T z c a t| ≤ |z a| := by
  classical
  rcases c with _ | jh
  · simp [exShiftR]
  · show |(if exCond R_T jh then exShift z (some jh) else fun _ _ => 0) a t| ≤ |z a|
    split_ifs
    · exact abs_exShift_le z _ a t
    · simp

/-- A restricted shift vanishes off the two exchanged titles. -/
lemma exShiftR_eq_zero (R_T : Finset (Fin k)) (z : Fin k → ℝ) (c : Option (Fin k × Fin k))
    (a t : Fin k) (ht : ∀ jh, c = some jh → exCond R_T jh → t ≠ jh.1 ∧ t ≠ jh.2) :
    exShiftR R_T z c a t = 0 := by
  classical
  rcases c with _ | jh
  · simp [exShiftR]
  · show (if exCond R_T jh then exShift z (some jh) else fun _ _ => 0) a t = 0
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := ht jh rfl hc
      simp [exShift, h1, h2]
    · rfl

lemma abs_ind_sub_le (p q : Prop) [Decidable p] [Decidable q] :
    |(if p then (1 : ℝ) else 0) - (if q then 1 else 0)| ≤ 1 := by
  split_ifs <;> norm_num

variable {n K : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma exchR_model (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (R_T : Finset (Fin k))
    (η lam : ℝ) (c : Option (Fin k × Fin k)) :
    (exchPlacementR hk acct run others Hs R_T η lam).model V inp c =
      fun a t => exBase V inp (run :: others) Hs a t +
        exShiftR R_T (exZ V inp (run :: others) Hs) c a t :=
  rfl

/-- **The restricted installation error.** An exchange of host one with arm `Y` to `j` and host
two with arm `X` to `l` changes the table at an incidence `(a, t)` by the signed shift, up to
`e_h` in pool units, when every host is within `e_h / 4` of the backups of the titles that `a`
reads or of the depot's readers. -/
lemma exchErrR (Hs : OracleLastStep2.ExchangeHosts k) (G : BipOpenGraph (Fin k) (Fin k))
    (baseVal : Fin k → Fin k → ℝ) (bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (pool : Fin k → ℝ) (hpool : ∀ a, 0 < pool a) {e_h : ℝ}
    (hint₁ : ∀ a t, a ∈ G.readers t ∨ a ∈ G.readers Hs.d →
      |r₁ a + x a - bkVal a t| ≤ e_h / 4 * pool a)
    (hint₂ : ∀ a t, a ∈ G.readers t ∨ a ∈ G.readers Hs.d →
      |r₂ a + y a - bkVal a t| ≤ e_h / 4 * pool a)
    {j l : Fin k} (hjl : j ≠ l) {a t : Fin k} (hat : (a, t) ∈ G.edges) :
    |((OracleLastStep2.ownedLayout Hs.base Hs.piece (Hs.own₁ j l) baseVal
          (OracleLastStep2.exchPieceVal bkVal r₁ x r₂ y)).tbl a t -
        (OracleLastStep2.ownedLayout Hs.base Hs.piece Hs.own₀ baseVal
          (OracleLastStep2.exchPieceVal bkVal r₁ x r₂ y)).tbl a t) / pool a -
      ((if t = j then (y a - x a) / pool a else 0) - (if t = l then (y a - x a) / pool a else 0))| ≤
      e_h := by
  rw [OracleLastStep2.ownedLayout_tbl_sub, Fintype.sum_sum_type, Fin.sum_univ_four]
  have hown : ∀ c, Hs.own₁ j l (Sum.inl c) = if c = j ∨ c = l then Hs.d else c := fun _ => rfl
  have hinl : (∑ t' : Fin k, OracleLastStep2.exchPieceVal bkVal r₁ x r₂ y a (Sum.inl t') *
      ((if Hs.own₁ j l (Sum.inl t') = t then 1 else 0) -
        (if Hs.own₀ (Sum.inl t') = t then 1 else 0))) =
      bkVal a j * ((if Hs.d = t then 1 else 0) - (if j = t then 1 else 0)) +
      bkVal a l * ((if Hs.d = t then 1 else 0) - (if l = t then 1 else 0)) := by
    rw [Finset.sum_eq_add j l hjl]
    · have hj : Hs.own₁ j l (Sum.inl j) = Hs.d := by rw [hown]; simp
      have hl : Hs.own₁ j l (Sum.inl l) = Hs.d := by rw [hown]; simp
      rw [hj, hl]
      rfl
    · intro c _ hc
      have hc' : Hs.own₁ j l (Sum.inl c) = c := by
        rw [hown]; exact ite_eq_right (by tauto)
      rw [hc']
      change bkVal a c * ((if c = t then 1 else 0) - (if c = t then 1 else 0)) = 0
      rw [sub_self, mul_zero]
    · simp
    · simp
  rw [hinl]
  change |(bkVal a j * ((if Hs.d = t then 1 else 0) - (if j = t then 1 else 0)) +
      bkVal a l * ((if Hs.d = t then 1 else 0) - (if l = t then 1 else 0)) +
      (r₁ a * ((if j = t then 1 else 0) - (if Hs.d = t then 1 else 0)) +
        x a * ((if l = t then 1 else 0) - (if Hs.d = t then 1 else 0)) +
        r₂ a * ((if l = t then 1 else 0) - (if Hs.d = t then 1 else 0)) +
        y a * ((if j = t then 1 else 0) - (if Hs.d = t then 1 else 0)))) / pool a -
      ((if t = j then (y a - x a) / pool a else 0) -
        (if t = l then (y a - x a) / pool a else 0))| ≤ e_h
  set Jt : ℝ := if j = t then 1 else 0 with hJt
  set Lt : ℝ := if l = t then 1 else 0 with hLt
  set Dt : ℝ := if Hs.d = t then 1 else 0 with hDt
  have hp := hpool a
  have hJ : (if t = j then (y a - x a) / pool a else 0) = Jt * ((y a - x a) / pool a) := by
    by_cases h : j = t
    · rw [hJt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hJt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  have hL : (if t = l then (y a - x a) / pool a else 0) = Lt * ((y a - x a) / pool a) := by
    by_cases h : l = t
    · rw [hLt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hLt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  set A₁ := r₁ a + x a - bkVal a j
  set A₂ := r₂ a + y a - bkVal a l
  have hkey : (bkVal a j * (Dt - Jt) + bkVal a l * (Dt - Lt) +
      (r₁ a * (Jt - Dt) + x a * (Lt - Dt) + r₂ a * (Lt - Dt) + y a * (Jt - Dt))) / pool a -
      (Jt * ((y a - x a) / pool a) - Lt * ((y a - x a) / pool a)) =
      ((Jt - Dt) * A₁ + (Lt - Dt) * A₂) / pool a := by
    field_simp
    ring
  rw [hJ, hL, hkey, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hrt : a ∈ G.readers t := BipOpenGraph.mem_readers.mpr hat
  -- the coefficient of `A₁` is nonzero only if `a` reads `j` or the depot
  have e1 : |(Jt - Dt) * A₁| ≤ e_h / 4 * pool a := by
    by_cases hj : j = t
    · rw [abs_mul]
      have hA := hint₁ a j (Or.inl (hj ▸ hrt))
      have hc : |Jt - Dt| ≤ 1 := abs_ind_sub_le _ _
      have := abs_nonneg A₁
      nlinarith [abs_nonneg (Jt - Dt)]
    · by_cases hd : Hs.d = t
      · rw [abs_mul]
        have hA := hint₁ a j (Or.inr (hd ▸ hrt))
        have hc : |Jt - Dt| ≤ 1 := abs_ind_sub_le _ _
        have := abs_nonneg A₁
        nlinarith [abs_nonneg (Jt - Dt)]
      · have : Jt - Dt = 0 := by rw [hJt, hDt, ite_eq_right hj, ite_eq_right hd]; ring
        rw [this, zero_mul, abs_zero]
        have := hpool a
        have he : 0 ≤ e_h := by
          have h0 := hint₁ a t (Or.inl hrt)
          have := abs_nonneg (r₁ a + x a - bkVal a t)
          by_contra hneg
          push Not at hneg
          nlinarith
        positivity
  have e2 : |(Lt - Dt) * A₂| ≤ e_h / 4 * pool a := by
    by_cases hl : l = t
    · rw [abs_mul]
      have hA := hint₂ a l (Or.inl (hl ▸ hrt))
      have hc : |Lt - Dt| ≤ 1 := abs_ind_sub_le _ _
      have := abs_nonneg A₂
      nlinarith [abs_nonneg (Lt - Dt)]
    · by_cases hd : Hs.d = t
      · rw [abs_mul]
        have hA := hint₂ a l (Or.inr (hd ▸ hrt))
        have hc : |Lt - Dt| ≤ 1 := abs_ind_sub_le _ _
        have := abs_nonneg A₂
        nlinarith [abs_nonneg (Lt - Dt)]
      · have : Lt - Dt = 0 := by rw [hLt, hDt, ite_eq_right hl, ite_eq_right hd]; ring
        rw [this, zero_mul, abs_zero]
        have := hpool a
        have he : 0 ≤ e_h := by
          have h0 := hint₂ a t (Or.inl hrt)
          have := abs_nonneg (r₂ a + y a - bkVal a t)
          by_contra hneg
          push Not at hneg
          nlinarith
        positivity
  have := abs_add_le ((Jt - Dt) * A₁) ((Lt - Dt) * A₂)
  have he : 0 ≤ e_h / 4 * pool a := le_trans (abs_nonneg _) e1
  nlinarith

end ExchangeR

section ExchangePaysR

open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDensePropBridge (retCutNat hundred_mul_cutoffD_le_retCutNat
  exZ_cls mem_activeEdges_of_score_ne narrowCase_single_title ordinaryBatch_dense_any
  sameHeavyStructure_to_levelStop bridge334_of_route)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

open Classical in
/-- **Proposition 3.3.4 makes the restricted exchange pay.** The hypotheses are those of
`OracleDensePropBridge.exchange_pays_any`, except that the hosts need to be interchangeable with
the backups only in the readers of the backup's title and of the depot, and the arms' signed
difference `z` needs to be small only on `R_B`. -/
theorem exchange_pays_rd (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    (hk : 0 < k) {acct : EnclosedAccount k} {run : CakeSlot} {others : List CakeSlot}
    {Hs : OracleLastStep2.ExchangeHosts k} {R_B R_T : Finset (Fin k)} {η lam : ℝ}
    (hP : (exchPlacementR hk acct run others Hs R_T η lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    (hret : inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (retCutNat K inp.j) R_B R_T)
    {g : ℝ} (hg : 0 < g)
    (hrange : ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B,
      g ≤ exZ V inp (run :: others) Hs i₂ - exZ V inp (run :: others) Hs i₁)
    (hlam : lam = g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3))
    (hη0 : 0 < η) (hηle : η ≤ lam / (100 * ((K : ℝ) + 1)))
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, a ∈ inp.G.readers t ∨ a ∈ inp.G.readers Hs.d →
      |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
        inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, a ∈ inp.G.readers t ∨ a ∈ inp.G.readers Hs.d →
      |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
        inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hηfl : (k : ℝ) * ypow k 2000 ≤ η) (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_h)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a ∈ R_B, |exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀) (hzmax : 0 ≤ zmax)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    (exchPlacementR hk acct run others Hs R_T η lam).Pays V inp hM := by
  set P := exchPlacementR hk acct run others Hs R_T η lam with hPdef
  set z := exZ V inp (run :: others) Hs with hz_def
  set T₀ := exBase V inp (run :: others) Hs with hT₀
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hd : 1000 ≤ GlobalComplexity.cutoffD K inp.j := hscale.2.1
  have hbank : ∀ a, 0 < inp.mval V a (TK.slotListSet (run :: others)) := hP.bank_pos
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hmodel : ∀ c, P.model V inp c = fun a t => T₀ a t + exShiftR R_T z c a t := fun c =>
    exchR_model hk acct run others Hs R_T η lam c
  have hm0 : P.model V inp none = T₀ := by
    rw [hmodel]; funext a t; simp [exShiftR]
  have hmodJH : ∀ j h, exCond R_T (j, h) →
      P.model V inp (some (j, h)) = fun a t => T₀ a t + exShift z (some (j, h)) a t := by
    intro j h hc
    rw [hmodel]; funext a t
    show T₀ a t + (if exCond R_T (j, h) then exShift z (some (j, h)) else fun _ _ => 0) a t = _
    rw [ite_eq_left hc]
  have hthrJH : ∀ j h, exCond R_T (j, h) → P.thr (some (j, h)) = lam := by
    intro j h hc
    show (if exCond R_T (j, h) then lam else η) = lam
    rw [ite_eq_left hc]
  have herr : ∀ j ∈ R_T, ∀ h ∈ R_T, j ≠ h → ∀ Q ∈ inp.G.perfectMatchings,
      |BipOpenGraph.matchingScore (P.model V inp (some (j, h))) Q -
        (BipOpenGraph.matchingScore T₀ Q + z (Q.symm j) - z (Q.symm h) +
          (fun _ _ => (0 : ℝ)) j h)| ≤ 0 := by
    intro j hj h hh hjh Q _
    rw [hmodJH j h ⟨hj, hh, hjh⟩, matchingScore_exShift]
    simp
  have hk0 : keptGraph inp hM (P.model V inp none) (P.thr none) =
      inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η := by
    rw [hm0]; rfl
  have hzcls : ∀ a b, inp.cls a = inp.cls b → z a = z b := exZ_cls V inp (run :: others) Hs
  -- the selection
  have hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c) := by
    by_cases hsmall : ∃ h ∈ R_T, ∀ i₁ ∈ inp.G.readers h, ∀ i₂ ∈ inp.G.readers h,
        z i₁ - z i₂ < g / (1600 * ((k : ℝ) + 1))
    · by_cases hel : (inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η).IsElementary
      · by_cases hst : BipOpenGraph.SameHeavyStructure (GlobalComplexity.cutoffD K inp.j)
            (retCutNat K inp.j) inp.G (inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η)
        · obtain ⟨j, hj, h, hh, hjh, S, hS, hScard, hSpub⟩ :=
            narrowCase_single_title inp.G (Fintype.card_fin k) hinp.k_le hret.1 hM T₀ z
              (fun _ _ => 0) (fun j h => BipOpenGraph.matchingScore (P.model V inp (some (j, h))))
              hg hrange hη0 hlam hηle (by positivity) herr hel ((hst.2.1 R_B R_T).mpr hret.1)
              hsmall
          refine ⟨some (j, h), ?_⟩
          rw [hthrJH j h ⟨hj, hh, hjh⟩]
          have hS' : S ⊆ inp.G.edges \ (keptGraph inp hM (P.model V inp (some (j, h))) lam).edges :=
            hS
          have hne : (keptGraph inp hM (P.model V inp (some (j, h))) lam).edges ≠ inp.G.edges := by
            intro he
            have h1 : 1 ≤ S.card := le_trans ((Nat.one_le_div_iff (by norm_num)).mpr hd) hScard
            obtain ⟨e, heS⟩ := Finset.card_pos.mp h1
            have := Finset.mem_sdiff.mp (hS' heS)
            rw [he] at this
            exact this.2 this.1
          refine modelOK_of_event hM hne ⟨inp.j, le_rfl, ?_⟩
          refine ordinaryBatch_dense_any hj1 hdense hS' (q := 1000) (by norm_num) le_rfl hd hScard ?_
          rcases hroute with h1 | h1 | hpub
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · refine Or.inr (Or.inr ⟨fun e he => ?_, hpub⟩)
            obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hSpub e he
            exact mem_activeEdges_of_score_ne hzcls (Finset.mem_sdiff.mp (hS he)).1 hu₁ hu₂ hne
        · refine ⟨none, ?_⟩
          have hne : (keptGraph inp hM (P.model V inp none) (P.thr none)).edges ≠ inp.G.edges := by
            intro he
            rw [hk0] at he
            rw [bip_eq he] at hst
            exact hst (sameHeavy_refl _ _ _)
          refine modelOK_of_event hM hne ⟨inp.j, le_rfl, ?_⟩
          refine sameHeavyStructure_to_levelStop hj1 hdense (keptGraph_sub hM _ _) ?_
          rw [hk0]; exact hst
      · exact ⟨none, modelOK_of_split hinp hM (by rw [hk0]; exact hel)⟩
    · push Not at hsmall
      have hact : ∀ e ∈ inp.G.edges, e.2 ∈ R_T → e ∈ inp.activeEdges := by
        intro e he hR
        obtain ⟨i₁, hi₁, i₂, hi₂, hge⟩ := hsmall e.2 hR
        have hR₀ : 0 < g / (1600 * ((k : ℝ) + 1)) := by positivity
        exact mem_activeEdges_of_score_ne hzcls he hi₁ hi₂ (fun hEq => by linarith)
      have hbridge := bridge334_of_route hj1 hdense hd (R_T := R_T)
        (hroute.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h))
          fun h => Or.inr (Or.inr ⟨hact, h⟩))
      have h334 := BipOpenGraph.proposition_3_3_4 inp.G hinp.elementary hC_star hscale
        (Fintype.card_fin k) (Fintype.card_fin k) hinp.k_le hinp.K_lt
        (hundred_mul_cutoffD_le_retCutNat K inp.j) hret hM T₀ z (fun _ _ => 0)
        (fun j h => BipOpenGraph.matchingScore (P.model V inp (some (j, h)))) hg hrange hη0
        (by rw [← hlam]; exact hηle) le_rfl (by rw [← hlam]; positivity) herr
      dsimp only at h334
      rw [← hlam] at h334
      rcases h334 with hbase | ⟨j, hj, h, hh, hjh, hex⟩
      · refine ⟨none, ?_⟩
        rw [show P.thr none = η from rfl] at hk0 ⊢
        rcases hbase with h1 | h1
        · exact modelOK_of_split hinp hM (by rw [hk0]; exact h1)
        · exact modelOK_of_structural hM hd hbridge (by rw [hk0]; exact h1)
      · refine ⟨some (j, h), ?_⟩
        rw [hthrJH j h ⟨hj, hh, hjh⟩]
        rcases hex with h1 | h1 | h1 | h1
        · exact modelOK_of_split hinp hM h1
        · exact modelOK_of_structural hM hd hbridge (Or.inl h1)
        · exact modelOK_of_structural hM hd hbridge (Or.inr h1)
        · exact modelOK_of_cert hinp hM hlam_pos h1
  -- the installation, in the readers of the moved titles
  set bv : Fin k → Fin k → ℝ := fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t))
  set bk : Fin k → Fin k → ℝ := fun a t => (V (inp.reader a)).val (Hs.bk t).toSet
  set r₁ : Fin k → ℝ := fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁)
  set xv : Fin k → ℝ := fun a => (V (inp.reader a)).val Hs.X.toSet
  set r₂ : Fin k → ℝ := fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂)
  set yv : Fin k → ℝ := fun a => (V (inp.reader a)).val Hs.Y.toSet
  have hpv : ∀ a i, OracleLastStep2.exchPieceVal bk r₁ xv r₂ yv a i =
      (V (inp.reader a)).val (TK.slotListSet (Hs.piece i)) := by
    intro a i
    rcases i with t | i
    · change bk a t = (V (inp.reader a)).val (TK.slotListSet [Hs.bk t])
      rw [TK.slotListSet_singleton]
    · fin_cases i
      · rfl
      · change xv a = (V (inp.reader a)).val (TK.slotListSet [Hs.X])
        rw [TK.slotListSet_singleton]
      · rfl
      · change yv a = (V (inp.reader a)).val (TK.slotListSet [Hs.Y])
        rw [TK.slotListSet_singleton]
  have hpieces : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet P.pool) Hs.base
      Hs.piece := hP.pieces
  have hv0 := OracleLastStep2.ownedLayout_valid V inp.reader hpieces Hs.own₀ (baseVal := bv)
    (fun _ _ => rfl) hpv
  have hv1 := fun j h => OracleLastStep2.ownedLayout_valid V inp.reader hpieces (Hs.own₁ j h)
    (baseVal := bv) (fun _ _ => rfl) hpv
  set ε : Option (Fin k × Fin k) → ℝ := fun c => match c with
    | none => 0
    | some jh => if exCond R_T jh then e_h else 0 with hε
  have hε0 : ∀ c, 0 ≤ ε c := by
    intro c; rcases c with _ | jh
    · exact le_rfl
    · show 0 ≤ (if exCond R_T jh then e_h else 0); split_ifs <;> linarith
  have hεle : ∀ c, ε c ≤ e_h := by
    intro c; rcases c with _ | jh
    · exact he_h
    · show (if exCond R_T jh then e_h else 0) ≤ e_h; split_ifs <;> linarith
  have hhold0 : P.hold none = OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀ := rfl
  refine pays_of_close hinp hM hrun hsel ε (fun _ => t₀ + 2 * zmax) ?_ ?_ ?_ ?_ ?_
  · -- each actual table is within `ε c` of its model
    intro c a l hal
    rcases c with _ | ⟨j, h⟩
    · rw [hm0]
      show |T₀ a l - gTable V inp (P.hold none) a l / inp.mval V a (TK.slotListSet (run :: others))|
        ≤ 0
      rw [hhold0, hT₀, exBase, sub_self, abs_zero]
    · by_cases hc : exCond R_T (j, h)
      · have hεc : ε (some (j, h)) = e_h := by
          show (if exCond R_T (j, h) then e_h else 0) = e_h; rw [ite_eq_left hc]
        have hjh : j ≠ h := hc.2.2
        rw [hεc, hmodJH j h hc]
        have hhold : P.hold (some (j, h)) =
            OracleLastStep2.ownedHold Hs.base Hs.piece (Hs.own₁ j h) := by
          show OracleLastStep2.ownedHold Hs.base Hs.piece (exOwnR Hs R_T (some (j, h))) = _
          show OracleLastStep2.ownedHold Hs.base Hs.piece
            (if exCond R_T (j, h) then Hs.own₁ (j, h).1 (j, h).2 else Hs.own₀) = _
          rw [ite_eq_left hc]
        have e1 := exchErrR Hs inp.G bv bk r₁ xv r₂ yv
          (fun a => inp.mval V a (TK.slotListSet (run :: others))) hbank hint₁ hint₂ hjh hal
        have t1 := (hv1 j h).2.2.2 a l
        have t0 := hv0.2.2.2 a l
        have hg1 : gTable V inp (P.hold (some (j, h))) a l =
            inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold (some (j, h)) l)) := by
          unfold gTable; rw [ite_eq_left hal]; rfl
        have hg0 : gTable V inp (OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀) a l =
            inp.A_mod a l + (V (inp.reader a)).val
              (TK.slotListSet (OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀ l)) := by
          unfold gTable; rw [ite_eq_left hal]; rfl
        rw [t1, t0] at e1
        show |T₀ a l + exShift z (some (j, h)) a l -
          gTable V inp (P.hold (some (j, h))) a l / inp.mval V a (TK.slotListSet (run :: others))|
          ≤ e_h
        rw [hT₀, exBase, hg0, hg1, abs_sub_comm, hhold]
        have hsh : exShift z (some (j, h)) a l =
            (if l = j then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) -
            (if l = h then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) := rfl
        rw [hsh]
        have hB := hbank a
        have e1' : |((V (inp.reader a)).val (TK.slotListSet
              (OracleLastStep2.ownedHold Hs.base Hs.piece (Hs.own₁ j h) l)) -
            (V (inp.reader a)).val (TK.slotListSet
              (OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀ l))) /
              inp.mval V a (TK.slotListSet (run :: others)) -
            ((if l = j then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) -
            (if l = h then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0))| ≤ e_h := e1
        convert e1' using 2
        unfold EnclosedLevelInput.mval
        field_simp
        ring
      · have hεc : ε (some (j, h)) = 0 := by
          show (if exCond R_T (j, h) then e_h else 0) = 0; rw [ite_eq_right hc]
        have hhold : P.hold (some (j, h)) = P.hold none := by
          show OracleLastStep2.ownedHold Hs.base Hs.piece
            (if exCond R_T (j, h) then Hs.own₁ (j, h).1 (j, h).2 else Hs.own₀) = _
          rw [ite_eq_right hc]; rfl
        have hmod : P.model V inp (some (j, h)) = T₀ := by
          rw [hmodel]; funext a t
          show T₀ a t + (if exCond R_T (j, h) then exShift z (some (j, h)) else fun _ _ => 0) a t = _
          rw [ite_eq_right hc, add_zero]
        rw [hεc, hmod, hhold, hhold0]
        show |T₀ a l - gTable V inp (OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀) a l /
          inp.mval V a (TK.slotListSet (run :: others))| ≤ 0
        rw [hT₀, exBase, sub_self, abs_zero]
  · -- thresholds
    intro c
    rcases c with _ | ⟨j, h⟩
    · show (k : ℝ) * ypow k 2000 ≤ η - 2 * k * 0
      linarith
    · by_cases hc : exCond R_T (j, h)
      · rw [hthrJH j h hc]
        have : ε (some (j, h)) = e_h := by
          show (if exCond R_T (j, h) then e_h else 0) = e_h; rw [ite_eq_left hc]
        rw [this]; exact hlamfl
      · have h1 : P.thr (some (j, h)) = η := by
          show (if exCond R_T (j, h) then lam else η) = η; rw [ite_eq_right hc]
        have h2 : ε (some (j, h)) = 0 := by
          show (if exCond R_T (j, h) then e_h else 0) = 0; rw [ite_eq_right hc]
        rw [h1, h2]; linarith
  · -- shortfalls: only rows of `R_B` read the exchanged titles
    intro c
    refine ⟨M₀, hM₀, fun a => ?_⟩
    have hcl : ∀ a l, (a, l) ∈ inp.G.edges → |T₀ a l - P.model V inp c a l| ≤ zmax := by
      intro a l hal
      rw [hmodel]
      simp only [sub_add_cancel_left, abs_neg]
      by_cases ha : a ∈ R_B
      · exact (abs_exShiftR_le R_T z c a l).trans (hz a ha)
      · rw [exShiftR_eq_zero R_T z c a l (fun jh _ hc => ⟨fun hl => ha ?_, fun hl => ha ?_⟩),
          abs_zero]
        · exact hzmax
        · exact BipOpenGraph.readers_subset_of_isHeavyComponent hret.1 (hl ▸ hc.1)
            (BipOpenGraph.mem_readers.mpr hal)
        · exact BipOpenGraph.readers_subset_of_isHeavyComponent hret.1 (hl ▸ hc.2.1)
            (BipOpenGraph.mem_readers.mpr hal)
    have := rowShortfall_le_of_close hcl hM₀ a
    linarith [ht₀ a]
  · intro c
    have := hε0 c
    linarith
  · intro c
    have h1 := hεle c
    have hk2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by positivity
    have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * ε c) ≤
        8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) :=
      mul_le_mul_of_nonneg_left (by linarith) hk2
    linarith

end ExchangePaysR

/-! ## Part 8: The exchange hosts on the account on the anchor

The witness of a signed demand lies on two whole stock slots `H₁ ⊇ X` and `H₂ ⊇ Y` at the depot of
the retained layout, and every title `t` holds its home backup whole. We split each host around its
arm (`restAround`), remove the backups and the two hosts from the grants (`exBaseOf`), and get the
decomposition of the working slot outside the anchor that the exchange placement needs
(`piecesValid_exch`). The saved holdings read as the grants (`slotListSet_exch_own₀`). -/

section Hosts

open Classical

variable {k : ℕ}

/-- The rest of a host `H` around a slot `X`: its prefix before `X` and its suffix after `X`. -/
def restAround (H X : CakeSlot) : List CakeSlot := [H.prefixAt X.leftEnd, H.suffixAt X.rightEnd]

lemma Ioc_disj_of_le {a b c d : ℝ} (h : b ≤ c) : Disjoint (Set.Ioc a b) (Set.Ioc c d) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  linarith [hx.2, hx'.1]

/-- **Splitting a host around its arm.** -/
lemma restAround_spec (H X : CakeSlot) (hX : X.toSet.Nonempty → X.toSet ⊆ H.toSet) :
    PwDisj (restAround H X ++ [X]) ∧ TK.slotListSet (restAround H X ++ [X]) = H.toSet := by
  by_cases hne : X.toSet.Nonempty
  · have hlt : X.leftEnd < X.rightEnd := (CakeSlot.toSet_nonempty_iff X).mp hne
    have hsub := hX hne
    have hle := (Set.Ioc_subset_Ioc_iff hlt).mp hsub
    have h1 : H.clamp X.leftEnd = X.leftEnd :=
      H.clamp_eq_of_mem hle.2 (hlt.le.trans hle.1)
    have h2 : H.clamp X.rightEnd = X.rightEnd :=
      H.clamp_eq_of_mem (hle.2.trans hlt.le) hle.1
    have eP : (H.prefixAt X.leftEnd).toSet = Set.Ioc H.leftEnd X.leftEnd := by
      show Set.Ioc H.leftEnd (H.clamp X.leftEnd) = _; rw [h1]
    have eS : (H.suffixAt X.rightEnd).toSet = Set.Ioc X.rightEnd H.rightEnd := by
      show Set.Ioc (H.clamp X.rightEnd) H.rightEnd = _; rw [h2]
    have eX : X.toSet = Set.Ioc X.leftEnd X.rightEnd := rfl
    refine ⟨?_, ?_⟩
    · simp only [restAround, List.cons_append, List.nil_append, PwDisj, List.pairwise_cons,
        List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, or_false]
      rw [eP, eS, eX]
      exact ⟨⟨Ioc_disj_of_le hlt.le, Ioc_disj_of_le le_rfl⟩, (Ioc_disj_of_le le_rfl).symm⟩
    · simp only [restAround, List.cons_append, List.nil_append, TK.slotListSet_cons,
        TK.slotListSet_nil, Set.union_empty]
      rw [eP, eS, eX, Set.union_comm (Set.Ioc X.rightEnd H.rightEnd), ← Set.union_assoc,
        Set.Ioc_union_Ioc_eq_Ioc hle.2 hlt.le, Set.Ioc_union_Ioc_eq_Ioc (hle.2.trans hlt.le) hle.1]
      rfl
  · have he : X.toSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have heq : X.leftEnd = X.rightEnd := (CakeSlot.toSet_eq_empty_iff X).mp he
    refine ⟨?_, ?_⟩
    · simp only [restAround, List.cons_append, List.nil_append, PwDisj, List.pairwise_cons,
        List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, or_false, he,
        Set.disjoint_empty]
      rw [← heq]
      exact H.disjoint_prefixAt_suffixAt X.leftEnd
    · simp only [restAround, List.cons_append, List.nil_append, TK.slotListSet_cons,
        TK.slotListSet_nil, Set.union_empty, he]
      rw [← heq]
      exact H.prefixAt_union_suffixAt X.leftEnd

/-- The bases of the exchange: the grants without the backups, and at the depot also without the
two hosts. -/
noncomputable def exBaseOf (g : Fin k → List CakeSlot) (d : Fin k) (bk : Fin k → CakeSlot)
    (H₁ H₂ : CakeSlot) (t : Fin k) : List CakeSlot :=
  if t = d then (((g t).erase (bk t)).erase H₁).erase H₂ else (g t).erase (bk t)

/-- The exchange hosts on grants `g`. -/
noncomputable def exHosts (g : Fin k → List CakeSlot) (d : Fin k) (bk : Fin k → CakeSlot)
    (H₁ H₂ X Y : CakeSlot) : OracleLastStep2.ExchangeHosts k :=
  ⟨exBaseOf g d bk H₁ H₂, bk, d, restAround H₁ X, X, restAround H₂ Y, Y⟩

lemma slotListSet_mono_sub {L₁ L₂ : List CakeSlot} (h : ∀ S ∈ L₁, S ∈ L₂) :
    TK.slotListSet L₁ ⊆ TK.slotListSet L₂ := by
  intro x hx
  obtain ⟨S, hS, hxS⟩ := mem_sls.mp hx
  exact mem_sls.mpr ⟨S, h S hS, hxS⟩

lemma exBaseOf_sub (g : Fin k → List CakeSlot) (d : Fin k) (bk : Fin k → CakeSlot) (H₁ H₂ : CakeSlot)
    (t : Fin k) : (exBaseOf g d bk H₁ H₂ t).Sublist (g t) := by
  unfold exBaseOf
  split_ifs
  · exact (List.erase_sublist.trans List.erase_sublist).trans List.erase_sublist
  · exact List.erase_sublist

/-- The grants of a title are its base and its backup, and at the depot also the two hosts. -/
lemma exBaseOf_perm {g : Fin k → List CakeSlot} {d : Fin k} {bk : Fin k → CakeSlot}
    {H₁ H₂ : CakeSlot} (hbk : ∀ t, bk t ∈ g t) (hH₁ : H₁ ∈ (g d).erase (bk d))
    (hH₂ : H₂ ∈ ((g d).erase (bk d)).erase H₁) (t : Fin k) :
    (g t).Perm (bk t :: ((if t = d then [H₁, H₂] else []) ++ exBaseOf g d bk H₁ H₂ t)) := by
  unfold exBaseOf
  by_cases ht : t = d
  · subst ht
    simp only [ite_true, List.cons_append, List.nil_append]
    refine (List.perm_cons_erase (hbk t)).trans (List.Perm.cons _ ?_)
    refine (List.perm_cons_erase hH₁).trans (List.Perm.cons _ ?_)
    exact List.perm_cons_erase hH₂
  · simp only [ht, ite_false, List.nil_append]
    exact List.perm_cons_erase (hbk t)

/-- **The decomposition of the working slot for the exchange.** -/
theorem piecesValid_exch {W R : CakeSlot} {g : Fin k → List CakeSlot} (hcov : SlotCover W g [R])
    {d : Fin k} {bk : Fin k → CakeSlot} {H₁ H₂ X Y : CakeSlot} (hbk : ∀ t, bk t ∈ g t)
    (hH₁ : H₁ ∈ (g d).erase (bk d)) (hH₂ : H₂ ∈ ((g d).erase (bk d)).erase H₁)
    (hX : X.toSet.Nonempty → X.toSet ⊆ H₁.toSet) (hY : Y.toSet.Nonempty → Y.toSet ⊆ H₂.toSet) :
    OracleLastStep2.PiecesValid (W.toSet \ TK.slotListSet [R]) (exBaseOf g d bk H₁ H₂)
      (exHosts g d bk H₁ H₂ X Y).piece := by
  have hperm := exBaseOf_perm hbk hH₁ hH₂
  have hpw : ∀ t, (bk t :: ((if t = d then [H₁, H₂] else []) ++ exBaseOf g d bk H₁ H₂ t)).Pairwise
      fun S T => Disjoint S.toSet T.toSet :=
    fun t => (hperm t).pairwise (hcov.grants_pw t) (fun h => h.symm)
  have hset : ∀ t, TK.slotListSet (g t) = (bk t).toSet ∪
      ((if t = d then H₁.toSet ∪ H₂.toSet else ∅) ∪ TK.slotListSet (exBaseOf g d bk H₁ H₂ t)) := by
    intro t
    rw [OracleDenseAuditG3.slotListSet_perm (hperm t), TK.slotListSet_cons, TK.slotListSet_append]
    split_ifs <;> simp [TK.slotListSet_cons]
  have hsubB : ∀ t, TK.slotListSet (exBaseOf g d bk H₁ H₂ t) ⊆ TK.slotListSet (g t) :=
    fun t => slotListSet_mono_sub fun S hS => (exBaseOf_sub g d bk H₁ H₂ t).subset hS
  have hsubK : ∀ t, (bk t).toSet ⊆ TK.slotListSet (g t) :=
    fun t => by rw [hset t]; exact Set.subset_union_left
  have hsubH : H₁.toSet ∪ H₂.toSet ⊆ TK.slotListSet (g d) := by
    intro z hz; rw [hset d]; exact Or.inr (Or.inl (by simpa using hz))
  obtain ⟨hR₁pw, hR₁set⟩ := restAround_spec H₁ X hX
  obtain ⟨hR₂pw, hR₂set⟩ := restAround_spec H₂ Y hY
  -- the pairwise facts at the depot
  have hpwd := hpw d
  simp only [ite_true, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hpwd
  obtain ⟨hbkd, ⟨hH₁d, ⟨hH₂d, hbased⟩⟩⟩ := hpwd
  have hbkH₁ : Disjoint (bk d).toSet H₁.toSet := hbkd H₁ (Or.inl rfl)
  have hbkH₂ : Disjoint (bk d).toSet H₂.toSet := hbkd H₂ (Or.inr (Or.inl rfl))
  have hH₁H₂ : Disjoint H₁.toSet H₂.toSet := hH₁d H₂ (Or.inl rfl)
  have hH₁B : ∀ S ∈ exBaseOf g d bk H₁ H₂ d, Disjoint H₁.toSet S.toSet :=
    fun S hS => hH₁d S (Or.inr hS)
  have hH₂B : ∀ S ∈ exBaseOf g d bk H₁ H₂ d, Disjoint H₂.toSet S.toSet := hH₂d
  have hbkB : ∀ t, ∀ S ∈ exBaseOf g d bk H₁ H₂ t, Disjoint (bk t).toSet S.toSet := by
    intro t S hS
    have := (List.pairwise_cons.mp (hpw t)).1 S (List.mem_append_right _ hS)
    exact this
  -- the sets of the pieces
  have hpieceSet : ∀ i, TK.slotListSet ((exHosts g d bk H₁ H₂ X Y).piece i) ⊆
      (match i with
        | .inl t => (bk t).toSet
        | .inr m => if m.val < 2 then H₁.toSet else H₂.toSet) := by
    intro i
    rcases i with t | m
    · show TK.slotListSet [bk t] ⊆ _
      rw [TK.slotListSet_singleton]
    · have h1 : TK.slotListSet (restAround H₁ X) ⊆ H₁.toSet := by
        rw [← hR₁set, TK.slotListSet_append]; exact Set.subset_union_left
      have h2 : X.toSet ⊆ H₁.toSet := by
        rw [← hR₁set, TK.slotListSet_append, TK.slotListSet_singleton]; exact Set.subset_union_right
      have h3 : TK.slotListSet (restAround H₂ Y) ⊆ H₂.toSet := by
        rw [← hR₂set, TK.slotListSet_append]; exact Set.subset_union_left
      have h4 : Y.toSet ⊆ H₂.toSet := by
        rw [← hR₂set, TK.slotListSet_append, TK.slotListSet_singleton]; exact Set.subset_union_right
      fin_cases m
      · exact h1
      · show TK.slotListSet [X] ⊆ _; rw [TK.slotListSet_singleton]; exact h2
      · exact h3
      · show TK.slotListSet [Y] ⊆ _; rw [TK.slotListSet_singleton]; exact h4
  refine ⟨fun t => (hcov.grants_pw t).sublist (exBaseOf_sub g d bk H₁ H₂ t),
    fun t₁ t₂ hne => (hcov.grants_disj hne).mono (hsubB t₁) (hsubB t₂), ?_, ?_, ?_, ?_⟩
  · -- each piece is pairwise disjoint
    intro i
    rcases i with t | m
    · exact List.pairwise_singleton _ _
    · fin_cases m
      · exact (List.pairwise_append.mp hR₁pw).1
      · exact List.pairwise_singleton _ _
      · exact (List.pairwise_append.mp hR₂pw).1
      · exact List.pairwise_singleton _ _
  · -- different pieces are disjoint
    intro i₁ i₂ hne
    have hcross : ∀ t, Disjoint (bk t).toSet (H₁.toSet ∪ H₂.toSet) := by
      intro t
      by_cases ht : t = d
      · subst ht; exact Disjoint.union_right hbkH₁ hbkH₂
      · exact (hcov.grants_disj ht).mono (hsubK t) hsubH
    rcases i₁ with t₁ | m₁ <;> rcases i₂ with t₂ | m₂
    · have ht : t₁ ≠ t₂ := fun h => hne (by rw [h])
      exact ((hcov.grants_disj ht).mono (hsubK t₁) (hsubK t₂)).mono (hpieceSet _) (hpieceSet _)
    · refine Disjoint.mono (hpieceSet _) ((hpieceSet _).trans ?_) (hcross t₁)
      show (if m₂.val < 2 then H₁.toSet else H₂.toSet) ⊆ _
      split_ifs
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    · refine Disjoint.mono ((hpieceSet _).trans ?_) (hpieceSet _) (hcross t₂).symm
      show (if m₁.val < 2 then H₁.toSet else H₂.toSet) ⊆ _
      split_ifs
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    · have hm : m₁ ≠ m₂ := fun h => hne (by rw [h])
      fin_cases m₁ <;> fin_cases m₂
      all_goals first
        | exact absurd rfl hm
        | (show Disjoint (TK.slotListSet (restAround H₁ X)) (TK.slotListSet [X])
           exact (List.pairwise_append.mp hR₁pw).2.2 |> fun h =>
             disj_lists fun T₁ hT₁ T₂ hT₂ => h T₁ hT₁ T₂ hT₂)
        | (show Disjoint (TK.slotListSet [X]) (TK.slotListSet (restAround H₁ X))
           exact ((List.pairwise_append.mp hR₁pw).2.2 |> fun h =>
             disj_lists fun T₁ hT₁ T₂ hT₂ => h T₁ hT₁ T₂ hT₂).symm)
        | (show Disjoint (TK.slotListSet (restAround H₂ Y)) (TK.slotListSet [Y])
           exact (List.pairwise_append.mp hR₂pw).2.2 |> fun h =>
             disj_lists fun T₁ hT₁ T₂ hT₂ => h T₁ hT₁ T₂ hT₂)
        | (show Disjoint (TK.slotListSet [Y]) (TK.slotListSet (restAround H₂ Y))
           exact ((List.pairwise_append.mp hR₂pw).2.2 |> fun h =>
             disj_lists fun T₁ hT₁ T₂ hT₂ => h T₁ hT₁ T₂ hT₂).symm)
        | exact hH₁H₂.mono (hpieceSet _) (hpieceSet _)
        | exact hH₁H₂.symm.mono (hpieceSet _) (hpieceSet _)
  · -- the bases avoid the pieces
    intro t i
    rcases i with t' | m
    · refine Disjoint.mono_right (hpieceSet _) ?_
      show Disjoint (TK.slotListSet (exBaseOf g d bk H₁ H₂ t)) (bk t').toSet
      by_cases ht : t = t'
      · subst ht
        exact (disj_lists fun T₁ hT₁ T₂ hT₂ => by
          rw [List.mem_singleton.mp hT₂]; exact (hbkB t T₁ hT₁).symm).mono_right
          (by rw [TK.slotListSet_singleton])
      · exact (hcov.grants_disj ht).mono (hsubB t) (hsubK t')
    · refine Disjoint.mono_right ((hpieceSet _).trans ?_) (?_ : Disjoint _ (H₁.toSet ∪ H₂.toSet))
      · show (if m.val < 2 then H₁.toSet else H₂.toSet) ⊆ _
        split_ifs
        · exact Set.subset_union_left
        · exact Set.subset_union_right
      · by_cases ht : t = d
        · subst ht
          refine Disjoint.union_right ?_ ?_
          · exact (disj_lists (L₂ := [H₁]) fun T₁ hT₁ T₂ hT₂ => by
              rw [List.mem_singleton.mp hT₂]; exact (hH₁B T₁ hT₁).symm).mono_right
              (by rw [TK.slotListSet_singleton])
          · exact (disj_lists (L₂ := [H₂]) fun T₁ hT₁ T₂ hT₂ => by
              rw [List.mem_singleton.mp hT₂]; exact (hH₂B T₁ hT₁).symm).mono_right
              (by rw [TK.slotListSet_singleton])
        · exact (hcov.grants_disj ht).mono (hsubB t) hsubH
  · -- the cover
    have hU : (⋃ t, TK.slotListSet (g t)) = W.toSet \ TK.slotListSet [R] := by
      have hd : Disjoint (⋃ t, TK.slotListSet (g t)) (TK.slotListSet [R]) := by
        rw [Set.disjoint_iUnion_left]; exact hcov.grants_rest_disj
      rw [← hcov.cover, Set.union_sdiff_right, hd.sdiff_eq_left]
    rw [← hU]
    have hR₁' : TK.slotListSet (restAround H₁ X) ∪ X.toSet = H₁.toSet := by
      rw [← hR₁set, TK.slotListSet_append, TK.slotListSet_singleton]
    have hR₂' : TK.slotListSet (restAround H₂ Y) ∪ Y.toSet = H₂.toSet := by
      rw [← hR₂set, TK.slotListSet_append, TK.slotListSet_singleton]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨t, hz⟩ | ⟨i, hz⟩)
      · exact ⟨t, hsubB t hz⟩
      · rcases i with t | m
        · exact ⟨t, hsubK t (by simpa [exHosts, OracleLastStep2.ExchangeHosts.piece] using hz)⟩
        · refine ⟨d, hsubH ?_⟩
          have : z ∈ (if m.val < 2 then H₁.toSet else H₂.toSet) := hpieceSet (.inr m) hz
          split_ifs at this
          · exact Or.inl this
          · exact Or.inr this
    · rintro ⟨t, hz⟩
      rw [hset t] at hz
      rcases hz with hz | hz | hz
      · exact Or.inr ⟨.inl t, by simpa [exHosts, OracleLastStep2.ExchangeHosts.piece] using hz⟩
      · split_ifs at hz with ht
        · rcases hz with hz | hz
          · rw [← hR₁'] at hz
            rcases hz with hz | hz
            · exact Or.inr ⟨.inr 0, hz⟩
            · exact Or.inr ⟨.inr 1, by
                show z ∈ TK.slotListSet [X]; rw [TK.slotListSet_singleton]; exact hz⟩
          · rw [← hR₂'] at hz
            rcases hz with hz | hz
            · exact Or.inr ⟨.inr 2, hz⟩
            · exact Or.inr ⟨.inr 3, by
                show z ∈ TK.slotListSet [Y]; rw [TK.slotListSet_singleton]; exact hz⟩
        · exact absurd hz (Set.notMem_empty z)
      · exact Or.inl ⟨t, hz⟩

end Hosts

/-! ## Part 9: The extended invariant of the exchange holdings

An exchange at titles `j, h` moves the backups of `j` and `h` to the depot and the two host parts
to `j` and `h`. Every family piece of a title other than these backups stays where it is, and the
moved pieces were further pieces of the depot or home backups. So the holdings of every candidate
decompose like the retained grants, with the home pairs of `j` and `h` broken (`Eh = {j, h}`) and
at most eight more further pieces (`frag_exchHold`). -/

section ExchFrag

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The further pieces of the account on the anchor. -/
noncomputable def XaOf (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (dst : Fin 2)
    (Fs : Fin k → CakeSlot) (suf : CakeSlot) (d : F5Data k) (l : Fin k) : List CakeSlot :=
  Xret inp r dst Fs suf l ++ (if l = depot₀ inp then d.retRest else [])

/-- The admissible host indices of the retained layout `dst`: whole special slots at its depot
other than the anchor host. -/
def HostIdx (dst : Fin 2) (i : Fin 8) : Prop := i ∈ [wO dst, tO dst, 2, 3, 7]

/-- **What the exchange moves out of a title is in its grants, beside its family.** -/
lemma famOf_out_le (hr : r.Valid j₀ V inp) (dst : Fin 2) (Fs : Fin k → CakeSlot) (suf : CakeSlot)
    (d : F5Data k) (Eh : Finset (Fin k)) {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁)
    (h₂ : HostIdx dst i₂) (t : Fin k) :
    (famOf r.lay Fs Eh t : Multiset CakeSlot) +
        (if t ∈ Eh then {atom r.lay.S (.home t 0)} else 0) +
        (if t = depot₀ inp then ↑[atom r.lay.S (.sp i₁), atom r.lay.S (.sp i₂)] else 0) ≤
      (famOf r.lay Fs ∅ t : Multiset CakeSlot) + (XaOf inp r dst Fs suf d t : Multiset CakeSlot) := by
  have hd : r.lay.d = depot₀ inp := hr.lay_d
  -- the family without the exceptions
  have E1 : (famOf r.lay Fs ∅ t : Multiset CakeSlot) = (famOf r.lay Fs Eh t : Multiset CakeSlot) +
      (if UnpromT r.lay.S t ∧ t ∈ Eh then
        (([atom r.lay.S (.home t 0), atom r.lay.S (.home t 1)] : List CakeSlot) : Multiset CakeSlot)
        else 0) := by
    unfold famOf
    by_cases hu : UnpromT r.lay.S t <;> by_cases he : t ∈ Eh <;>
      simp [hu, he, Finset.notMem_empty]
  -- the further pieces contain the broken home pair and the depot's specials
  obtain ⟨Rst, E2⟩ : ∃ Rst : Multiset CakeSlot, (XaOf inp r dst Fs suf d t : Multiset CakeSlot) =
      (if UnpromT r.lay.S t then 0 else
        (([atom r.lay.S (.home t 0), atom r.lay.S (.home t 1)] : List CakeSlot) : Multiset CakeSlot)) +
        (if t = depot₀ inp then
          (((ex5 r.lay.S.numForeground dst).map (atom r.lay.S) : List CakeSlot) : Multiset CakeSlot)
          else 0) + Rst := by
    refine ⟨(((if t = depot₀ inp then [Fs t, suf] else []) : List CakeSlot) : Multiset CakeSlot) +
      (((armsAt r.lay t).map (atom r.lay.S) : List CakeSlot) : Multiset CakeSlot) +
      (((if t = depot₀ inp then r.lay.depT.map Prod.fst else []) : List CakeSlot) :
        Multiset CakeSlot) +
      (((if t = depot₀ inp then d.retRest else []) : List CakeSlot) : Multiset CakeSlot), ?_⟩
    unfold XaOf Xret
    by_cases ht : t = depot₀ inp
    · subst ht
      by_cases hu : UnpromT r.lay.S (depot₀ inp) <;>
        simp only [hu, ↓reduceIte, ← Multiset.coe_add, Multiset.coe_nil, zero_add] <;>
        abel
    · by_cases hu : UnpromT r.lay.S t <;>
        simp only [hu, ht, ↓reduceIte, ← Multiset.coe_add, Multiset.coe_nil, add_zero,
          zero_add]
  set S := r.lay.S
  set homes : List CakeSlot := [atom S (.home t 0), atom S (.home t 1)] with hhomes
  set ex5L : List CakeSlot := (ex5 S.numForeground dst).map (atom S) with hex5L
  -- the two hosts are among the depot's specials
  have hex : (↑[atom S (.sp i₁), atom S (.sp i₂)] : Multiset CakeSlot) ≤ (ex5L : Multiset CakeSlot) := by
    have hsub : ([AIdx.sp i₁, AIdx.sp i₂] : List (AIdx k S.numForeground)).Subperm
        (ex5 S.numForeground dst) := by
      refine List.subperm_of_subset ?_ ?_
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true, AIdx.sp.injEq]
        exact hi
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        unfold HostIdx at h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        unfold ex5
        rcases hx with rfl | rfl
        · rcases h₁ with h | h | h | h | h <;> simp [h]
        · rcases h₂ with h | h | h | h | h <;> simp [h]
    have h1 := Multiset.map_le_map (f := atom S) (Multiset.coe_le.mpr hsub)
    simpa [hex5L] using h1
  rw [E1, E2]
  -- the home part and the host part
  have hH : (if t ∈ Eh then ({atom S (.home t 0)} : Multiset CakeSlot) else 0) ≤
      (if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
        (if UnpromT S t then 0 else (homes : Multiset CakeSlot)) := by
    have hh0 : ({atom S (.home t 0)} : Multiset CakeSlot) ≤ (homes : Multiset CakeSlot) := by
      rw [Multiset.singleton_le]; simp [hhomes]
    by_cases he : t ∈ Eh <;> by_cases hu : UnpromT S t <;> simp [he, hu, hh0]
  have hD : (if t = depot₀ inp then (↑[atom S (.sp i₁), atom S (.sp i₂)] : Multiset CakeSlot)
      else 0) ≤ (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) := by
    split_ifs
    · exact hex
    · exact le_rfl
  calc (famOf r.lay Fs Eh t : Multiset CakeSlot) +
        (if t ∈ Eh then {atom S (.home t 0)} else 0) +
        (if t = depot₀ inp then ↑[atom S (.sp i₁), atom S (.sp i₂)] else 0)
      ≤ (famOf r.lay Fs Eh t : Multiset CakeSlot) +
        ((if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
          (if UnpromT S t then 0 else (homes : Multiset CakeSlot))) +
        (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) :=
        add_le_add (add_le_add_right hH _) hD
    _ ≤ _ := by
        have : (famOf r.lay Fs Eh t : Multiset CakeSlot) +
            ((if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
              (if UnpromT S t then 0 else (homes : Multiset CakeSlot))) +
            (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) + Rst =
            (famOf r.lay Fs Eh t : Multiset CakeSlot) +
              (if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
              ((if UnpromT S t then 0 else (homes : Multiset CakeSlot)) +
                (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) + Rst) := by abel
        rw [← this]
        exact Multiset.le_add_right _ _

end ExchFrag

section ExchFrag2

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The pieces moved out of a title by an exchange at the titles of `Eh`: their backups, and at the
depot the two whole hosts. -/
noncomputable def outOf (Eh : Finset (Fin k)) (dep : Fin k) (bk : Fin k → CakeSlot)
    (H₁ H₂ : CakeSlot) (t : Fin k) : Multiset CakeSlot :=
  (if t ∈ Eh then {bk t} else 0) + (if t = dep then ↑[H₁, H₂] else 0)

/-- The total length of the holdings of any owner map. -/
lemma sum_length_ownedHold {ι : Type} [Fintype ι] (base : Fin k → List CakeSlot)
    (piece : ι → List CakeSlot) (own : ι → Fin k) :
    ∑ t, (OracleLastStep2.ownedHold base piece own t).length =
      ∑ t, (base t).length + ∑ i, (piece i).length := by
  unfold OracleLastStep2.ownedHold
  simp only [List.length_append, List.length_flatMap, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := own) (f := fun i => (piece i).length)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_map_toList]

/-- **What stays in a title's holdings.** Every piece of the grants of a title is held there by
the candidate, except the pieces moved out. -/
lemma grants_le_hold {g : Fin k → List CakeSlot} {dep : Fin k} {bk : Fin k → CakeSlot}
    {H₁ H₂ X Y : CakeSlot} (hbk : ∀ t, bk t ∈ g t) (hH₁ : H₁ ∈ (g dep).erase (bk dep))
    (hH₂ : H₂ ∈ ((g dep).erase (bk dep)).erase H₁) (Eh : Finset (Fin k))
    (own : Fin k ⊕ Fin 4 → Fin k) (hown : ∀ t, t ∉ Eh → own (.inl t) = t) (t : Fin k) :
    (g t : Multiset CakeSlot) ≤
      (OracleLastStep2.ownedHold (exBaseOf g dep bk H₁ H₂) (exHosts g dep bk H₁ H₂ X Y).piece own t :
        Multiset CakeSlot) + outOf Eh dep bk H₁ H₂ t := by
  have hp := exBaseOf_perm hbk hH₁ hH₂ t
  have e1 : (g t : Multiset CakeSlot) = {bk t} + (if t = dep then ↑[H₁, H₂] else 0) +
      (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot) := by
    have e0 : (g t : Multiset CakeSlot) =
        (([bk t] ++ ((if t = dep then [H₁, H₂] else []) ++ exBaseOf g dep bk H₁ H₂ t) :
          List CakeSlot) : Multiset CakeSlot) := Multiset.coe_eq_coe.mpr hp
    rw [e0, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_singleton, add_assoc]
    split_ifs <;> simp
  rw [e1]
  unfold OracleLastStep2.ownedHold outOf
  rw [← Multiset.coe_add]
  set F := (Finset.univ.filter fun i => own i = t).toList.flatMap (exHosts g dep bk H₁ H₂ X Y).piece
  by_cases ht : t ∈ Eh
  · rw [ite_eq_left ht]
    calc {bk t} + (if t = dep then ↑[H₁, H₂] else 0) + (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot)
        = (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot) +
          ({bk t} + (if t = dep then ↑[H₁, H₂] else 0)) := by abel
      _ ≤ (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot) + (F : Multiset CakeSlot) +
          ({bk t} + (if t = dep then ↑[H₁, H₂] else 0)) :=
          add_le_add_left (Multiset.le_add_right _ _) _
  · rw [ite_eq_right ht, zero_add]
    have hmem : bk t ∈ F := by
      refine List.mem_flatMap.mpr ⟨.inl t, Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hown t ht⟩), ?_⟩
      simp [exHosts, OracleLastStep2.ExchangeHosts.piece]
    have hle : ({bk t} : Multiset CakeSlot) ≤ (F : Multiset CakeSlot) :=
      Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hmem)
    calc {bk t} + (if t = dep then ↑[H₁, H₂] else 0) + (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot)
        = (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot) + {bk t} +
          (if t = dep then ↑[H₁, H₂] else 0) := by abel
      _ ≤ (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot) + (F : Multiset CakeSlot) +
          (if t = dep then ↑[H₁, H₂] else 0) :=
          add_le_add_left (add_le_add_right hle _) _

/-- The total length of the bases: every title loses its backup and the depot its two hosts. -/
lemma sum_length_exBaseOf {g : Fin k → List CakeSlot} {dep : Fin k} {bk : Fin k → CakeSlot}
    {H₁ H₂ : CakeSlot} (hbk : ∀ t, bk t ∈ g t) (hH₁ : H₁ ∈ (g dep).erase (bk dep))
    (hH₂ : H₂ ∈ ((g dep).erase (bk dep)).erase H₁) :
    ∑ t, (exBaseOf g dep bk H₁ H₂ t).length + k + 2 = ∑ t, (g t).length := by
  have hl : ∀ t, (g t).length = 1 + (if t = dep then 2 else 0) + (exBaseOf g dep bk H₁ H₂ t).length := by
    intro t
    rw [(exBaseOf_perm hbk hH₁ hH₂ t).length_eq]
    split_ifs <;> simp <;> omega
  rw [Finset.sum_congr rfl fun t _ => hl t, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

/-- The total length of the exchange pieces. -/
lemma sum_length_exPieces (g : Fin k → List CakeSlot) (dep : Fin k) (bk : Fin k → CakeSlot)
    (H₁ H₂ X Y : CakeSlot) :
    ∑ i, ((exHosts g dep bk H₁ H₂ X Y).piece i).length = k + 6 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_four]
  simp [exHosts, OracleLastStep2.ExchangeHosts.piece, restAround]

end ExchFrag2

section ExchFrag3

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The backups and the hosts are where the exchange expects them. -/
lemma exch_mem {g : Fin k → List CakeSlot} {dep : Fin k} {bk : Fin k → CakeSlot} {H₁ H₂ : CakeSlot}
    (h : ∀ t, ({bk t} : Multiset CakeSlot) + (if t = dep then ↑[H₁, H₂] else 0) ≤ g t) :
    (∀ t, bk t ∈ g t) ∧ H₁ ∈ (g dep).erase (bk dep) ∧ H₂ ∈ ((g dep).erase (bk dep)).erase H₁ := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have := (Multiset.le_add_right _ _).trans (h t)
    exact Multiset.mem_coe.mp (Multiset.singleton_le.mp this)
  · have h0 := h dep
    rw [ite_eq_left rfl] at h0
    have h1 : (↑[H₁, H₂] : Multiset CakeSlot) ≤ (g dep : Multiset CakeSlot) - {bk dep} :=
      le_tsub_of_add_le_left h0
    rw [Multiset.sub_singleton, Multiset.coe_erase] at h1
    have : H₁ ∈ (↑[H₁, H₂] : Multiset CakeSlot) := by simp
    exact Multiset.mem_coe.mp (Multiset.mem_of_le h1 this)
  · have h0 := h dep
    rw [ite_eq_left rfl] at h0
    have h1 : (↑[H₁, H₂] : Multiset CakeSlot) ≤ (g dep : Multiset CakeSlot) - {bk dep} :=
      le_tsub_of_add_le_left h0
    rw [Multiset.sub_singleton, Multiset.coe_erase] at h1
    have h2 : ({H₂} : Multiset CakeSlot) ≤ ((g dep).erase (bk dep) : Multiset CakeSlot) - {H₁} := by
      refine le_tsub_of_add_le_left ?_
      have : ({H₁} : Multiset CakeSlot) + {H₂} = ↑[H₁, H₂] := by
        rw [Multiset.singleton_add]; rfl
      rw [this]; exact h1
    rw [Multiset.sub_singleton, Multiset.coe_erase] at h2
    exact Multiset.mem_coe.mp (Multiset.singleton_le.mp h2)

/-- The account on the anchor decomposes into the family, the further pieces and the recut
grants. -/
lemma anchGrants_perm (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l).Perm
      (famOf r.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅ l ++
        XaOf inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
          (r.st.anchorHost.suffixAt xR) (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) l ++
        recut dst l) := by
  have h := OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
    (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
  unfold anchGrants XaOf
  rw [OracleDenseF5Recut.mkF5Data_depot hk]
  refine (h.append_right _).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- The family loses at most the two home backups of each exchanged title. -/
lemma sum_famOf_le (L : LayV2 k r.P) (Fs : Fin k → CakeSlot) (Eh : Finset (Fin k)) :
    ∑ t, (famOf L Fs ∅ t).length ≤ ∑ t, (famOf L Fs Eh t).length + 2 * Eh.card := by
  have h : ∀ t, (famOf L Fs ∅ t).length ≤ (famOf L Fs Eh t).length + (if t ∈ Eh then 2 else 0) := by
    intro t
    unfold famOf
    by_cases hu : UnpromT L.S t <;> by_cases he : t ∈ Eh <;> simp [hu, he]
  calc ∑ t, (famOf L Fs ∅ t).length
      ≤ ∑ t, ((famOf L Fs Eh t).length + (if t ∈ Eh then 2 else 0)) := Finset.sum_le_sum fun t _ => h t
    _ = ∑ t, (famOf L Fs Eh t).length + 2 * Eh.card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_comm]

/-- **The holdings of an exchange candidate, with a payment in the stock's order, satisfy the
extended invariant.** -/
theorem frag_exchHold (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (X Y : CakeSlot)
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t, t ∉ Eh → own (.inl t) = t)
    {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => OracleLastStep2.ownedHold
      (exBaseOf (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂)))
      (exHosts (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂))
        X Y).piece own l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => OracleLastStep2.ownedHold
      (exBaseOf (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂)))
      (exHosts (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂))
        X Y).piece own l ++ pay l := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set g := anchGrants d G' xR with hg_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR with hsuf
  set bk : Fin k → CakeSlot := fun t => atom r.lay.S (.home t 0) with hbk_def
  set H₁ := atom r.lay.S (.sp i₁)
  set H₂ := atom r.lay.S (.sp i₂)
  set hold := OracleLastStep2.ownedHold (exBaseOf g (depot₀ inp) bk H₁ H₂)
    (exHosts g (depot₀ inp) bk H₁ H₂ X Y).piece own with hhold
  have hdec : ∀ t, (g t : Multiset CakeSlot) = (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
      (XaOf inp r dst Fs suf d t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) := by
    intro t
    rw [Multiset.coe_eq_coe.mpr (anchGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR t)]
    simp only [← Multiset.coe_add]
    rfl
  -- the backups and the hosts are in the grants
  have hK0 : ∀ t, ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0) ≤
      (g t : Multiset CakeSlot) := by
    intro t
    have h := famOf_out_le hr dst Fs suf d {t} hi h₁ h₂ t
    rw [ite_eq_left (Finset.mem_singleton_self t)] at h
    rw [hdec t]
    calc ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0)
        ≤ (famOf r.lay Fs {t} t : Multiset CakeSlot) + {bk t} +
          (if t = depot₀ inp then ↑[H₁, H₂] else 0) := by
          rw [add_assoc]; exact Multiset.le_add_left _ _
      _ ≤ _ := h
      _ ≤ _ := Multiset.le_add_right _ _
  obtain ⟨hbk, hH₁, hH₂⟩ := exch_mem hK0
  -- the family and the recut grants stay in the holdings
  have hle : ∀ t, (famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) ≤
      (hold t : Multiset CakeSlot) := by
    intro t
    have h1 := famOf_out_le hr dst Fs suf d Eh hi h₁ h₂ t
    have h2 := grants_le_hold (X := X) (Y := Y) hbk hH₁ hH₂ Eh own hown t
    have h3 : (famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) +
        outOf Eh (depot₀ inp) bk H₁ H₂ t ≤ (hold t : Multiset CakeSlot) +
          outOf Eh (depot₀ inp) bk H₁ H₂ t := by
      calc (famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) +
            outOf Eh (depot₀ inp) bk H₁ H₂ t
          = ((famOf r.lay Fs Eh t : Multiset CakeSlot) + outOf Eh (depot₀ inp) bk H₁ H₂ t) +
            (recut dst t : Multiset CakeSlot) := by abel
        _ ≤ ((famOf r.lay Fs ∅ t : Multiset CakeSlot) + (XaOf inp r dst Fs suf d t : Multiset CakeSlot)) +
            (recut dst t : Multiset CakeSlot) := by
            refine add_le_add_left ?_ _
            unfold outOf; rw [← add_assoc]; exact h1
        _ = (g t : Multiset CakeSlot) := (hdec t).symm
        _ ≤ _ := h2
    exact (add_le_add_iff_right _).mp h3
  set X'' : Fin k → List CakeSlot := fun t => (((hold t : Multiset CakeSlot) -
    ((famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot))).toList)
    with hX''
  have hperm : ∀ t, (hold t).Perm (famOf r.lay Fs Eh t ++ X'' t ++ recut dst t) :=
    fun t => OracleDenseF5Recut.perm_of_le (hle t)
  -- the count of further pieces
  have hXa := OracleDenseF5Recut.sum_Xret_le hr dst Fs suf
  have hlenR : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := retRest_len hh
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  have hsXa : ∑ t, (XaOf inp r dst Fs suf d t).length ≤ 1007 * GlobalComplexity.stockM K inp.j + 35 := by
    unfold XaOf
    rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then d.retRest else []).length = d.retRest.length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e, ← hm]
    rw [← hm] at hcap
    omega
  have hsg : ∑ t, (g t).length = ∑ t, (famOf r.lay Fs ∅ t).length +
      ∑ t, (XaOf inp r dst Fs suf d t).length + ∑ t, (recut dst t).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := (anchGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
      (c0 := c0) (dem := dem) hinp hr G' xR t).length_eq
    simpa only [List.length_append] using this
  have hshold : ∑ t, (hold t).length + k + 2 = ∑ t, (g t).length + k + 6 := by
    rw [hhold, sum_length_ownedHold, sum_length_exPieces, ← sum_length_exBaseOf hbk hH₁ hH₂]
    ring
  have hsperm : ∑ t, (hold t).length = ∑ t, (famOf r.lay Fs Eh t).length +
      ∑ t, (X'' t).length + ∑ t, (recut dst t).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := (hperm t).length_eq
    simpa only [List.length_append] using this
  have hfam := sum_famOf_le r.lay Fs Eh
  have hX : ∑ l, (X'' l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by omega
  exact frag_of_decomp_pay_b (Fs := Fs) hh.ctx dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (OracleDenseF5Recut.rebal_part hr hpart) Eh hEh X'' hX hpay hpw hperm

end ExchFrag3

/-! ## Part 10: The retained pair of a witness lies in its class

The anchor covers the signed differences `K_tax |z_a|` only in the rows linked to the witness's
other row (the selected class). The exchange needs `|z|` small on the whole retained component
`R_B` of the pair that the walk pigeonhole finds. The pair lies on the walk, so in the class, and a
retained component meets the class only if it lies in it (`sameRetained_reach`). -/

section WalkReach

open OracleDensePrelim

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- **Two rows of one retained heavy component are linked.** -/
theorem sameRetained_reach {x y : Fin k} (h : SameRetained inp x y) :
    (linkGraph inp).Reachable x y := by
  classical
  obtain ⟨R_B, R_T, ⟨hcomp, i, hi, hθ⟩, hx, hy⟩ := h
  obtain ⟨-, -, v, hB, -⟩ := (OracleDensePropBridge.isHeavyComponent_iff_reach inp.G _ R_B R_T).mp
    hcomp
  have hxv := (hB x).mp hx
  have hyv := (hB y).mp hy
  have hiv := (hB i).mp hi
  have hret : InRetained inp x := by
    refine ⟨i, hxv.trans hiv.symm, ?_⟩
    rw [OracleDensePropBridge.card_heavyFilter_eq] at hθ
    unfold OracleDensePropBridge.retCutNat at hθ
    have : ((100 * K / GlobalComplexity.scaleT inp.j : ℕ) : ℝ) <
        (GlobalComplexity.heavyDeg inp.G (GlobalComplexity.cutoffD K inp.j) i : ℝ) := hθ
    exact_mod_cast this
  exact reachable_of_link inp (Or.inr ⟨hret, hxv.trans hyv.symm⟩)

/-- Along a walk of links, the readings change by at most the walk's length times the largest
change within a retained heavy component, at a pair on the walk. -/
lemma walk_bound_mem {z : Fin k → ℝ} (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) :
    ∀ {u v : Fin k} (p : (linkGraph inp).Walk u v),
      z u = z v ∨ ∃ x y, SameRetained inp x y ∧ x ∈ p.support ∧
        |z u - z v| ≤ p.length * |z x - z y|
  | _, _, .nil => Or.inl rfl
  | u, v, .cons (v := w) h p => by
      have ih := walk_bound_mem hz p
      have hlen : ((SimpleGraph.Walk.cons h p).length : ℝ) = p.length + 1 := by
        simp [SimpleGraph.Walk.length_cons]
      rw [hlen]
      have htri : |z u - z v| ≤ |z u - z w| + |z w - z v| := abs_sub_le _ _ _
      have hL : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
      have hsup : ∀ x ∈ p.support, x ∈ (SimpleGraph.Walk.cons h p).support := fun x hx =>
        List.mem_cons_of_mem _ hx
      have hu : u ∈ (SimpleGraph.Walk.cons h p).support := List.mem_cons_self
      rcases link_cases hz h with he | hR
      · rcases ih with he' | ⟨x, y, hxy, hxs, hb⟩
        · exact Or.inl (he.trans he')
        · refine Or.inr ⟨x, y, hxy, hsup x hxs, ?_⟩
          rw [he]
          have := abs_nonneg (z x - z y)
          nlinarith
      · rcases ih with he' | ⟨x, y, hxy, hxs, hb⟩
        · refine Or.inr ⟨u, w, hR, hu, ?_⟩
          rw [← he']
          have := abs_nonneg (z u - z w)
          nlinarith
        · rcases le_total |z u - z w| |z x - z y| with hle | hle
          · refine Or.inr ⟨x, y, hxy, hsup x hxs, ?_⟩
            nlinarith
          · refine Or.inr ⟨u, w, hR, hu, ?_⟩
            have := mul_le_mul_of_nonneg_left hle hL
            nlinarith

/-- **The pigeonhole along a path of links, in the class.** As `exists_retained_pair_of_wit`, and
every row of the retained component is linked to `u`. -/
theorem exists_retained_pair_reach {z : Fin k → ℝ}
    (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) {u v : Fin k}
    (hreach : (linkGraph inp).Reachable u v) (hne : z u ≠ z v) :
    ∃ R_B R_T : Finset (Fin k), inp.G.IsRetainedHeavyComponent
      (GlobalComplexity.cutoffD K inp.j) (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
      (∀ y ∈ R_B, (linkGraph inp).Reachable u y) ∧
      ∃ x ∈ R_B, ∃ y ∈ R_B, |z u - z v| ≤ (k : ℝ) * |z x - z y| := by
  have p := hreach.some
  have hpath := p.bypass_isPath
  have hlt := hpath.length_lt
  rw [Fintype.card_fin] at hlt
  rcases walk_bound_mem hz p.bypass with he | ⟨x, y, ⟨R_B, R_T, hR, hx, hy⟩, hxs, hb⟩
  · exact absurd he hne
  · have hux : (linkGraph inp).Reachable u x := (p.bypass.takeUntil x hxs).reachable
    refine ⟨R_B, R_T, hR, fun y' hy' => hux.trans (sameRetained_reach ⟨R_B, R_T, hR, hx, hy'⟩),
      x, hx, y, hy, hb.trans ?_⟩
    have : (p.bypass.length : ℝ) ≤ k := by exact_mod_cast hlt.le
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

end WalkReach

/-! ## Part 11: The ingredients of the exchange on the anchor

The hosts are whole public stock slots, and every row that reads a title or the depot values the
title's home backup within `5 e₀ c_a` of every public slot (`hHomeBackupBound`). In a funded call
`c_a ≤ 8 t_F R_a`, so the hosts are interchangeable with the backups within `e_h / 4` of the anchor,
with `e_h = 160 e₀ t_F` (`exch_hint`). The range of the signed difference on the anchor is at least
`g_E = N^{-1249} / k`, and the floors of `exchange_thresholds` hold (`exch_floor`). -/

section ExchIngr

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (exZ exBase gTable tailEntry)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

/-- **A public stock slot and a home backup are interchangeable** in the readers of the backup's
title and of the depot, up to `5 e₀` times the reserve `C₀`. -/
lemma home_pub_close (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (t : Fin k) (i : Fin 8)
    {a : Fin k} (ha : a ∈ inp.G.readers t ∨ a ∈ inp.G.readers (depot₀ inp)) :
    |inp.mval V a (atom r.lay.S (.sp i)).toSet - inp.mval V a (atom r.lay.S (.home t 0)).toSet| ≤
      5 * r.P.e0 r.lay.S.kind * inp.mval V a r.lay.S.C0.toSet := by
  have hS := hr.stock_valid
  obtain ⟨rr, -, hrr⟩ := OracleDenseC2Prelim.sp_eq_pub hS i
  have hmem : a ∈ r.P.G.readers (t, (0 : Fin 2)).1 ∪ r.P.G.readers r.P.d_dep := by
    rw [hr.P_frame.1, hr.P_frame.2.2]
    rcases ha with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  have h := (hS.hHomeBackupBound (t, 0) a hmem).2 rr
  have hsv := hr.sv_eq
  have hpos : ∀ a, 0 < r.full.sv a := fun a => OracleDenseC2Prelim.sv_pos hinp hsv a
  rw [OracleDenseC2Prelim.c2Bank_normVal hsv hpos, OracleDenseC2Prelim.c2Bank_normVal hsv hpos,
    hS.hbVal a, OracleDenseC2Prelim.c2Bank_normVal hsv hpos] at h
  have hW := hinp.mval_pos a
  have e1 : (atom r.lay.S (.sp i)).toSet = (r.lay.S.publicStock rr).toSet := by
    show (r.lay.S.specialSlots.slotAt i).toSet = _; rw [hrr]
  have e2 : (atom r.lay.S (.home t 0)).toSet = (r.lay.S.homeBackup (t, 0)).toSet := rfl
  rw [e1, e2, abs_sub_comm]
  rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW] at h
  calc _ ≤ 5 * r.P.e0 r.lay.S.kind * (inp.mval V a r.lay.S.C0.toSet /
        inp.mval V a inp.W_slot.toSet) * inp.mval V a inp.W_slot.toSet := h
    _ = _ := by field_simp

/-- The reserve of the retained layout holds `C₀` unless the stock is equal, where `e₀ = 0`. -/
lemma e0_C0_le (hr : r.Valid j₀ V inp) (dst : Fin 2) (a : Fin k) :
    r.P.e0 r.lay.S.kind * inp.mval V a r.lay.S.C0.toSet ≤
      r.P.e0 r.lay.S.kind * inp.mval V a (optSet (layReserve r.st dst)) := by
  have hres := hr.reserve_eq dst
  unfold layReserve
  rw [hres]
  by_cases hk : r.lay.S.kind = .equal
  · rw [hk]; simp [StockParams.e0]
  · rw [ite_eq_right hk]; simp [optSet]

/-- `e₀ ≤ N^{-498}` for every kind of stock. -/
lemma e0_le (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) : r.P.e0 r.lay.S.kind ≤ ypow k 498 := by
  have hq : r.P.q = ypow k 498 := by
    rw [hr.P_prec.1]; unfold OracleDenseC2Prelim.qS; rw [OracleDenseC2Prelim.yp_def, ypow_def]
  have hη : r.P.η = ypow k 1411 := by
    rw [hr.P_prec.2.1]; unfold OracleDenseC2Prelim.ηS; rw [OracleDenseC2Prelim.yp_def, ypow_def]
  cases hkd : r.lay.S.kind
  · simp [StockParams.e0]; exact (ypow_pos hk 498).le
  · simp [StockParams.e0, hq]
  · simp only [StockParams.e0, hη]; exact ypow_anti hk (by norm_num)

lemma e0_nonneg' : 0 ≤ r.P.e0 r.lay.S.kind := StockParams.e0_nonneg _ _

/-- The range floor `g_E = N^{-1249} / k` of the exchange on the anchor. -/
noncomputable def gEx (k : ℕ) : ℝ := ypow k 1249 / k

/-- The installation error `e_h = 160 e₀ t_F` of the exchange on the anchor. -/
noncomputable def ehEx (r : PrelimV2Ready n K k) : ℝ := 160 * r.P.e0 r.lay.S.kind * tFund k

lemma gEx_pos (hk : 1 ≤ k) : 0 < gEx k := by
  unfold gEx; have : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (ypow_pos hk 1249) this

/-- **The floors of the exchange thresholds.** -/
lemma exch_floor (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) :
    (k : ℝ) * ypow k 2000 + 2 * k * ehEx r ≤ gEx k * ypow k 5 := by
  have he := e0_le hr hk
  have he0 : 0 ≤ r.P.e0 r.lay.S.kind := StockParams.e0_nonneg _ _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hky : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  unfold gEx ehEx tFund
  rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
  have e1 : ypow k 1249 * ypow k 5 = ypow k 1254 := (ypow_add' k (by norm_num)).symm
  have e2 : ypow k 2000 = ypow k 1254 * ypow k 2 * ypow k 744 := by
    rw [← ypow_add' k (rfl : 1254 + 2 = 1256), ← ypow_add' k (by norm_num : 1256 + 744 = 2000)]
  have e3 : ypow k 498 * ypow k 800 = ypow k 1254 * ypow k 2 * ypow k 42 := by
    rw [← ypow_add' k (rfl : 498 + 800 = 1298), ← ypow_add' k (rfl : 1254 + 2 = 1256),
      ← ypow_add' k (by norm_num : 1256 + 42 = 1298)]
  have e4 : ypow k 2 = ypow k 1 * ypow k 1 := ypow_add' k (by norm_num)
  have h744 := ypow_le_one hk 744
  have h42 := ypow_le_one hk 42
  have hp744 := (ypow_pos hk 744).le
  have hp42 := (ypow_pos hk 42).le
  have hp1254 := (ypow_pos hk 1254).le
  have hk2 : (k : ℝ) * k * ypow k 2 = 1 / 1000000 := by rw [e4]; nlinarith
  rw [e1]
  have h800 := (ypow_pos hk 800).le
  have hmul : r.P.e0 r.lay.S.kind * ypow k 800 ≤ ypow k 498 * ypow k 800 :=
    mul_le_mul_of_nonneg_right he h800
  rw [e3] at hmul
  have hA : (k : ℝ) * ypow k 2000 * k ≤ ypow k 1254 / 1000000 := by
    rw [e2]
    have : (k : ℝ) * (ypow k 1254 * ypow k 2 * ypow k 744) * k =
        ypow k 1254 * ypow k 744 * ((k : ℝ) * k * ypow k 2) := by ring
    rw [this, hk2]
    nlinarith
  have hB : 2 * (k : ℝ) * (160 * r.P.e0 r.lay.S.kind * ypow k 800) * k ≤
      320 * ypow k 1254 / 1000000 := by
    have : 2 * (k : ℝ) * (160 * r.P.e0 r.lay.S.kind * ypow k 800) * k =
        320 * ((k : ℝ) * k) * (r.P.e0 r.lay.S.kind * ypow k 800) := by ring
    rw [this]
    have h1 : 320 * ((k : ℝ) * k) * (r.P.e0 r.lay.S.kind * ypow k 800) ≤
        320 * ((k : ℝ) * k) * (ypow k 1254 * ypow k 2 * ypow k 42) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have h2 : 320 * ((k : ℝ) * k) * (ypow k 1254 * ypow k 2 * ypow k 42) =
        320 * ypow k 1254 * ypow k 42 * ((k : ℝ) * k * ypow k 2) := by ring
    rw [h2, hk2] at h1
    nlinarith
  nlinarith

/-- `8 k² (a_j / k + 2 N^{-1245} + 2 e_h) ≤ 1`. -/
lemma exch_aff (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) :
    8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k + 2 * ypow k 1245 + 2 * ehEx r) ≤ 1 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha := OracleDensePayPlan.a_tol_le hk inp.j
  have he := e0_le hr hk
  have hky : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have e4 : ypow k 2 = ypow k 1 * ypow k 1 := ypow_add' k (by norm_num)
  have hk2 : (k : ℝ) ^ 2 * ypow k 2 = 1 / 1000000 := by rw [e4]; nlinarith
  have e1 : ypow k 1245 = ypow k 2 * ypow k 1243 := ypow_add' k (by norm_num)
  have e2 : ypow k 498 * ypow k 800 = ypow k 2 * ypow k 1296 := by
    rw [← ypow_add' k (rfl : 498 + 800 = 1298), ← ypow_add' k (by norm_num : 2 + 1296 = 1298)]
  have h1243 := ypow_le_one hk 1243
  have h1296 := ypow_le_one hk 1296
  have hp1243 := (ypow_pos hk 1243).le
  have hp1296 := (ypow_pos hk 1296).le
  have hp2 := (ypow_pos hk 2).le
  have he0 : 0 ≤ r.P.e0 r.lay.S.kind := StockParams.e0_nonneg _ _
  have hmul : r.P.e0 r.lay.S.kind * ypow k 800 ≤ ypow k 498 * ypow k 800 :=
    mul_le_mul_of_nonneg_right he (ypow_pos hk 800).le
  rw [e2] at hmul
  unfold ehEx tFund
  have t1 : 8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) = 8 * ((k : ℝ) * a_tol TK.A_trial k inp.j) := by
    field_simp
  have t2 : 8 * (k : ℝ) ^ 2 * (2 * ypow k 1245) ≤ 16 / 1000000 := by
    rw [e1]
    have : 8 * (k : ℝ) ^ 2 * (2 * (ypow k 2 * ypow k 1243)) = 16 * ((k : ℝ) ^ 2 * ypow k 2) * ypow k 1243 := by
      ring
    rw [this, hk2]; nlinarith
  have t3 : 8 * (k : ℝ) ^ 2 * (2 * (160 * r.P.e0 r.lay.S.kind * ypow k 800)) ≤ 2560 / 1000000 := by
    have : 8 * (k : ℝ) ^ 2 * (2 * (160 * r.P.e0 r.lay.S.kind * ypow k 800)) =
        2560 * (k : ℝ) ^ 2 * (r.P.e0 r.lay.S.kind * ypow k 800) := by ring
    rw [this]
    have h1 : 2560 * (k : ℝ) ^ 2 * (r.P.e0 r.lay.S.kind * ypow k 800) ≤
        2560 * (k : ℝ) ^ 2 * (ypow k 2 * ypow k 1296) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have h2 : 2560 * (k : ℝ) ^ 2 * (ypow k 2 * ypow k 1296) =
        2560 * ((k : ℝ) ^ 2 * ypow k 2) * ypow k 1296 := by ring
    rw [h2, hk2] at h1
    nlinarith
  have hsplit : 8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k + 2 * ypow k 1245 +
      2 * (160 * r.P.e0 r.lay.S.kind * ypow k 800)) =
      8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) + 8 * (k : ℝ) ^ 2 * (2 * ypow k 1245) +
      8 * (k : ℝ) ^ 2 * (2 * (160 * r.P.e0 r.lay.S.kind * ypow k 800)) := by ring
  rw [hsplit, t1]
  linarith

end ExchIngr

/-! ## Part 12: The exchange exit

The exit reads the arms and the anchor in every row (in the runner), chooses a retained component
of the signed difference from the readings (`chooseRT`), and pays the restricted exchange
placement on the account on the anchor in the stock's order (`exchExit`). With a witness in the
selected class and the anchor covering the class, it returns an outcome with `AuditPost` within
`(4/64)` of the level budget (`exchExit_spec`). -/

section ExchExit

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (exZ exBase gTable tailEntry Placement readCost)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam NarrowShape PlShape)
open LeanCubic.UpperBound.OracleDenseSmallEPay (exEta exLam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- What a retained component must satisfy for the exchange on readings `zv`. -/
def RTGood (inp : EnclosedLevelInput n K k) (zv : Fin k → ℝ) (R_B R_T : Finset (Fin k)) : Prop :=
  inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
    (∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B, gEx k ≤ zv i₂ - zv i₁) ∧ ∀ a ∈ R_B, |zv a| ≤ ypow k 1245

/-- **The retained component of the exchange**, chosen from the readings. -/
noncomputable def chooseRT (inp : EnclosedLevelInput n K k) (zv : Fin k → ℝ) : Finset (Fin k) :=
  if h : ∃ R_B R_T, RTGood inp zv R_B R_T then Classical.choose (Classical.choose_spec h) else ∅

lemma chooseRT_spec {zv : Fin k → ℝ} (h : ∃ R_B R_T, RTGood inp zv R_B R_T) :
    ∃ R_B, RTGood inp zv R_B (chooseRT inp zv) := by
  unfold chooseRT
  rw [dite_eq_left h]
  exact ⟨_, Classical.choose_spec (Classical.choose_spec h)⟩

/-- The exchange hosts on the grants `g`, with the home backups and two special slots. -/
noncomputable def anchHosts (r : PrelimV2Ready n K k) (g : Fin k → List CakeSlot) (dep : Fin k)
    (i₁ i₂ : Fin 8) (X Y : CakeSlot) : OracleLastStep2.ExchangeHosts k :=
  exHosts g dep (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
    (atom r.lay.S (.sp i₂)) X Y

/-- The placement of the exchange on the anchor. -/
noncomputable def exchPlac (inp : EnclosedLevelInput n K k) (hk : 0 < k) (acct : EnclosedAccount k)
    (R : CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (zv : Fin k → ℝ) :
    Placement k 2 (Fin k ⊕ Fin 4) (Option (Fin k × Fin k)) :=
  exchPlacementR hk acct R [] Hs (chooseRT inp zv) (exEta k K (gEx k)) (exLam k K (gEx k))

/-- **The exchange exit.** -/
noncomputable def exchExit (inp : EnclosedLevelInput n K k) (hk : 0 < k) (acct : EnclosedAccount k)
    (R : CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (zv : Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  (OracleDenseFinePrelim.runPlacementOrd inp (exchPlac inp hk acct R Hs zv) (stockOrder k).symm).map
    fun o => match o with
      | .done out => out
      | .declined => .discrepancy inp.W_slot inp.r_ref inp.r_ref

/-- The backups and the two hosts are where the exchange expects them, on the account on the
anchor. -/
lemma anch_exch_mem (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ)
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) :
    (∀ t, atom r.lay.S (.home t 0) ∈
        anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR t) ∧
      atom r.lay.S (.sp i₁) ∈ (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR
        (depot₀ inp)).erase (atom r.lay.S (.home (depot₀ inp) 0)) ∧
      atom r.lay.S (.sp i₂) ∈ ((anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR
        (depot₀ inp)).erase (atom r.lay.S (.home (depot₀ inp) 0))).erase (atom r.lay.S (.sp i₁)) := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t)
  set suf := r.st.anchorHost.suffixAt xR
  refine exch_mem (g := anchGrants d G' xR) (bk := fun t => atom r.lay.S (.home t 0)) fun t => ?_
  have hdec : (anchGrants d G' xR t : Multiset CakeSlot) = (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
      (XaOf inp r dst Fs suf d t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) := by
    rw [Multiset.coe_eq_coe.mpr (anchGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR t)]
    simp only [← Multiset.coe_add]
    rfl
  have h := famOf_out_le hr dst Fs suf d {t} hi h₁ h₂ t
  rw [ite_eq_left (Finset.mem_singleton_self t)] at h
  rw [hdec]
  calc ({atom r.lay.S (.home t 0)} : Multiset CakeSlot) +
        (if t = depot₀ inp then ↑[atom r.lay.S (.sp i₁), atom r.lay.S (.sp i₂)] else 0)
      ≤ (famOf r.lay Fs {t} t : Multiset CakeSlot) + {atom r.lay.S (.home t 0)} +
        (if t = depot₀ inp then ↑[atom r.lay.S (.sp i₁), atom r.lay.S (.sp i₂)] else 0) := by
        rw [add_assoc]; exact Multiset.le_add_left _ _
    _ ≤ _ := h
    _ ≤ _ := Multiset.le_add_right _ _

/-- The saved holdings of an exchange hold, title by title, what the grants hold. -/
lemma slotListSet_hold₀ {g : Fin k → List CakeSlot} {dep : Fin k} {bk : Fin k → CakeSlot}
    {H₁ H₂ X Y : CakeSlot} (hbk : ∀ t, bk t ∈ g t) (hH₁ : H₁ ∈ (g dep).erase (bk dep))
    (hH₂ : H₂ ∈ ((g dep).erase (bk dep)).erase H₁)
    (hX : X.toSet.Nonempty → X.toSet ⊆ H₁.toSet) (hY : Y.toSet.Nonempty → Y.toSet ⊆ H₂.toSet)
    (t : Fin k) :
    TK.slotListSet (OracleLastStep2.ownedHold (exHosts g dep bk H₁ H₂ X Y).base
      (exHosts g dep bk H₁ H₂ X Y).piece (exHosts g dep bk H₁ H₂ X Y).own₀ t) =
      TK.slotListSet (g t) := by
  have hp := exBaseOf_perm hbk hH₁ hH₂ t
  obtain ⟨-, hR₁⟩ := restAround_spec H₁ X hX
  obtain ⟨-, hR₂⟩ := restAround_spec H₂ Y hY
  rw [OracleDenseAuditG3.slotListSet_perm hp, OracleLastStep2.slotListSet_ownedHold]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, TK.slotListSet_cons, TK.slotListSet_append,
    exists_prop]
  have hb : (exHosts g dep bk H₁ H₂ X Y).base t = exBaseOf g dep bk H₁ H₂ t := rfl
  rw [hb]
  constructor
  · rintro (hz | ⟨i, hi, hz⟩)
    · exact Or.inr (Or.inr hz)
    · rcases i with t' | m
      · have ht : t' = t := hi
        subst ht
        left
        simpa [exHosts, OracleLastStep2.ExchangeHosts.piece] using hz
      · have ht : dep = t := hi
        subst ht
        right; left
        rw [ite_eq_left rfl]
        have hzH : z ∈ H₁.toSet ∨ z ∈ H₂.toSet := by
          fin_cases m
          · left; rw [← hR₁, TK.slotListSet_append]; exact Or.inl hz
          · left; rw [← hR₁, TK.slotListSet_append]; exact Or.inr hz
          · right; rw [← hR₂, TK.slotListSet_append]; exact Or.inl hz
          · right; rw [← hR₂, TK.slotListSet_append]; exact Or.inr hz
        simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty, Set.mem_union]
        exact hzH
  · rintro (hz | hz | hz)
    · exact Or.inr ⟨.inl t, rfl, by simpa [exHosts, OracleLastStep2.ExchangeHosts.piece] using hz⟩
    · split_ifs at hz with ht
      · subst ht
        simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty, Set.mem_union] at hz
        rcases hz with hz | hz
        · rw [← hR₁, TK.slotListSet_append] at hz
          rcases hz with hz | hz
          · exact Or.inr ⟨.inr 0, rfl, hz⟩
          · exact Or.inr ⟨.inr 1, rfl, hz⟩
        · rw [← hR₂, TK.slotListSet_append] at hz
          rcases hz with hz | hz
          · exact Or.inr ⟨.inr 2, rfl, hz⟩
          · exact Or.inr ⟨.inr 3, rfl, hz⟩
      · simp at hz
    · exact Or.inl hz

end ExchExit

section ExchExitSpec

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (exZ exBase gTable tailEntry Placement readCost)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam NarrowShape PlShape)
open LeanCubic.UpperBound.OracleDenseSmallEPay (exEta exLam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The exchange placement is valid** on an account held on the anchor alone. -/
lemma exchPlac_valid (hk : 0 < k) {acct : EnclosedAccount k} {R : CakeSlot}
    {g : Fin k → List CakeSlot} (hacct : acct.Valid V inp) (hE : acct.E = [tailEntry R])
    (hg : acct.grants = g) (hpos : ∀ a, 0 < inp.mval V a R.toSet) {dep : Fin k}
    {bk : Fin k → CakeSlot} {H₁ H₂ X Y : CakeSlot} (hbk : ∀ t, bk t ∈ g t)
    (hH₁ : H₁ ∈ (g dep).erase (bk dep)) (hH₂ : H₂ ∈ ((g dep).erase (bk dep)).erase H₁)
    (hX : X.toSet.Nonempty → X.toSet ⊆ H₁.toSet) (hY : Y.toSet.Nonempty → Y.toSet ⊆ H₂.toSet)
    (zv : Fin k → ℝ) :
    (exchPlac inp hk acct R (exHosts g dep bk H₁ H₂ X Y) zv).Valid V inp := by
  have hcov : SlotCover inp.W_slot g [R] := by
    have := hacct.cover; rw [hE, hg] at this; simpa [tailEntry] using this
  refine ⟨hacct, fun a => ?_, pwDisj_singleton R, ?_, ?_, ?_⟩
  · show 0 < TK.wslotEffVal (V (inp.reader a)) acct.E
    rw [hE, OracleDenseProp334.effVal_tail]; exact hpos a
  · show TK.slotListSet [R] = TK.wslotSet acct.E
    rw [hE]; simp [TK.wslotSet, tailEntry]
  · exact hcov.rest_subset
  · exact piecesValid_exch hcov hbk hH₁ hH₂ hX hY

/-- The broken home pairs of a restricted candidate. -/
noncomputable def ehOf (R_T : Finset (Fin k)) : Option (Fin k × Fin k) → Finset (Fin k)
  | none => ∅
  | some jh => if exCond R_T jh then {jh.1, jh.2} else ∅

lemma ehOf_card (R_T : Finset (Fin k)) (c : Option (Fin k × Fin k)) : (ehOf R_T c).card ≤ 2 := by
  rcases c with _ | jh
  · simp [ehOf]
  · show (if exCond R_T jh then ({jh.1, jh.2} : Finset (Fin k)) else ∅).card ≤ 2
    split_ifs
    · exact Finset.card_le_two
    · simp

lemma exOwnR_inl (Hs : OracleLastStep2.ExchangeHosts k) (R_T : Finset (Fin k))
    (c : Option (Fin k × Fin k)) (t : Fin k) (ht : t ∉ ehOf R_T c) :
    exOwnR Hs R_T c (.inl t) = t := by
  rcases c with _ | ⟨j, h⟩
  · rfl
  · show (if exCond R_T (j, h) then Hs.own₁ (j, h).1 (j, h).2 else Hs.own₀) (.inl t) = t
    split_ifs with hc
    · have ht' : ¬ (t = j ∨ t = h) := by
        intro h'
        apply ht
        show t ∈ (if exCond R_T (j, h) then {(j, h).1, (j, h).2} else ∅)
        rw [ite_eq_left hc]
        rcases h' with rfl | rfl <;> simp
      show (if t = j ∨ t = h then Hs.d else t) = t
      rw [ite_eq_right ht']
    · rfl

/-- `3 ≤ divSlotCap K j`. -/
lemma three_le_divSlotCap (K j : ℕ) : 3 ≤ divSlotCap K j := by
  unfold divSlotCap
  have : 1 ≤ 100 ^ (H_levels K + 1 - j) := Nat.one_le_pow _ _ (by norm_num)
  omega

end ExchExitSpec

section ExchExitMain

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (exZ exBase gTable tailEntry Placement readCost)
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam NarrowShape PlShape)
open LeanCubic.UpperBound.OracleDenseSmallEPay (exEta exLam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The queries of a placement paid from one slot, from the cost of reading its holdings. -/
lemma costNarrow_one {ι C : Type} [Fintype ι] [Fintype C] (hCw : C_w_f5_probe ≤ C_w)
    (hinp : inp.Valid j₀ V) {P : Placement k 2 ι C} (hpool : P.pool.length = 1)
    (hoth : P.others = [])
    (hread : ∀ c, (readCost inp (P.hold c) : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1)) :
    (OracleDenseNarrowPay.costNarrow inp P : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset C)
    ⟨P.c₀, Finset.mem_univ _⟩ fun c => readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    rw [hcmax]
    exact hread c
  have h0 := hread P.c₀
  have hcost : OracleDenseNarrowPay.costNarrow inp P = readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (2 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold OracleDenseNarrowPay.costNarrow; rw [hpool, hoth]; rfl
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) + (k + inp.activeEdges.card) := by
    unfold Placement.payQ; rw [hoth]; rfl
  rw [hcost, hpay]
  push_cast
  have hCw' : (6 * 10 ^ 10 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 6 * 10 ^ 10 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (6 * 10 ^ 10 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The exchange exit returns an outcome with `AuditPost`.** The account on the anchor is valid,
every row values the anchor positively and its reserve at most `8 t_F` times the anchor, and the
witness consists of two arms on whole special slots of the depot that the other row values
equally. A signal row `s`, linked to the other row, has an anchor of at most
`K_tax C_probe |v_s(X) - v_s(Y)|`, and the anchor covers `K_tax |v_a(X) - v_a(Y)|` in every row
linked to `s`. The readings `zv` are the signed differences on the anchor. -/
theorem exchExit_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ}
    (hF : F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 dem))
    {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    (hacct : (anchAcct inp.G (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR).Valid V inp)
    (hRpos : ∀ a, 0 < inp.mval V a
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet)
    (hcR : ∀ a, inp.mval V a (optSet (layReserve r.st dst)) ≤ 8 * tFund k *
      inp.mval V a ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet)
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) {X Y : CakeSlot}
    (hX : X.toSet.Nonempty → X.toSet ⊆ (atom r.lay.S (.sp i₁)).toSet)
    (hY : Y.toSet.Nonempty → Y.toSet ⊆ (atom r.lay.S (.sp i₂)).toSet)
    {r_o s : Fin k} (heq : inp.mval V r_o X.toSet = inp.mval V r_o Y.toSet)
    (hs : inp.mval V s ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet ≤
      KtaxF k * C_probe k * |inp.mval V s X.toSet - inp.mval V s Y.toSet|)
    (hsreach : (OracleDensePrelim.linkGraph inp).Reachable s r_o)
    (hzbd : ∀ a, (OracleDensePrelim.linkGraph inp).Reachable s a →
      KtaxF k * |inp.mval V a X.toSet - inp.mval V a Y.toSet| ≤
        inp.mval V a ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet)
    {zv : Fin k → ℝ}
    (hzv : ∀ a, zv a = (inp.mval V a Y.toSet - inp.mval V a X.toSet) /
      inp.mval V a ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
      (exchExit inp hk (anchAcct inp.G (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)
        ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR)
        (anchHosts r (anchGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)
          (depot₀ inp) i₁ i₂ X Y) zv) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hk2 : 2 ≤ k := hinp.two_le_k
  have hKk : K < 2 * k := hinp.K_lt
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd
  set g := anchGrants d G' xR with hg
  set R := d.anchor xR with hRdef
  set acct := anchAcct inp.G d G' xR with hacctdef
  set H₁ := atom r.lay.S (.sp i₁) with hH₁def
  set H₂ := atom r.lay.S (.sp i₂) with hH₂def
  set bk : Fin k → CakeSlot := fun t => atom r.lay.S (.home t 0) with hbkdef
  set Hs := anchHosts r g (depot₀ inp) i₁ i₂ X Y with hHs
  set P := exchPlac inp hk acct R Hs zv with hPdef
  obtain ⟨hbk, hH₁, hH₂⟩ := anch_exch_mem (steps := steps) (recut := recut) (hP := hP)
    (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR hi h₁ h₂
  have hE : acct.E = [tailEntry R] := rfl
  have hPv : P.Valid V inp := exchPlac_valid hk hacct hE rfl hRpos hbk hH₁ hH₂ hX hY zv
  -- the signed difference on the anchor
  have hzEq : ∀ a, exZ V inp [R] Hs a = zv a := by
    intro a; rw [hzv]; unfold exZ; rw [TK.slotListSet_singleton]; rfl
  have hzcls : ∀ x y, inp.cls x = inp.cls y → zv x = zv y := by
    intro x y hxy
    rw [← hzEq, ← hzEq]
    exact OracleDensePropBridge.exZ_cls V inp [R] Hs x y hxy
  have hzo : zv r_o = 0 := by rw [hzv, heq, sub_self, zero_div]
  have hKC : KtaxF k * C_probe k = (ypow k 1249)⁻¹ := by
    unfold KtaxF C_probe
    rw [← mul_inv, ← ypow_add' k (by norm_num : 1245 + 4 = 1249)]
  have hzs : ypow k 1249 ≤ |zv s| := by
    rw [hzv, abs_div, abs_of_pos (hRpos s), le_div_iff₀ (hRpos s), abs_sub_comm]
    rw [hKC] at hs
    have hy := ypow_pos hk 1249
    rw [inv_mul_eq_div, le_div_iff₀ hy] at hs
    linarith
  have hne : zv s ≠ zv r_o := by
    rw [hzo]; intro h; rw [h, abs_zero] at hzs; linarith [ypow_pos hk 1249]
  -- a good retained component
  have hgood : ∃ R_B R_T, RTGood inp zv R_B R_T := by
    obtain ⟨R_B, R_T, hret, hreachB, x, hx, y, hy, hb⟩ :=
      exists_retained_pair_reach hzcls hsreach hne
    rw [hzo, sub_zero] at hb
    have hxy : gEx k ≤ |zv x - zv y| := by
      unfold gEx
      rw [div_le_iff₀ hk0]
      nlinarith [abs_nonneg (zv x - zv y)]
    refine ⟨R_B, R_T, hret, ?_, fun a ha => ?_⟩
    · rcases le_total 0 (zv x - zv y) with h0 | h0
      · exact ⟨y, hy, x, hx, by rw [abs_of_nonneg h0] at hxy; exact hxy⟩
      · exact ⟨x, hx, y, hy, by rw [abs_of_nonpos h0] at hxy; linarith⟩
    · have h1 := hzbd a (hreachB a ha)
      have hKpos := KtaxF_pos hk
      rw [hzv, abs_div, abs_of_pos (hRpos a), div_le_iff₀ (hRpos a), abs_sub_comm]
      unfold KtaxF at h1
      have hy := ypow_pos hk 1245
      rw [inv_mul_eq_div, div_le_iff₀ hy] at h1
      linarith
  obtain ⟨R_B, hret, hrange, hzmax⟩ := chooseRT_spec hgood
  -- the payment
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have he_h : 0 ≤ ehEx r := by
    unfold ehEx; have := StockParams.e0_nonneg r.P r.lay.S.kind
    have := (tFund_pos hk).le; positivity
  obtain ⟨hηfl, hlamfl⟩ := OracleDenseSmallEPay.exchange_thresholds (K := K) hk2 hKk
    (gEx_pos hk).le he_h (exch_floor hr hk)
  have hint : ∀ (L : List CakeSlot) (Z H : CakeSlot) (i : Fin 8), H = atom r.lay.S (.sp i) →
      PwDisj (L ++ [Z]) → TK.slotListSet (L ++ [Z]) = H.toSet →
      ∀ a t, a ∈ inp.G.readers t ∨ a ∈ inp.G.readers Hs.d →
        |inp.mval V a (TK.slotListSet L) + inp.mval V a Z.toSet - inp.mval V a (Hs.bk t).toSet| ≤
          ehEx r / 4 * inp.mval V a (TK.slotListSet [R]) := by
    intro L Z H i hHi hpw hset a t ha
    have hsum : inp.mval V a (TK.slotListSet L) + inp.mval V a Z.toSet = inp.mval V a H.toSet := by
      rw [← hset, mval_append a (disj_lists fun T₁ hT₁ T₂ hT₂ =>
        (pwDisj_append_iff.mp hpw).2.2.mono_right (by
          rw [List.mem_singleton.mp hT₂]; rw [TK.slotListSet_singleton]) |>
          fun h => (Set.disjoint_of_subset_left (fun z hz => mem_sls.mpr ⟨T₁, hT₁, hz⟩) h)),
        TK.slotListSet_singleton]
    rw [hsum, hHi, TK.slotListSet_singleton]
    have h1 := home_pub_close hinp hr t i (a := a) ha
    have h2 := e0_C0_le hr dst a
    have h3 := hcR a
    have he0 := StockParams.e0_nonneg r.P r.lay.S.kind
    have htF := (tFund_pos hk).le
    have h4 : r.P.e0 r.lay.S.kind * inp.mval V a (optSet (layReserve r.st dst)) ≤
        r.P.e0 r.lay.S.kind * (8 * tFund k * inp.mval V a R.toSet) :=
      mul_le_mul_of_nonneg_left h3 he0
    unfold ehEx
    calc _ ≤ 5 * r.P.e0 r.lay.S.kind * inp.mval V a r.lay.S.C0.toSet := h1
      _ ≤ 5 * (r.P.e0 r.lay.S.kind * inp.mval V a (optSet (layReserve r.st dst))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 5 * (r.P.e0 r.lay.S.kind * (8 * tFund k * inp.mval V a R.toSet)) :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = _ := by ring
  obtain ⟨hR₁pw, hR₁set⟩ := restAround_spec H₁ X hX
  obtain ⟨hR₂pw, hR₂set⟩ := restAround_spec H₂ Y hY
  have hint₁ := hint (restAround H₁ X) X H₁ i₁ rfl hR₁pw hR₁set
  have hint₂ := hint (restAround H₂ Y) Y H₂ i₂ rfl hR₂pw hR₂set
  have hM₀ := hF.match_ret
  have hexB : exBase V inp [R] Hs = fun a l => gTable V inp acct.grants a l / inp.mval V a R.toSet := by
    funext a l
    unfold exBase gTable EnclosedLevelInput.score
    rw [TK.slotListSet_singleton]
    have := slotListSet_hold₀ (X := X) (Y := Y) hbk hH₁ hH₂ hX hY l
    simp only [EnclosedLevelInput.mval]
    rw [show (OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀ l) =
      OracleLastStep2.ownedHold (exHosts g (depot₀ inp) bk H₁ H₂ X Y).base
        (exHosts g (depot₀ inp) bk H₁ H₂ X Y).piece (exHosts g (depot₀ inp) bk H₁ H₂ X Y).own₀ l
      from rfl, this]
    rfl
  have ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp [R] Hs) d.M a ≤
      a_tol TK.A_trial k inp.j / k := by
    intro a
    rw [hexB]
    exact anchor_short hacct hE rfl hRpos a
  have hz : ∀ a ∈ R_B, |exZ V inp [R] Hs a| ≤ ypow k 1245 := fun a ha => by
    rw [hzEq]; exact hzmax a ha
  have ht0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  have hpays : P.Pays V inp hM := by
    refine exchange_pays_rd hinp hdense hroute hk hPv hM ?_ (C_star := TK.C_star_trial)
      (by unfold TK.C_star_trial; norm_num)
      (OracleDenseFineCycleStage.scaleConditions_inp hinp hdense) hret (gEx_pos hk)
      (by simpa only [hzEq] using hrange) rfl ?_ le_rfl he_h hint₁ hint₂ hηfl hlamfl hM₀ ht₀ hz ht0
      (ypow_pos hk 1245).le (exch_aff hinp hr)
    · rw [TK.slotListSet_singleton]
      have := ypow_le_one hk 40
      have := (hRpos inp.r_ref).le
      nlinarith
    · unfold exEta exLam
      have := gEx_pos hk
      positivity
  -- reading the holdings of every candidate
  have hpwHold : ∀ c, GrantsPW (P.hold c) := fun c =>
    ⟨fun t => OracleLastStep2.ownedHold_disj hPv.pieces _ t, OracleLastStep2.ownedHold_cross hPv.pieces _⟩
  have hfragHold : ∀ c (pay : Fin k → List CakeSlot), PayFam hk (stockOrder k) pay →
      GrantsPW (fun l => P.hold c l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => P.hold c l ++ pay l) :=
    fun c pay hpay hpw => frag_exchHold hh hpart hi h₁ h₂ X Y (ehOf (chooseRT inp zv) c)
      (ehOf_card _ c) (exOwnR Hs (chooseRT inp zv) c) (exOwnR_inl Hs _ c) hpay hpw
  have hread : ∀ c, (readCost inp (P.hold c) : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
    intro c
    have hfr := hfragHold c (fun _ => []) (OracleDenseFinePrelim.payFam_nil hk)
      (by simpa using hpwHold c)
    have h := sum_titleReaders_le_of_frag2 hinp hfr
    have e1 : readCost inp (P.hold c) =
        ∑ l, (P.hold c l ++ []).length * (titleReaders inp l).card := by
      unfold readCost titleReaders; simp
    rw [e1]
    have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
        21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
    linarith
  have hcost := costNarrow_one hCw hinp (P := P) rfl rfl hread
  -- the run
  have hspec := OracleDenseFinePrelim.runPlacementOrd_spec C_w hCw0 hinp hdense hPv rfl
    (stockOrder k).symm
  have hmap : RWTree.Spec V (fun out => AuditPost C_w V inp blk out)
      (OracleDenseNarrowPay.costNarrow inp P) (exchExit inp hk acct R Hs zv) := by
    unfold exchExit
    refine RWTree.Spec.map hspec fun o ho => ?_
    obtain ⟨hsem, hpaysImp, hshape, hElen⟩ := ho
    obtain ⟨out, rfl⟩ := hpaysImp hM hpays
    dsimp only
    obtain ⟨c, hc⟩ := hshape
    rw [Equiv.symm_symm] at hc
    refine ⟨hsem, ?_, fun acct' kind h => ?_⟩
    · have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
      unfold DenseOutFrag2
      cases out with
      | completed g' M => exact hc.elim
      | continued g' T G'' M' A' =>
          obtain ⟨pay, hpay, hg'⟩ := hc
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g'
          have hpwg : GrantsPW g' := hpwO
          rw [hg'] at hpwg ⊢
          exact hfragHold c pay hpay hpwg
      | earlyDivision acct'' kind' =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct''.grants
          have hpwg : GrantsPW acct''.grants := hpwO
          rcases hc with ⟨pay, hpay, hg'⟩ | hg'
          · rw [hg'] at hpwg ⊢
            exact hfragHold c pay hpay hpwg
          · rw [hg'] at hpwg ⊢
            exact frag_anchGrants hh hpart hpwg
      | discrepancy D i₁' i₂' => exact hc.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : P.acct.E.length = 1 := rfl
      rw [h2] at h1
      have h3 := three_le_divSlotCap K inp.j
      simp at h1
      omega
  refine (SpecDep.of_spec hmap).mono fun out q ⟨hpost, hq⟩ => ⟨?_, hpost⟩
  exact le_trans (by exact_mod_cast hq) hcost

end ExchExitMain

/-! ## Part 13: The runner, with the one-step extension of the anchor

`runProbeAndF5WithExits` runs the probe, marks the anchor at the demands, and finds the attaining
row `u₀`. If `u₀`'s demand is a signed transfer demand, its witness `w` (the probe's or an extra
one) decides the retained layout, `w.dst`, and the runner reads both arms in every row. A row of
the selected class (the rows linked to the witness's other row) whose difference of the arms does
not fit the anchor parent is a discrepancy. Otherwise the runner extends the anchor once, to cover
`K_tax |v_a(X) - v_a(Y)|` in the selected class, re-cutting only the rows whose demand grows, and
runs Section F.5 on the extended marks. After close shares on a small held chart it reads the
anchor, and the attaining row's signal is *funded* when `c_u ≤ t_F R_u`. A funded signal pays: the
exchange of Proposition 3.3.4 for a signed attainer, the auxiliary exit for an auxiliary demand,
and the private-price payment of Lemma D.1 otherwise. An unfunded signal goes to the calibrated
exit. -/

section Runner

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (tailEntry)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)

variable {n K k : ℕ}

/-- **A signed witness on two whole special slots of the depot of the retained layout `dst`**: the
arms `X ⊆ H₁ = sp i₁` and `Y ⊆ H₂ = sp i₂`, and the row `r_other` that values them equally. -/
structure ExWit (k : ℕ) where
  dst : Fin 2
  i₁ : Fin 8
  i₂ : Fin 8
  r_other : Fin k
  X : CakeSlot
  Y : CakeSlot

/-- The probe's witness: `X` in the working slot of its layout, `Y` in its spare host. -/
def probeWit (w : SignedRecutWit k) : ExWit k :=
  ⟨w.lay.rev, wI w.lay, spI w.lay, w.r_other, w.X, w.Y⟩

/-- **The exits of the runner.** -/
structure ExitCallbacks (n K k : ℕ) where
  /-- The auxiliary demand of each row. -/
  aux_p : Fin k → ℝ
  /-- An extra transfer demand of each row (such as a window demand), and its witness. -/
  extraD : Fin k → ℝ
  extraWit : Fin k → Option (ExWit k)
  /-- The retained layout when the attaining demand has no witness. -/
  defaultDst : Fin 2
  /-- The exit that pays a funded auxiliary demand of row `u`. -/
  runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  /-- The calibrated exit. -/
  runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)

/-- The demands of the rows. -/
noncomputable def demX (st : DensePrelimState n K k) (res : RecutProbeRes k)
    (cb : ExitCallbacks n K k) : Fin k → ℝ :=
  demOf st (DtOf res cb.extraD) cb.aux_p

/-- The witness of the attaining row, if its demand is a signed transfer demand. -/
noncomputable def witOf (st : DensePrelimState n K k) (res : RecutProbeRes k)
    (cb : ExitCallbacks n K k) (dem : Fin k → ℝ) (u : Fin k) : Option (ExWit k) :=
  if 0 < dem u ∧ cb.aux_p u ≠ dem u ∧ st.bErr u ≠ dem u then
    if cb.extraD u = dem u then cb.extraWit u
    else match res.wit u with
      | some w => some (probeWit w)
      | none => none
  else none

/-- The selected class: the rows linked to the witness's other row. -/
def InCls (inp : EnclosedLevelInput n K k) (w : ExWit k) (a : Fin k) : Prop :=
  (OracleDensePrelim.linkGraph inp).Reachable a w.r_other

/-- The signed differences of the arms in the selected class. -/
noncomputable def zExt (inp : EnclosedLevelInput n K k) (w : ExWit k) (xv yv : Fin k → ℝ)
    (a : Fin k) : ℝ :=
  if InCls inp w a then |xv a - yv a| else 0

/-- The extended transfer demand. -/
noncomputable def DtExt (inp : EnclosedLevelInput n K k) (res : RecutProbeRes k)
    (cb : ExitCallbacks n K k) (w : ExWit k) (xv yv : Fin k → ℝ) (a : Fin k) : ℝ :=
  max (DtOf res cb.extraD a) (zExt inp w xv yv a)

/-- **Extending the marks** to larger demands: a row whose demand grows cuts the anchor host
again, every other row keeps its mark. -/
noncomputable def extendMarks (inp : EnclosedLevelInput n K k) (A : CakeSlot) (Kt : ℝ)
    (dem dem' : Fin k → ℝ) (marks : Fin k → ℝ) : RWTree n (Fin k → ℝ) :=
  runFin k fun a => if dem a < dem' a then RWTree.askCut (inp.reader a) A.leftEnd (Kt * dem' a)
    else .pure (marks a)

/-- The account on the anchor, from the data of a close-shares outcome. -/
def anchGrantsOf (D : SmallEData k) : Fin k → List CakeSlot :=
  fun l => D.acct.grants l ++ if l = D.d.depot then D.d.retRest else []

def anchAcctOf (D : SmallEData k) : EnclosedAccount k :=
  ⟨anchGrantsOf D, [tailEntry D.R], D.acct.G_div, D.acct.M_acct⟩

/-- The discrepancy of an excessive difference of the arms in row `a`: the arm on which `a` and
the witness's other row differ more. -/
noncomputable def excDisc (sv : Fin k → ℝ) (w : ExWit k)
    (xv yv : Fin k → ℝ) (a : Fin k) : EnclosedLevelOutcome k :=
  if |yv a / sv a - yv w.r_other / sv w.r_other| ≤ |xv a / sv a - xv w.r_other / sv w.r_other| then
    .discrepancy w.X a w.r_other
  else .discrepancy w.Y a w.r_other

/-- **The stage after close shares.** Read the anchor, check that the held chart is small, test
the funding of the attaining row's signal, and call its exit. -/
noncomputable def smallEStageX (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (cb : ExitCallbacks n K k) (dem : Fin k → ℝ) (u : Fin k)
    (wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))) (d : F5Data k) (cV : Fin k → ℝ)
    (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot)
    (R : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
    if ∃ i, eStarX k * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i then
      .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
    else if ¬ (0 < dem u ∧ cV u ≤ tFund k * fR (inp.reader u)) then
      cb.runCal ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩
    else if hk : 0 < k then
      match wi with
      | some (w, xv, yv) =>
          exchExit inp hk (anchAcctOf ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩) R
            (anchHosts r (anchGrantsOf ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩)
              (depot₀ inp) w.i₁ w.i₂ w.X w.Y)
            (fun a => (yv a - xv a) / fR (inp.reader a))
      | none =>
          if cb.aux_p u = dem u then
            cb.runAux ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩ u
          else payOnAnchor inp hk (anchAcctOf ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩) R
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **Section F.5 on the marks**, with the retained layout `dst`. -/
noncomputable def afterMarksX (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ExitCallbacks n K k) (dem : Fin k → ℝ) (hk : 1 ≤ k) (marks : Fin k → ℝ) (dst : Fin 2)
    (wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))) : RWTree n (EnclosedLevelOutcome k) :=
  if hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst) then
    (readRestore inp ((recHeld (steps dst)).map TK.WeightedSlot.slot) (layReserve r.st dst)
        (fun _ => [])).bind fun oR =>
    (readRestore inp ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev)
        (fun _ => [])).bind fun oS =>
      (f5Rest inp (dataP inp r hk dst steps recut hP oR oS dem) (fun _ => none) marks).bind fun o =>
        match o with
        | .done out => .pure out
        | .smallCrops _ _ _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
        | .sharesClose acct held C R =>
            smallEStageX inp r cb dem (topOf hk dem marks) wi
              (dataP inp r hk dst steps recut hP oR oS dem)
              (fun a => oR.fC (inp.reader a)) acct held C R
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **Section F.5 after the probe**, with the one-step extension of the anchor. -/
noncomputable def afterProbeX (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : ExitCallbacks n K k) (res : RecutProbeRes k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    (markDem inp r.st.anchorHost (KtaxF k) (demX st res cb)).bind fun marks =>
      match witOf st res cb (demX st res cb) (topOf hk (demX st res cb) marks) with
      | none => afterMarksX inp r steps recut cb (demX st res cb) hk marks cb.defaultDst none
      | some w =>
          (OracleDenseProp334.readBank inp [w.X]).bind fun xv =>
          (OracleDenseProp334.readBank inp [w.Y]).bind fun yv =>
            if hbad : ∃ a, InCls inp w a ∧
                Fm k * r.full.sv a / (200 * k) < KtaxF k * |xv a - yv a| then
              .pure (excDisc r.full.sv w xv yv hbad.choose)
            else
              (extendMarks inp r.st.anchorHost (KtaxF k) (demX st res cb)
                  (demOf st (DtExt inp res cb w xv yv) cb.aux_p) marks).bind fun marks' =>
                afterMarksX inp r steps recut cb (demOf st (DtExt inp res cb w xv yv) cb.aux_p) hk
                  marks' w.dst (some (w, xv, yv))
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **The probe and Section F.5 on the recut grants, with the payment exits.** -/
noncomputable def runProbeAndF5WithExits (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ExitCallbacks n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runF5RecutProbe inp st ext (spareHost r) steps recut).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr res => afterProbeX inp r st steps recut cb res

end Runner

/-! ## Part 14: The private-price exit, the validity of the exits, and the extended marks -/

section FitExit

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (tailEntry readCost gTable)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam NarrowShape)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The private-price exit of Lemma D.1.** On the account on the anchor, if the fit error of a
class in units of the anchor is at least `k N^{-2000}`, the payment from the anchor returns an
outcome with `AuditPost` within `(4/64)` of the level budget. -/
theorem fitExit_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    (hacct : (anchAcct inp.G (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR).Valid V inp)
    (hRpos : ∀ a, 0 < inp.mval V a
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet)
    (c : Fin inp.numCls)
    (hb : (k : ℝ) * ypow k 2000 ≤ r.full.sv (inp.clsRep c) /
      inp.mval V (inp.clsRep c) ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR).toSet *
      (OracleDenseStockPrelim.fitC inp r.full.sv c).b) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
      (payOnAnchor inp hk (anchAcct inp.G (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)
        ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchor xR)) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd
  set acct := anchAcct inp.G d G' xR with hacctdef
  have hE : acct.E = [tailEntry (d.anchor xR)] := rfl
  have hcomp := fitPlan_exists hinp hdense hacct hE rfl hRpos hr.sv_eq c hb
  have hspec := payOnAnchor_spec C_w hCw0 hinp hdense hk hacct hE hRpos hcomp
  -- the grants
  have hpwA : GrantsPW acct.grants := GrantsPW.ofSetCover
    (OracleDenseAuditG3.SetCover.ofSlotCover hacct.cover)
  have hfragA : DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants :=
    frag_anchGrants hh hpart hpwA
  have hread : (readCost inp acct.grants : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
    have h := sum_titleReaders_le_of_frag2 hinp hfragA
    have e1 : readCost inp acct.grants =
        ∑ l, (acct.grants l).length * (titleReaders inp l).card := by
      unfold readCost titleReaders; rfl
    rw [e1]
    have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
        21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
    linarith
  have hcost : (payOnAnchorCost inp acct : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
    have hA1 := OracleDenseF1Complete.one_le_A hinp
    have hkA := OracleDenseF1Complete.k_le_A hinp
    have hact := OracleDenseF1Complete.active_le_A hinp
    unfold payOnAnchorCost
    push_cast
    have hCw' : (6 * 10 ^ 10 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; linarith
    have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    rw [levelWorkBudget_eq_budgetA]
    have hA0 : 0 ≤ A := by linarith
    have h1 : 6 * 10 ^ 10 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
      have : (6 * 10 ^ 10 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hA0
    nlinarith
  refine (SpecDep.of_spec hspec).mono fun out q ⟨⟨hsem, hshape, hElen⟩, hq⟩ =>
    ⟨le_trans (by exact_mod_cast hq) hcost, hsem, ?_, fun acct' kind h => ?_⟩
  · have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
    unfold DenseOutFrag2
    cases out with
    | completed g' M => exact hshape.elim
    | continued g' T G'' M' A' =>
        obtain ⟨pay, hpay, hg'⟩ := hshape
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g'
        have hpwg : GrantsPW g' := hpwO
        rw [hg'] at hpwg ⊢
        exact frag_anchGrants_pay hh hpart hpay hpwg
    | earlyDivision acct'' kind' =>
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct''.grants
        have hpwg : GrantsPW acct''.grants := hpwO
        rcases hshape with ⟨pay, hpay, hg'⟩ | hg'
        · rw [hg'] at hpwg ⊢
          exact frag_anchGrants_pay hh hpart hpay hpwg
        · rw [hg'] at hpwg ⊢
          exact frag_anchGrants hh hpart hpwg
    | discrepancy D i₁ i₂ => exact hshape.elim
  · exact (hElen acct' kind h).trans (three_le_divSlotCap K inp.j)

end FitExit

section RunnerValid

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)

variable {n K k : ℕ}

/-- **What a witness of a signed demand `D` of row `i` guarantees**: two distinct whole special
slots at the depot of the retained layout hold the arms, the other row values the arms equally
and is linked to `i`, and `D` is at most `C_probe` times `i`'s difference of the arms. -/
structure ExWit.OK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (i : Fin k) (D : ℝ) (w : ExWit k) : Prop where
  h₁ : HostIdx w.dst w.i₁
  h₂ : HostIdx w.dst w.i₂
  hi : w.i₁ ≠ w.i₂
  hX : w.X.toSet.Nonempty → w.X.toSet ⊆ (atom r.lay.S (.sp w.i₁)).toSet
  hY : w.Y.toSet.Nonempty → w.Y.toSet ⊆ (atom r.lay.S (.sp w.i₂)).toSet
  heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet
  reach : (OracleDensePrelim.linkGraph inp).Reachable i w.r_other
  mult : D ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|

/-- **What an exit may use after close shares on a small held chart**: the context of the bridge,
the probe's guarantees, `F5Hyp` for the audit data with the demands `dem`, the guarantees of the
share stage with its rebalancing certificate, exact readings of the reserve and the anchor, and
that every row keeps at most `e_*` of the account on the held chart. -/
structure XCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (res : RecutProbeRes k) (dem : Fin k → ℝ) (D : SmallEData k) : Prop where
  ctx : BridgeCtx C_w j₀ V inp r st ext steps recut
  probe : res.Valid V inp st ext (spareHost r) steps recut
  hyp : F5Hyp V inp D.d
  dem_eq : D.d.demand = dem
  data : ∃ (hk : 1 ≤ k) (dst : Fin 2) (hP : IsConsecutiveShellPartition hk
      (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)) (sR sS c0 : Fin k → ℝ),
    D.d = mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  sem : F5Outcome.Sem C_w V inp (.sharesClose D.acct D.held D.C D.R)
  extra : F5Extra V inp D.d (.sharesClose D.acct D.held D.C D.R)
  reb : RebLeaf V inp D.d (.sharesClose D.acct D.held D.C D.R)
  cV_eq : ∀ a, D.cV a = inp.mval V a (optSet D.C)
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  smallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.d.E ≤ eStarX k * D.acct.effVal V inp i

/-- **The validity of the callbacks**: the auxiliary and extra demands fit the anchor parent, a
positive extra demand has a witness, and the auxiliary and calibrated exits return outcomes with
`AuditPost` within `(4/64)` of the level budget whenever the runner calls them. -/
structure ExitCallbacks.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ExitCallbacks n K k) : Prop where
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_wit : ∀ i, 0 < cb.extraD i → ∃ w, cb.extraWit i = some w ∧ w.OK V inp r i (cb.extraD i)
  aux_spec : ∀ res dem u (D : SmallEData k), XCtx C_w j₀ V inp r st ext steps recut res dem D →
    0 < dem u → D.RV u = KtaxF k * dem u → D.cV u ≤ tFund k * D.RV u → cb.aux_p u = dem u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runAux D u)
  cal_spec : ∀ res dem (D : SmallEData k), XCtx C_w j₀ V inp r st ext steps recut res dem D →
    (∀ a, KtaxF k * dem a ≤ 4 / tFund k * D.cV a) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runCal D)

/-- **What the runner needs**: the hypotheses of the bridge (`RunHyp`), the route of the call for
the charging of Proposition 3.3.4, that the children's classes are linked rows, and that the
compression error is the fit error alone (`OracleDenseSmallEPay.zeroMErrStage`). -/
structure RunHypX (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  run : RunHyp C_w j₀ V inp blk r st ext steps recut
  route : inp.j = 1 ∨
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
    OracleEncBotFull.ActivePublicNotRetained K inp
  child_link : ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (rch st a i)
  fit_bErr : ∀ i, st.bErr i ≤ r.full.sv i * (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The route of a dense level from the facts of the depth recursion
(`OracleDenseMasterV2.DenseLevelStepRunner`): `ActivePublicNotRetained` below the root, a sparse
graph at the root. -/
lemma route_of_master (hinp : inp.Valid j₀ V)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hsp : j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    inp.j = 1 ∨ (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp := by
  rcases lt_or_eq_of_le hinp.j₀_le with h | h
  · exact Or.inr (Or.inr (hpub h))
  · exact Or.inr (Or.inl (hsp h))

/-- **The probe's witness is a witness on the depot's special slots.** -/
theorem probeWit_ok (hh : RunHypX C_w j₀ V inp blk r st ext steps recut) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) {i : Fin k} (hpos : 0 < res.D_tr i) :
    ∃ w, res.wit i = some w ∧ (probeWit w).OK V inp r i (res.D_tr i) := by
  obtain ⟨w, hw, hro, -, hX, hY, -, heq, hmult⟩ := hres.wit_spec i hpos
  have hr := hh.run.ready
  have hW : (st.layout w.lay).child.W_slot = atom r.lay.S (.sp (wI w.lay)) := by
    rw [hh.run.same.W_slot w.lay, hr.W_slot w.lay]
  refine ⟨w, hw, ⟨?_, ?_, ?_, fun _ => ?_, fun _ => ?_, heq, ?_, hmult⟩⟩
  · show wI w.lay ∈ [wO w.lay.rev, tO w.lay.rev, 2, 3, 7]
    generalize w.lay = a
    fin_cases a <;> decide
  · show spI w.lay ∈ [wO w.lay.rev, tO w.lay.rev, 2, 3, 7]
    generalize w.lay = a
    fin_cases a <;> decide
  · exact (spI_ne_wI w.lay).symm
  · show w.X.toSet ⊆ (atom r.lay.S (.sp (wI w.lay))).toSet
    rw [← hW]; exact hX
  · exact hY
  · show (OracleDensePrelim.linkGraph inp).Reachable i w.r_other
    rw [hro]; exact hh.child_link w.lay i

end RunnerValid

section SmallEStageSpec

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (tailEntry)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- What the runner knows of a signed witness that it hands to the close-shares stage: the
witness is on the depot's special slots of the retained layout, the readings of the arms are
exact, and a signal row linked to the other row is covered by the anchor `R`, which covers the
difference of the arms in every row linked to it. -/
structure WiSome (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (dem : Fin k → ℝ) (dst : Fin 2) (R : CakeSlot) (w : ExWit k)
    (xv yv : Fin k → ℝ) : Prop where
  dst_eq : w.dst = dst
  h₁ : HostIdx w.dst w.i₁
  h₂ : HostIdx w.dst w.i₂
  hi : w.i₁ ≠ w.i₂
  hX : w.X.toSet.Nonempty → w.X.toSet ⊆ (atom r.lay.S (.sp w.i₁)).toSet
  hY : w.Y.toSet.Nonempty → w.Y.toSet ⊆ (atom r.lay.S (.sp w.i₂)).toSet
  heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet
  xv_eq : ∀ a, xv a = inp.mval V a w.X.toSet
  yv_eq : ∀ a, yv a = inp.mval V a w.Y.toSet
  sig : ∃ s, (OracleDensePrelim.linkGraph inp).Reachable s w.r_other ∧
    inp.mval V s R.toSet ≤ KtaxF k * C_probe k * |inp.mval V s w.X.toSet - inp.mval V s w.Y.toSet| ∧
    ∀ a, (OracleDensePrelim.linkGraph inp).Reachable s a →
      |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| ≤ dem a

/-- `k N^{-2000} ≤ N^{-1245}`. -/
lemma floor_le_tax (hk : 1 ≤ k) : (k : ℝ) * ypow k 2000 ≤ ypow k 1245 := by
  have e : ypow k 2000 = ypow k 1245 * ypow k 1 * ypow k 754 := by
    rw [← ypow_add' k (rfl : 1245 + 1 = 1246), ← ypow_add' k (by norm_num : 1246 + 754 = 2000)]
  have hky : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have h1 := ypow_le_one hk 754
  have h0 := (ypow_pos hk 1245).le
  rw [e]
  have : (k : ℝ) * (ypow k 1245 * ypow k 1 * ypow k 754) =
      ypow k 1245 * ((k : ℝ) * ypow k 1) * ypow k 754 := by ring
  rw [this, hky]
  nlinarith [(ypow_pos hk 754).le]

/-- **The close-shares stage.** Within `k` readings of the anchor and `(4/64)` of the level
budget, every outcome has `AuditPost`: a significant held chart contradicts the probe, an
unfunded signal leaves every demand below `4 / t_F` times its reserve, and a funded signal pays
by the exchange, the auxiliary exit or the private-price payment. -/
theorem smallEStageX_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut)
    {Dt : Fin k → ℝ} (hDt : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)))
    (hF : F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p)))
    {marks : Fin k → ℝ}
    (hmd : ∀ a, MarkOK V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p))
      a (marks a))
    {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot}
    {R : CakeSlot}
    (hosem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hext : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p))
      (.sharesClose acct held C R))
    (hreb : RebLeaf V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p))
      (.sharesClose acct held C R))
    (hRtop : R = (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p)).anchor
      (marks (topOf hk (demOf st Dt cb.aux_p) marks)))
    {wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))}
    (hwiS : ∀ w xv yv, wi = some (w, xv, yv) → WiSome V inp r (demOf st Dt cb.aux_p) dst R w xv yv)
    (hwiN : wi = none → 0 < demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) ≠
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      st.bErr (topOf hk (demOf st Dt cb.aux_p) marks) =
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks)) :
    SpecDep V (fun out q => ∃ m₄ m₅ : ℕ, q = m₄ + m₅ ∧ m₄ ≤ k ∧
        (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ AuditPost C_w V inp blk out)
      (smallEStageX inp r cb (demOf st Dt cb.aux_p) (topOf hk (demOf st Dt cb.aux_p) marks) wi
        (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p)) c0 acct held C R) := by
  have hh0 := hh.run
  have hc := hh0.ctx
  have hinp := hh0.inp_valid
  have hr := hh0.ready
  have hdense := hh0.dense
  have hCw0 : 0 ≤ C_w := hh0.hCw
  set dem := demOf st Dt cb.aux_p with hdem_def
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set u := topOf hk dem marks with hu_def
  have htop : anchorTop d marks = u := rfl
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  unfold smallEStageX
  refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
  have hext' := hext
  have hreb' := hreb
  obtain ⟨-, -, -, -, hheld, hC, -, hRdem⟩ := hext
  obtain ⟨G', xR, hrb, hacct, hRR⟩ := hreb
  have hpart := hrb.part
  have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
    intro i
    rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
    rfl
  have hpos := hosem.2.2.1
  have hshare := hosem.2.2.2
  obtain ⟨-, hupos, hnone⟩ := anchor_facts hF hmd
  rw [htop] at hupos hnone
  have hk' : 1 ≤ k := hk
  have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
      eStarX k * acct.effVal V inp i),
      XCtx C_w j₀ V inp r st ext steps recut res dem ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ :=
    fun hsmall =>
      { ctx := hc
        probe := hres
        hyp := hF
        dem_eq := rfl
        data := ⟨hk, dst, hP, sR, sS, c0, rfl⟩
        sem := hosem
        extra := hext'
        reb := hreb'
        cV_eq := fun a => by
          show c0 a = inp.mval V a (optSet C)
          rw [hc0 a, hC]; rfl
        RV_eq := hfR
        smallE := hsmall }
  have hpost0 : ∀ (out : EnclosedLevelOutcome k) (m₅ : ℕ), (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      AuditPost C_w V inp blk out →
      ∃ m₄' m₅' : ℕ, m₄ + m₅ = m₄' + m₅' ∧ m₄' ≤ k ∧
        (m₅' : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ AuditPost C_w V inp blk out :=
    fun out m₅ h5 hp => ⟨m₄, m₅, rfl, hm₄, h5, hp⟩
  have hU' : ∀ i, d.sRec i = TK.wslotEffVal (V (inp.reader i)) d.E := hF.sRec
  by_cases hsig : ∃ i, eStarX k * (d.sRec i + c0 i + fR (inp.reader i)) < d.sRec i
  · -- a significant held chart contradicts the probe
    rw [ite_eq_left hsig]
    exfalso
    obtain ⟨i, hi⟩ := hsig
    refine sharesClose_sig_false_probe hc hres hDt hk dst hP (le_refl (ypow k 996))
      (ypow_le_one hk 996) hosem hext' ⟨i, ?_⟩
    show ypow k 996 * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
    rw [hU i, ← hF.sRec i]
    exact hi
  rw [ite_eq_right hsig]
  push Not at hsig
  have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤ eStarX k * acct.effVal V inp i := by
    intro i; rw [hU i, ← hF.sRec i]; exact hsig i
  have hgt := gGap_le_tFund hk
  have he8 : eStarX k ≤ 1 / 8 := (eStarX_le hk).trans (by norm_num)
  have ht8 : tFund k ≤ 1 / 8 := (tFund_le hk).trans (by norm_num)
  have htF := tFund_pos hk
  have hs0 : ∀ a, 0 ≤ d.sRec a := fun a => by rw [hU' a]; exact hF.held.effVal_nonneg hk _
  have hcv0 : ∀ a, 0 ≤ c0 a := fun a => by rw [hc0 a]; exact mval_nonneg a _
  have hR0 : ∀ a, 0 ≤ fR (inp.reader a) := fun a => by rw [hfR a]; exact mval_nonneg a _
  have hUa : ∀ a, 0 < d.sRec a + c0 a + fR (inp.reader a) := fun a => by rw [← hU a]; exact hpos a
  have hsh : ∀ a b, |fR (inp.reader a) / (d.sRec a + c0 a + fR (inp.reader a)) -
        fR (inp.reader b) / (d.sRec b + c0 b + fR (inp.reader b))| < gGap k ∧
      |c0 a / (d.sRec a + c0 a + fR (inp.reader a)) -
        c0 b / (d.sRec b + c0 b + fR (inp.reader b))| < gGap k := by
    intro a b
    have h2 := (hshare a b).2.1
    have h3 := (hshare a b).2.2
    rw [← hfR a, ← hfR b, hU a, hU b] at h3
    rw [hU a, hU b] at h2
    have hca : inp.mval V a (optSet C) = c0 a := by rw [hc0, hC]; rfl
    have hcb : inp.mval V b (optSet C) = c0 b := by rw [hc0, hC]; rfl
    rw [hca, hcb] at h2
    exact ⟨h3, h2⟩
  have hsle : ∀ a, d.sRec a ≤ eStarX k * (d.sRec a + c0 a + fR (inp.reader a)) := hsig
  by_cases hunf : ¬ (0 < dem u ∧ c0 u ≤ tFund k * fR (inp.reader u))
  · rw [ite_eq_left hunf]
    refine (hcb.cal_spec res dem _ (hctx hsmall) fun a => ?_).mono fun out m₅ ⟨h5, hp⟩ =>
      hpost0 out m₅ h5 hp
    show KtaxF k * dem a ≤ 4 / tFund k * c0 a
    have hRa : KtaxF k * dem a ≤ fR (inp.reader a) := by
      rw [hfR a]; exact hRdem a
    by_cases hdu : 0 < dem u
    · have hunf' : tFund k * fR (inp.reader u) < c0 u := by
        by_contra hc'
        exact hunf ⟨hdu, by push Not at hc'; linarith⟩
      have h := unfunded_row he8 htF ht8 hgt (hUa a) (hUa u) rfl (hR0 u) (hsle u)
        (hsh a u).1 (hsh a u).2 hunf'
      rw [div_mul_eq_mul_div, le_div_iff₀ htF]
      nlinarith
    · -- no positive demand
      have hno : ¬ ∃ a, 0 < dem a := fun hex => hdu (hupos hex).1
      push Not at hno
      have h0 : dem a = 0 := le_antisymm (hno a) (by
        show 0 ≤ demOf st Dt cb.aux_p a
        exact (hcb.aux_nonneg a).trans (le_demOf_aux a))
      rw [h0, mul_zero]
      have := hcv0 a
      positivity
  · -- a funded signal pays
    rw [ite_eq_right hunf]
    push Not at hunf
    obtain ⟨hdu, hfund⟩ := hunf
    have hk0 : 0 < k := hk
    rw [dite_eq_left hk0]
    have hex : ∃ a, 0 < dem a := ⟨u, hdu⟩
    have hRu : fR (inp.reader u) = KtaxF k * dem u := by
      rw [hfR u, hRtop]; exact (hupos hex).2
    have hrow := fun a => funded_row he8 htF.le ht8 hgt (hUa a) (hUa u) rfl (hs0 a) (hs0 u)
      (hcv0 u) (hsle a) (hsle u) (hsh a u).1 (hsh a u).2 hfund
    have hRpos : ∀ a, 0 < inp.mval V a (d.anchor xR).toSet := fun a => by
      rw [← hRR, ← hfR a]; have := (hrow a).1; have := hUa a; linarith
    have hcR : ∀ a, inp.mval V a (optSet (layReserve r.st dst)) ≤
        8 * tFund k * inp.mval V a (d.anchor xR).toSet := fun a => by
      rw [← hc0 a, ← hRR, ← hfR a]; exact (hrow a).2.1
    -- the account on the anchor is valid
    have hpwE : (d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
      have := hF.cover.rest_pw
      unfold F5Data.retRest at this
      exact (pwDisj_append_iff.mp this).1
    have hacctA : (anchAcct inp.G d G' xR).Valid V inp := by
      refine anchAcct_valid hF hinp hdense hrb (fun a => by rw [← hRR]; exact hRdem a) fun a => ?_
      have hα := atol_ge hinp
      have hα1 : a_tol TK.A_trial k inp.j / k ≤ 1 := by
        have h1 := OracleDensePayPlan.a_tol_le hk inp.j
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h2 := a_tol_nonneg hk TK.A_trial inp.j
        rw [div_le_one (by linarith)]; nlinarith
      have hEf : ypow k 84 * ePh V inp d a ≤ TK.wslotEffVal (V (inp.reader a)) d.E := by
        have := (TK.wslotEffVal_bounds (V (inp.reader a)) hpwE (r_star := ypow k 84)
          (fun e he => by rw [← floor_eq]; exact hF.held.residual_floor e he)
          (fun e he => OracleDenseProp334.residual_le_one (hF.held.refund_nonneg e he))).1
        exact this
      have hsr : TK.wslotEffVal (V (inp.reader a)) d.E ≤ 4 * eStarX k * inp.mval V a (d.anchor xR).toSet := by
        rw [← hU' a, ← hRR, ← hfR a]; exact (hrow a).2.2
      have hcr : inp.mval V a (optSet d.C) ≤ 8 * tFund k * inp.mval V a (d.anchor xR).toSet := hcR a
      have := anchRoom_of hk hα hα1 (hF.held.effVal_nonneg hk _) (mval_nonneg a _)
        (mval_nonneg a _) hsr hcr hEf
      have e : a_tol TK.A_trial k inp.j / k / 2 = a_tol TK.A_trial k inp.j / k / 2 := rfl
      linarith
    have hDacct : anchAcctOf ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ =
        anchAcct inp.G d G' xR := by
      rw [hacct, hRR]; rfl
    have hDgr : anchGrantsOf ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ =
        anchGrants d G' xR := by
      rw [hacct]; rfl
    rcases hw : wi with _ | ⟨w, xv, yv⟩
    · -- no witness: the auxiliary exit or the private-price payment
      dsimp only
      split_ifs with haux
      · refine (hcb.aux_spec res dem u _ (hctx hsmall) hdu hRu (by
          show c0 u ≤ tFund k * fR (inp.reader u); exact hfund) haux).mono
          fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
      · have hbE := hwiN hw hdu haux
        rw [hDacct, hRR]
        have hfl : (k : ℝ) * ypow k 2000 ≤ r.full.sv (inp.clsRep (inp.cls u)) /
            inp.mval V (inp.clsRep (inp.cls u)) (d.anchor xR).toSet *
            (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b := by
          have hsv : r.full.sv (inp.clsRep (inp.cls u)) = r.full.sv u := by
            rw [hr.sv_eq, hr.sv_eq]; exact (OracleDensePayPlan.mval_cls hinp rfl _).symm
          have hRc : inp.mval V (inp.clsRep (inp.cls u)) (d.anchor xR).toSet =
              inp.mval V u (d.anchor xR).toSet := (OracleDensePayPlan.mval_cls hinp rfl _).symm
          rw [hsv, hRc]
          have hRu' : inp.mval V u (d.anchor xR).toSet = KtaxF k * st.bErr u := by
            rw [← hRR, ← hfR u, hRu, hbE]
          have hb := hh.fit_bErr u
          have hpb : 0 < st.bErr u := by rw [hbE]; exact hdu
          have hK := KtaxF_pos hk
          rw [hRu', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h1 := floor_le_tax hk
          have h2 : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
          calc (k : ℝ) * ypow k 2000 * (KtaxF k * st.bErr u)
              ≤ ypow k 1245 * (KtaxF k * st.bErr u) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = st.bErr u := by rw [← mul_assoc, mul_comm (ypow k 1245), h2, one_mul]
            _ ≤ _ := by linarith
        exact (fitExit_spec hCw hh0 hpart hacctA hRpos (inp.cls u) hfl).mono
          fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
    · -- a signed witness: the exchange
      have hW := hwiS w xv yv hw
      obtain ⟨hdst, h₁, h₂, hi, hX, hY, heq, hxv, hyv, s, hsr, hsig₁, hcov⟩ := hW
      subst hdst
      dsimp only
      rw [hDacct, hDgr, hRR]
      rw [hRR] at hsig₁
      refine (exchExit_spec hCw hh0 hh.route hF hpart hacctA hRpos hcR hi h₁ h₂ hX hY heq hsig₁ hsr
        (fun a ha => ?_) (fun a => ?_)).mono fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
      · have h1 := hcov a ha
        have h2 := hRdem a
        rw [hRR] at h2
        have hK := KtaxF_pos hk
        exact (mul_le_mul_of_nonneg_left h1 hK.le).trans h2
      · show (yv a - xv a) / fR (inp.reader a) = _
        rw [hxv, hyv, hfR a, hRR]

end SmallEStageSpec

section AfterMarksSpec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **Section F.5 on the marks.** With the marks of demands `demOf st Dt aux` that fund the probe's
transfer demand and fit the anchor parent, the rest of the stage on the retained layout `dst`
returns an outcome with `AuditPost`, and with the `k` cuts of a marking it fits `(10/64)` of the
level budget. -/
theorem afterMarksX_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut)
    {Dt : Fin k → ℝ} (hDt : ∀ i, res.D_tr i ≤ Dt i) (hDt0 : ∀ i, 0 ≤ Dt i)
    (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hk : 1 ≤ k) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demOf st Dt cb.aux_p) a (marks a))
    (dst : Fin 2) {wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))}
    (hwiS : ∀ w xv yv, wi = some (w, xv, yv) → WiSome V inp r (demOf st Dt cb.aux_p) dst
      (r.st.anchorHost.prefixAt (marks (topOf hk (demOf st Dt cb.aux_p) marks))) w xv yv)
    (hwiN : wi = none → 0 < demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) ≠
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      st.bErr (topOf hk (demOf st Dt cb.aux_p) marks) =
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks)) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarksX inp r steps recut cb (demOf st Dt cb.aux_p) hk marks dst wi) := by
  have hh0 := hh.run
  have hc := hh0.ctx
  have hinp := hh0.inp_valid
  have hr := hh0.ready
  have hdense := hh0.dense
  have hCw0 : 0 ≤ C_w := hh0.hCw
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  set dem := demOf st Dt cb.aux_p with hdem_def
  set u := topOf hk dem marks with hu_def
  have hP := OracleDenseF5Recut.shellByPos_part hr hk dst
  unfold afterMarksX
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  have hElen := hh0.children.Elen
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
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc ((ProbeShort.of_probe hk hres).mono hDt) hDt0
    hDtfit hcb.aux_le hk dst hP hsR hsS hc0
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = u := rfl
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (f5Rest_spec C_w hCw0 hF hinp hdense hmd)
    (f5Rest_reb hF hinp hmd))).bind fun o m₃ ⟨⟨⟨⟨hosem, hoext⟩, hleaf⟩, hreb⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  -- the cost
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := OracleDenseF5Recut.f5Recut_cost_le hCw' hinp hdense (m₃ := k + m₃)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 h5
    have e : k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) = m₁ + (m₂ + ((k + m₃) + (m₄ + m₅))) := by omega
    rw [e]; exact h
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hh0.fragOK dst hk hP sR sS c0 _ out hoext hosem,
        fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (hlenC dst) (hlenC dst.rev)
          acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false_probe hc hres hDt hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      have hRtop : R = d.anchor (marks u) := hleaf acct held C R rfl
      refine (smallEStageX_spec hCw hh hcb hres hDt hk hsR hc0 hF hmd hosem hoext hreb hRtop
        (fun w xv yv hw => ?_) hwiN).mono fun out q ⟨m₄, m₅, hq, h4, h5, hp⟩ =>
          ⟨by rw [hq]; exact hcost m₄ m₅ h4 h5, hp⟩
      rw [hRtop]
      exact hwiS w xv yv hw

end AfterMarksSpec

section ExtendFacts

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The extended demand is the larger of the demand and the class's difference of the arms. -/
lemma demExt_eq (st : DensePrelimState n K k) (res : RecutProbeRes k) (cb : ExitCallbacks n K k)
    (w : ExWit k) (xv yv : Fin k → ℝ) (a : Fin k) :
    demOf st (DtExt inp res cb w xv yv) cb.aux_p a = max (demX st res cb a) (zExt inp w xv yv a) := by
  unfold demOf DtExt demX demOf
  rw [max_comm (max (max (DtOf res cb.extraD a) (zExt inp w xv yv a)) (st.bErr a)) (cb.aux_p a),
    max_comm (max (max (DtOf res cb.extraD a) (st.bErr a)) (cb.aux_p a)) (zExt inp w xv yv a)]
  simp only [max_comm, max_left_comm, max_assoc]

/-- **The extended marks** record the extended demands, and keep the mark of every row whose
demand does not grow. -/
lemma extendMarks_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (A : CakeSlot)
    {Kt : ℝ} (hKt : 0 ≤ Kt) {dem dem' : Fin k → ℝ} (hle : ∀ a, dem a ≤ dem' a)
    (h0 : ∀ a, 0 ≤ dem a) (hhost : ∀ a, Kt * dem' a ≤ inp.mval V a A.toSet) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp A Kt dem a (marks a)) :
    RWTree.Spec V (fun marks' => (∀ a, MarkOKD V inp A Kt dem' a (marks' a)) ∧
        ∀ a, ¬ dem a < dem' a → marks' a = marks a) k
      (extendMarks inp A Kt dem dem' marks) := by
  have hrun := spec_runFin (V := V) k
    (fun a x => MarkOKD V inp A Kt dem' a x ∧ (¬ dem a < dem' a → x = marks a)) (fun _ => 1)
    (fun a => if dem a < dem' a then RWTree.askCut (inp.reader a) A.leftEnd (Kt * dem' a)
      else .pure (marks a)) (fun a => by
      by_cases hd : dem a < dem' a
      · rw [ite_eq_left hd]
        have hle' : Kt * dem' a ≤ (V (inp.reader a)).val (Set.Icc A.leftEnd 1) :=
          (hhost a).trans ((V (inp.reader a)).val_mono fun x hx =>
            ⟨hx.1.le, hx.2.trans A.hRight⟩)
        have hpos : 0 < dem' a := lt_of_le_of_lt (h0 a) hd
        refine (RWTree.Spec.askCut (inp.reader a) A.hLeft (A.hLe.trans A.hRight)
          (mul_nonneg hKt hpos.le) hle').mono_post fun x hx => ?_
        exact ⟨⟨fun _ => hx, fun hn => absurd hpos hn⟩, fun hn => absurd hd hn⟩
      · rw [ite_eq_right hd]
        have he : dem' a = dem a := le_antisymm (not_lt.mp hd) (hle a)
        refine .pure ⟨?_, fun _ => rfl⟩
        unfold MarkOKD
        rw [he]
        exact hm a)
  unfold extendMarks
  refine (hrun.mono_post fun marks' h => ⟨fun a => (h a).1, fun a => (h a).2⟩).mono_budget ?_
  simp

/-- A grown demand moves its mark to the right. -/
lemma mark_le_of_lt {A : CakeSlot} {Kt : ℝ} (hKt : 0 < Kt) {dem dem' : Fin k → ℝ} {a : Fin k}
    (h0 : 0 ≤ dem a) (hlt : dem a < dem' a) {x x' : ℝ}
    (hx : MarkOKD V inp A Kt dem a x) (hx' : MarkOKD V inp A Kt dem' a x') : x ≤ x' := by
  have hpos' : 0 < dem' a := lt_of_le_of_lt h0 hlt
  obtain ⟨h1', -, h3'⟩ := hx'.1 hpos'
  by_cases hd : 0 < dem a
  · obtain ⟨-, -, h3⟩ := hx.1 hd
    by_contra hlt'
    push Not at hlt'
    have hsub : Set.Icc A.leftEnd x' ⊆ Set.Icc A.leftEnd x := Set.Icc_subset_Icc_right hlt'.le
    have := (V (inp.reader a)).val_mono hsub
    rw [h3, h3'] at this
    have := mul_lt_mul_of_pos_left hlt hKt
    linarith
  · rw [hx.2 hd]; exact h1'

/-- **The attaining row** has a positive demand and the latest mark among the positive rows. -/
lemma topOf_spec (hk : 1 ≤ k) (dem marks : Fin k → ℝ) (hex : ∃ a, 0 < dem a) :
    0 < dem (topOf hk dem marks) ∧ ∀ a, 0 < dem a → marks a ≤ marks (topOf hk dem marks) := by
  have hne : (Finset.univ.filter fun a => 0 < dem a).Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hu : topOf hk dem marks = (Finset.exists_max_image _ marks hne).choose := by
    unfold topOf; rw [dite_eq_left hne]
  obtain ⟨hmem, hmax⟩ := (Finset.exists_max_image _ marks hne).choose_spec
  rw [← hu] at hmem hmax
  exact ⟨(Finset.mem_filter.mp hmem).2, fun a ha =>
    hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩

/-- **The witness of a signed attainer.** -/
lemma witOf_some (hh : RunHypX C_w j₀ V inp blk r st ext steps recut) {cb : ExitCallbacks n K k}
    (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) {u : Fin k} {w : ExWit k}
    (hw : witOf st res cb (demX st res cb) u = some w) :
    0 < demX st res cb u ∧ DtOf res cb.extraD u = demX st res cb u ∧
      w.OK V inp r u (demX st res cb u) := by
  unfold witOf at hw
  by_cases hc : 0 < demX st res cb u ∧ cb.aux_p u ≠ demX st res cb u ∧
      st.bErr u ≠ demX st res cb u
  · rw [ite_eq_left hc] at hw
    obtain ⟨hpos, haux, hb⟩ := hc
    have hDt : DtOf res cb.extraD u = demX st res cb u := by
      rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u with h | h | h
      · exact absurd h.symm haux
      · exact absurd h.symm hb
      · exact h.symm
    refine ⟨hpos, hDt, ?_⟩
    by_cases hx : cb.extraD u = demX st res cb u
    · rw [ite_eq_left hx] at hw
      obtain ⟨w', hw', hok⟩ := hcb.extra_wit u (by rw [hx]; exact hpos)
      rw [hw] at hw'
      cases hw'
      rw [hx] at hok
      exact hok
    · rw [ite_eq_right hx] at hw
      have hD : res.D_tr u = demX st res cb u := by
        unfold DtOf at hDt
        rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
        · rw [h] at hDt; exact hDt
        · rw [h] at hDt; exact absurd hDt hx
      obtain ⟨w₀, hw₀, hok⟩ := probeWit_ok hh hres (i := u) (by rw [hD]; exact hpos)
      rw [hw₀] at hw
      cases hw
      rw [hD] at hok
      exact hok
  · rw [ite_eq_right hc] at hw
    cases hw

/-- **Without a witness, a positive non-auxiliary attaining demand is the compression error.** -/
lemma witOf_none (hh : RunHypX C_w j₀ V inp blk r st ext steps recut) {cb : ExitCallbacks n K k}
    (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) {u : Fin k}
    (hw : witOf st res cb (demX st res cb) u = none) (hpos : 0 < demX st res cb u)
    (haux : cb.aux_p u ≠ demX st res cb u) : st.bErr u = demX st res cb u := by
  by_contra hb
  unfold witOf at hw
  rw [ite_eq_left ⟨hpos, haux, hb⟩] at hw
  have hDt : DtOf res cb.extraD u = demX st res cb u := by
    rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u with h | h | h
    · exact absurd h.symm haux
    · exact absurd h.symm hb
    · exact h.symm
  by_cases hx : cb.extraD u = demX st res cb u
  · rw [ite_eq_left hx] at hw
    obtain ⟨w', hw', -⟩ := hcb.extra_wit u (by rw [hx]; exact hpos)
    rw [hw] at hw'
    cases hw'
  · rw [ite_eq_right hx] at hw
    have hD : res.D_tr u = demX st res cb u := by
      unfold DtOf at hDt
      rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
      · rw [h] at hDt; exact hDt
      · rw [h] at hDt; exact absurd hDt hx
    obtain ⟨w₀, hw₀, -⟩ := probeWit_ok hh hres (i := u) (by rw [hD]; exact hpos)
    rw [hw₀] at hw
    cases hw

/-- The special slots lie in the working slot. -/
lemma sp_sub_W (hr : r.Valid j₀ V inp) (i : Fin 8) :
    (atom r.lay.S (.sp i)).toSet ⊆ inp.W_slot.toSet :=
  OracleDenseC2Prelim.atom_sub hr.stock_valid (.sp i)

/-- **An excessive difference of the arms is a discrepancy.** If a row values the two arms
differently by more than `F σ_a(W) / (200 k K_tax)`, while the other row values them equally,
then one arm separates the two rows by at least `N^{-c_disc}`. -/
lemma excDisc_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {w : ExWit k}
    (hX : w.X.toSet.Nonempty → w.X.toSet ⊆ (atom r.lay.S (.sp w.i₁)).toSet)
    (hY : w.Y.toSet.Nonempty → w.Y.toSet ⊆ (atom r.lay.S (.sp w.i₂)).toSet)
    (heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet)
    {xv yv : Fin k → ℝ} (hxv : ∀ a, xv a = inp.mval V a w.X.toSet)
    (hyv : ∀ a, yv a = inp.mval V a w.Y.toSet) {a : Fin k}
    (hbad : Fm k * r.full.sv a / (200 * k) < KtaxF k * |xv a - yv a|) :
    AuditPost C_w V inp blk (excDisc r.full.sv w xv yv a) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsv := hr.sv_eq
  have hWa := hinp.mval_pos a
  have hWo := hinp.mval_pos w.r_other
  have hsub : ∀ (Z : CakeSlot) (i : Fin 8), (Z.toSet.Nonempty → Z.toSet ⊆ (atom r.lay.S (.sp i)).toSet) →
      Z.toSet ⊆ inp.W_slot.toSet := by
    intro Z i hZ
    by_cases hn : Z.toSet.Nonempty
    · exact (hZ hn).trans (sp_sub_W hr i)
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact Set.empty_subset _
  -- the gap of the difference
  set Wa := inp.mval V a inp.W_slot.toSet
  set Wo := inp.mval V w.r_other inp.W_slot.toSet
  set ex := inp.mval V a w.X.toSet / Wa - inp.mval V w.r_other w.X.toSet / Wo with hex
  set ey := inp.mval V a w.Y.toSet / Wa - inp.mval V w.r_other w.Y.toSet / Wo with hey
  have hdiff : ex - ey = (inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet) / Wa := by
    rw [hex, hey, heq]; ring
  have hgap : Fm k / (200 * k * KtaxF k) < |ex - ey| := by
    rw [hdiff, abs_div, abs_of_pos hWa, lt_div_iff₀ hWa]
    rw [hsv a, hxv, hyv] at hbad
    have hK := KtaxF_pos hk
    rw [div_lt_iff₀ (by positivity)] at hbad
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hFK : 2 * ypow k 18000 ≤ Fm k / (200 * k * KtaxF k) := by
    unfold Fm KtaxF
    have hp := ypow_pos hk 1245
    rw [le_div_iff₀ (by positivity)]
    have e : ypow k 18000 = ypow k 3 * ypow k 1245 * ypow k 1 * ypow k 16751 := by
      rw [← ypow_add' k (rfl : 3 + 1245 = 1248), ← ypow_add' k (rfl : 1248 + 1 = 1249),
        ← ypow_add' k (by norm_num : 1249 + 16751 = 18000)]
    have hky : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
    have h1 := ypow_le_one hk 16751
    have h0 := (ypow_pos hk 16751).le
    have hp3 := (ypow_pos hk 3).le
    have hp1245 := (ypow_pos hk 1245).le
    rw [e]
    have : 2 * (ypow k 3 * ypow k 1245 * ypow k 1 * ypow k 16751) * (200 * k * (ypow k 1245)⁻¹) =
        400 * ypow k 3 * ((k : ℝ) * ypow k 1) * ypow k 16751 * (ypow k 1245 * (ypow k 1245)⁻¹) := by
      ring
    rw [this, hky, mul_inv_cancel₀ (ypow_pos hk 1245).ne']
    nlinarith
  have hsum : |ex - ey| ≤ |ex| + |ey| := abs_sub _ _
  unfold excDisc
  split_ifs with hc
  · refine ⟨⟨hsub w.X w.i₁ hX, ?_⟩, denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk _ _ _,
      fun acct kind h => by cases h⟩
    rw [disc_eq]
    have : |ey| ≤ |ex| := by
      rw [hxv, hxv, hyv, hyv, hsv, hsv] at hc; exact hc
    show ypow k 18000 ≤ |ex|
    linarith
  · refine ⟨⟨hsub w.Y w.i₂ hY, ?_⟩, denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk _ _ _,
      fun acct kind h => by cases h⟩
    rw [disc_eq]
    push Not at hc
    have : |ex| < |ey| := by
      rw [hxv, hxv, hyv, hyv, hsv, hsv] at hc; exact hc
    show ypow k 18000 ≤ |ey|
    linarith

end ExtendFacts

section RunnerMain

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- Demands that fund the probe's transfer demand and fit the threshold fit the anchor parent. -/
lemma demOf_host (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut)
    {Dt : Fin k → ℝ} (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (a : Fin k) : KtaxF k * demOf st Dt cb.aux_p a ≤ inp.mval V a r.st.anchorHost.toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hKpos := KtaxF_pos hk
  have hfit : KtaxF k * demOf st Dt cb.aux_p a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    show KtaxF k * max (max (Dt a) (st.bErr a)) (cb.aux_p a) ≤ _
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

/-- `3 k ≤ (1/64)` of the level budget. -/
lemma three_k_le (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V) :
    (3 * k : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hCw' : (6 * 10 ^ 10 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hA0 : 0 ≤ A := by linarith
  have h1 : 6 * 10 ^ 10 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (6 * 10 ^ 10 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

lemma one_le_Cprobe (hk : 1 ≤ k) : (1 : ℝ) ≤ C_probe k := by
  unfold C_probe
  exact one_le_inv_iff₀.mpr ⟨ypow_pos hk 4, ypow_le_one hk 4⟩

/-- **Section F.5 after the probe, with the one-step extension of the anchor**, within `(11/64)`
of the level budget. -/
theorem afterProbeX_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbeX inp r st steps recut cb res) := by
  have hh0 := hh.run
  have hinp := hh0.inp_valid
  have hr := hh0.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hKpos := KtaxF_pos hk
  have h3k := three_k_le hCw hinp
  set dem := demX st res cb with hdem_def
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hDt0 a).trans (le_demOf_D a)
  unfold afterProbeX
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  refine (SpecDep.of_spec (markDem_spec V inp r.st.anchorHost hKpos.le hdem0
    (demOf_host hinp hr hh0 hcb hDtfit))).bind fun marks m₀ ⟨hm, hm₀⟩ => ?_
  set u₀ := topOf hk dem marks with hu₀
  rcases hw : witOf st res cb dem u₀ with _ | w
  · -- no witness
    dsimp only
    refine (afterMarksX_spec hCw hh hcb hres (Dt := DtOf res cb.extraD)
      (fun i => le_max_left _ _) hDt0 hDtfit hk hm cb.defaultDst (fun w xv yv h => by cases h)
      (fun _ hpos haux => witOf_none hh hcb hres hw hpos haux)).mono fun out q ⟨hq, hp⟩ =>
        ⟨?_, hp⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    have hB := levelWorkBudget_nonneg hh0.hCw K inp.j
    linarith
  · -- a signed witness
    obtain ⟨hpos0, hDtu, hok⟩ := witOf_some hh hcb hres hw
    dsimp only
    refine (SpecDep.of_spec (OracleDenseProp334.readBank_spec V inp (pwDisj_singleton w.X))).bind
      fun xv m₁ ⟨hxv, hm₁⟩ => ?_
    refine (SpecDep.of_spec (OracleDenseProp334.readBank_spec V inp (pwDisj_singleton w.Y))).bind
      fun yv m₂ ⟨hyv, hm₂⟩ => ?_
    have hxv' : ∀ a, xv a = inp.mval V a w.X.toSet := fun a => by
      rw [hxv a, TK.slotListSet_singleton]
    have hyv' : ∀ a, yv a = inp.mval V a w.Y.toSet := fun a => by
      rw [hyv a, TK.slotListSet_singleton]
    have hm₁' : m₁ ≤ k := by simpa using hm₁
    have hm₂' : m₂ ≤ k := by simpa using hm₂
    split_ifs with hbad
    · -- an excessive difference of the arms
      refine .pure ⟨?_, excDisc_post hinp hr hok.hX hok.hY hok.heq hxv' hyv' hbad.choose_spec.2⟩
      have : ((m₀ + (m₁ + (m₂ + 0)) : ℕ) : ℝ) ≤ 3 * k := by
        have : m₀ + (m₁ + (m₂ + 0)) ≤ 3 * k := by omega
        exact_mod_cast this
      have hB := levelWorkBudget_nonneg hh0.hCw K inp.j
      linarith
    · push Not at hbad
      set Dt' := DtExt inp res cb w xv yv with hDt'
      set dem' := demOf st Dt' cb.aux_p with hdem'
      have hdem'eq : ∀ a, dem' a = max (dem a) (zExt inp w xv yv a) :=
        fun a => demExt_eq st res cb w xv yv a
      have hle : ∀ a, dem a ≤ dem' a := fun a => by rw [hdem'eq]; exact le_max_left _ _
      have hz : ∀ a, InCls inp w a → zExt inp w xv yv a = |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| :=
        fun a ha => by unfold zExt; rw [ite_eq_left ha, hxv', hyv']
      have hz0 : ∀ a, 0 ≤ zExt inp w xv yv a := fun a => by
        unfold zExt; split_ifs
        · exact abs_nonneg _
        · exact le_rfl
      have hzfit : ∀ a, KtaxF k * zExt inp w xv yv a ≤
          Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
        intro a
        unfold zExt
        split_ifs with ha
        · have := hbad a ha
          rw [hr.sv_eq] at this
          exact this
        · rw [mul_zero]
          have := hinp.mval_pos a
          have := Fm_pos hk
          positivity
      have hDt'0 : ∀ a, 0 ≤ Dt' a := fun a => (hDt0 a).trans (le_max_left _ _)
      have hDt'fit : ∀ a, KtaxF k * Dt' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
        intro a
        show KtaxF k * max (DtOf res cb.extraD a) (zExt inp w xv yv a) ≤ _
        rw [mul_max_of_nonneg _ _ hKpos.le]
        exact max_le (hDtfit a) (hzfit a)
      refine (SpecDep.of_spec (extendMarks_spec V inp r.st.anchorHost hKpos.le hle hdem0
        (demOf_host hinp hr hh0 hcb hDt'fit) hm)).bind fun marks' m₃ ⟨⟨hm', hkeep⟩, hm₃⟩ => ?_
      refine (afterMarksX_spec hCw hh hcb hres (Dt := Dt')
        (fun i => (le_max_left _ _).trans (le_max_left _ _)) hDt'0 hDt'fit hk hm' w.dst
        (fun w' xv' yv' hw' => ?_) (fun h => by cases h)).mono fun out q ⟨hq, hp⟩ => ⟨?_, hp⟩
      · -- the witness facts, with the signal row
        simp only [Option.some.injEq, Prod.mk.injEq] at hw'
        obtain ⟨h1, h2, h3⟩ := hw'
        rw [← h1, ← h2, ← h3]
        refine ⟨rfl, hok.h₁, hok.h₂, hok.hi, hok.hX, hok.hY, hok.heq, hxv', hyv', ?_⟩
        set u₁ := topOf hk dem' marks' with hu₁
        have hcov : ∀ s, (OracleDensePrelim.linkGraph inp).Reachable s w.r_other →
            ∀ a, (OracleDensePrelim.linkGraph inp).Reachable s a →
              |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| ≤ dem' a := by
          intro s hs a ha
          have hca : InCls inp w a := ha.symm.trans hs
          rw [hdem'eq, ← hz a hca]
          exact le_max_right _ _
        have hex' : ∃ a, 0 < dem' a := ⟨u₀, lt_of_lt_of_le hpos0 (hle u₀)⟩
        obtain ⟨hpos1, hmax1⟩ := topOf_spec hk dem' marks' hex'
        have hval : ∀ a, 0 < dem' a →
            inp.mval V a (r.st.anchorHost.prefixAt (marks' a)).toSet = KtaxF k * dem' a := by
          intro a ha
          obtain ⟨h1, -, h3⟩ := (hm' a).1 ha
          exact prefix_val _ r.st.anchorHost h1 h3 (demOf_host hinp hr hh0 hcb hDt'fit a)
        have hC1 := one_le_Cprobe hk
        by_cases hgrow : dem u₁ < dem' u₁
        · -- the attaining row grew: it is the signal row
          have hzu : dem' u₁ = zExt inp w xv yv u₁ := by
            rw [hdem'eq] at hgrow ⊢
            rcases le_total (dem u₁) (zExt inp w xv yv u₁) with h | h
            · exact max_eq_right h
            · rw [max_eq_left h] at hgrow; exact absurd hgrow (lt_irrefl _)
          have hcls : InCls inp w u₁ := by
            by_contra hn
            have h0 : zExt inp w xv yv u₁ = 0 := by unfold zExt; rw [ite_eq_right hn]
            rw [hdem'eq, h0, max_eq_left (hdem0 u₁)] at hgrow
            exact lt_irrefl _ hgrow
          refine ⟨u₁, hcls, ?_, hcov u₁ hcls⟩
          rw [hval u₁ hpos1, hzu, hz u₁ hcls]
          have := abs_nonneg (inp.mval V u₁ w.X.toSet - inp.mval V u₁ w.Y.toSet)
          have h2 : |inp.mval V u₁ w.X.toSet - inp.mval V u₁ w.Y.toSet| ≤
              C_probe k * |inp.mval V u₁ w.X.toSet - inp.mval V u₁ w.Y.toSet| := by nlinarith
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 hKpos.le
        · -- the attaining row kept its mark: the anchor ends at `u₀`'s mark
          have heq1 : dem u₁ = dem' u₁ := le_antisymm (hle u₁) (not_lt.mp hgrow)
          have hkeep1 : marks' u₁ = marks u₁ := hkeep u₁ hgrow
          have hposu₁ : 0 < dem u₁ := by rw [heq1]; exact hpos1
          obtain ⟨-, hmax0⟩ := topOf_spec hk dem marks ⟨u₀, hpos0⟩
          have h1 : marks u₁ ≤ marks u₀ := hmax0 u₁ hposu₁
          have h2 : marks u₀ ≤ marks' u₀ := by
            by_cases hg0 : dem u₀ < dem' u₀
            · exact mark_le_of_lt hKpos (hdem0 u₀) hg0 (hm u₀) (hm' u₀)
            · rw [hkeep u₀ hg0]
          have h3 : marks' u₀ ≤ marks' u₁ := hmax1 u₀ (lt_of_lt_of_le hpos0 (hle u₀))
          have heqm : marks' u₁ = marks' u₀ := le_antisymm (by linarith) h3
          refine ⟨u₀, hok.reach, ?_, hcov u₀ hok.reach⟩
          rw [heqm, hval u₀ (lt_of_lt_of_le hpos0 (hle u₀)), hdem'eq, hz u₀ hok.reach]
          have hm0 := hok.mult
          have hd0 : dem u₀ ≤ C_probe k *
              |inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet| := hm0
          have hab := abs_nonneg (inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet)
          have h4 : max (dem u₀) |inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet| ≤
              C_probe k * |inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet| :=
            max_le hd0 (by nlinarith)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h4 hKpos.le
      · -- the cost
        have : ((m₀ + (m₁ + (m₂ + (m₃ + q))) : ℕ) : ℝ) ≤ 3 * k + ((k + q : ℕ) : ℝ) := by
          have hm₃' : m₃ ≤ k := hm₃
          push_cast
          have : (m₀ : ℝ) ≤ k := by exact_mod_cast hm₀
          have : (m₁ : ℝ) ≤ k := by exact_mod_cast hm₁'
          have : (m₂ : ℝ) ≤ k := by exact_mod_cast hm₂'
          have : (m₃ : ℝ) ≤ k := by exact_mod_cast hm₃'
          linarith
        have hB := levelWorkBudget_nonneg hh0.hCw K inp.j
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith

/-- **The probe and Section F.5 on the recut grants, with the payment exits.** For
`C_w ≥ C_w_f5_probe`, with the hypotheses of the bridge, the route of the call, linked children
and a compression error that is the fit error alone, and valid auxiliary and calibrated exits,
`runProbeAndF5WithExits` asks at most `(16/64) levelWorkBudget C_w K j` queries and returns an
outcome with `AuditPost`. -/
theorem runProbeAndF5WithExits_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runProbeAndF5WithExits inp r st ext steps recut cb) := by
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.run.hCw K inp.j
  unfold runProbeAndF5WithExits
  refine (runF5RecutProbe_spec hCw hh.run.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbeX_spec hCw hh hcb hpost).mono fun out q ⟨hq, hout⟩ => ⟨?_, hout⟩
      push_cast
      linarith

end RunnerMain

/-! ## Part 15: The comparable calibrated exit at `N^{-250}` -/

section CompCal

variable {n K k : ℕ}

/-- `16 k² N^{-250} ≤ 1`. -/
lemma ypow250_ok (hk : 1 ≤ k) : 16 * (k : ℝ) ^ 2 * ypow k 250 ≤ 1 := by
  have h := OracleDenseCompCalExit.ypow400_ok hk
  have h2 : ypow k 400 ≤ ypow k 250 := ypow_anti hk (by norm_num)
  have e : ypow k 250 = ypow k 2 * ypow k 248 := ypow_add' k (by norm_num)
  have hky : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have e2 : ypow k 2 = ypow k 1 * ypow k 1 := ypow_add' k (by norm_num)
  have h248 := ypow_le_one hk 248
  have hp := (ypow_pos hk 248).le
  rw [e, e2]
  have : 16 * (k : ℝ) ^ 2 * (ypow k 1 * ypow k 1 * ypow k 248) =
      16 * ((k : ℝ) * ypow k 1) ^ 2 * ypow k 248 := by ring
  rw [this, hky]
  nlinarith

end CompCal

section CompCal250

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseCompCalExit

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **The comparable calibrated exit with the shortfall allowance `N^{-250}`.**
`OracleDenseCompCalExit.runComparableCalExit_spec` accepts every allowance `t₀ c_a` with
`16 k² t₀ ≤ 1`, and `N^{-250}` is one (`ypow250_ok`). -/
theorem runComparableCalExit_spec_250 (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hs : SitesReady inp r.v2) (hthr : X.thr = thrC k)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      ypow k 250 * inp.mval V i r.v2.lay.S.C0.toSet) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runComparableCalExit inp r X) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  exact runComparableCalExit_spec hCw hinp hdense hB hc hr hX hcomp hbpos hroute hrootSparse hs
    hthr hE0 (ypow_pos hk 250).le (ypow250_ok hk) hshort

end CompCal250

/-! ## Part 16: The funded failed-calibration exit of Lemma C.3

At fine stock, the auxiliary demand of a row is the difference `|v_a(Z) - c_a|` of the calibration
prefix `Z` and the reserve. When it attains a funded anchor, the attaining row `u` and the
calibration attainer `w` (`v_w(Z) = c_w`) are separated by `Z` in units of the account: the
anchor is a quarter of `u`'s account and holds `K_tax |v_u(Z) - c_u|`, while the reserve shares
agree. So `OracleDenseCompCalExit.runC3FundedV2` returns a measured division without a query
(`c3AuxExit_spec`). We cut the calibration host at the left end of `Z` first, so that the depot
holds `Z` followed by the rest of the host. The room of the account for the refund of `Z` comes
from the rebalancing certificate (`ret_short`). -/

section C3Exit

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5 SmallEData)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **An account depends only on the sets of its grants.** -/
lemma valid_of_sets {acct : EnclosedAccount k} (hv : acct.Valid V inp)
    {g₁ : Fin k → List CakeSlot} (hset : ∀ l, TK.slotListSet (g₁ l) = TK.slotListSet (acct.grants l))
    (hpw : ∀ l, PwDisj (g₁ l)) :
    (⟨g₁, acct.E, acct.G_div, acct.M_acct⟩ : EnclosedAccount k).Valid V inp := by
  have hscore : ∀ a l, inp.score V g₁ a l = inp.score V acct.grants a l := by
    intro a l; unfold EnclosedLevelInput.score; rw [hset l]
  have hcov := hv.cover
  refine ⟨⟨hpw, hcov.rest_pw, fun l₁ l₂ hne => by
      show Disjoint (TK.slotListSet (g₁ l₁)) (TK.slotListSet (g₁ l₂))
      rw [hset, hset]; exact hcov.grants_disj hne,
    fun l => by
      show Disjoint (TK.slotListSet (g₁ l)) _
      rw [hset]; exact hcov.grants_rest_disj l, by
      show (⋃ l, TK.slotListSet (g₁ l)) ∪ _ = _
      simp only [hset]; exact hcov.cover⟩,
    hv.refund_nonneg, hv.residual_floor, hv.stat_mem, hv.refund_titles, hv.G_div_sub, hv.matching,
    fun a b hab hn => ?_, fun a => ?_⟩
  · obtain ⟨w, hw, hg⟩ := hv.guarded a b hab hn
    exact ⟨w, hw, by rw [hscore, hscore]; exact hg⟩
  · have := hv.shortfall a
    have e : (⟨g₁, acct.E, acct.G_div, acct.M_acct⟩ : EnclosedAccount k).effScore V inp =
        acct.effScore V inp := by
      funext a' l'; unfold EnclosedAccount.effScore; rw [hscore]
    rw [e]; exact this

/-- **The shortfall of the retained account after a passed rebalancing** is at most half the
tolerance of its account and `24 θ (c + R)`. -/
lemma ret_short {d : F5Data k} (h : F5Hyp V inp d) {G' : Fin k → CakeSlot} {xR : ℝ}
    (hreb : RebalOK V inp d G' xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet) (a : Fin k) :
    inp.G.rowShortfall ((d.retAcct inp.G G' xR 0 0 0).effScore V inp) d.M a ≤
      a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E +
        inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) +
      24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
  have hk := d.hk
  have hM := h.match_ret a
  have hscore : ∀ a' l', (d.retAcct inp.G G' xR 0 0 0).effScore V inp a' l' =
      effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E a' l' -
        anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchor xR).toSet d.shellGrants
          G' a' l' := by
    intro a' l'
    simp only [EnclosedAccount.effScore, effScoreOf, F5Data.retAcct, F5Data.retE,
      TK.wslotRefundVal_append, refundVal_setStat, OracleDenseAuditF5.refundVal_plain, add_zero]
    rw [show d.rebGrants G' xR = d.retGrants G' [d.anchorHost.suffixAt xR] from rfl,
      h.score_rebalanced hreb.part xR a' l']
    unfold F5Data.anchor; ring
  have hne : (inp.G.neighbors a).Nonempty := ⟨d.M a, inp.G.mem_neighbors.mpr hM⟩
  have hbound : inp.G.rowShortfall ((d.retAcct inp.G G' xR 0 0 0).effScore V inp) d.M a ≤
      inp.G.rowShortfall (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M a +
        12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) := by
    conv_lhs => unfold BipOpenGraph.rowShortfall
    rw [dite_eq_left hne]
    refine Finset.sup'_le hne _ fun l hl => ?_
    have hl' := inp.G.mem_neighbors.mp hl
    rw [hscore, hscore]
    have h1 := inp.G.sub_le_rowShortfall
      (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M hl'
    have h2 := (abs_le.mp (hreb.pair a l (d.M a) hl' hM)).1
    linarith
  refine hbound.trans ?_
  have hshort := h.short_ret a
  have hc0le := h.c0_le a
  have hRd := hRdem a
  have hc0 : 0 ≤ inp.mval V a (optSet d.C) := mval_nonneg a _
  have hR0 : 0 ≤ inp.mval V a (d.anchor xR).toSet := mval_nonneg a _
  set α := a_tol TK.A_trial k inp.j with hα
  have hα0 : 0 ≤ α / k / 2 := by have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  have hθ0 : 0 ≤ θf k := (θf_pos hk).le
  have e1 : 12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) ≤
      24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by nlinarith
  have e2 : α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
      d.Ktax * d.demand a) ≤ α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E +
        inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) :=
    mul_le_mul_of_nonneg_left (by linarith) hα0
  linarith

/-- The calibration host. -/
def calHost (r : PrelimV2Ready n K k) : CakeSlot := atom r.lay.S (.sp 7)

/-- The depot's grants with the calibration host cut at the left end of `Z`: the suffix from `Z`
first, then the prefix, then the other grants. -/
noncomputable def c3Grants (r : PrelimV2Ready n K k) (dep : Fin k) (g : Fin k → List CakeSlot)
    (Z : CakeSlot) : Fin k → List CakeSlot :=
  Function.update g dep ((calHost r).suffixAt Z.leftEnd :: (calHost r).prefixAt Z.leftEnd ::
    (g dep).erase (calHost r))

/-- **The calibration host is a further piece of the depot** in the retained grants. -/
lemma calHost_mem_Xret (dst : Fin 2) (Fs : Fin k → CakeSlot) (suf : CakeSlot) :
    calHost r ∈ Xret inp r dst Fs suf (depot₀ inp) := by
  unfold Xret calHost
  simp [ex5]

/-- **The funded exit of Lemma C.3 on the auxiliary demand of a fine call.** -/
noncomputable def c3AuxExit (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (D : SmallEData k) (u : Fin k) : RWTree n (EnclosedLevelOutcome k) :=
  match r.cal with
  | some cres =>
      if D.cV u ≤ cres.zVal u * r.full.sv u then
        OracleDenseCompCalExit.runC3FundedV2
          ⟨c3Grants r (depot₀ inp) D.acct.grants cres.Z, D.acct.E, D.acct.G_div, D.acct.M_acct⟩
          (depot₀ inp) ((calHost r).prefixAt cres.Z.leftEnd :: (D.acct.grants (depot₀ inp)).erase
            (calHost r)) ((calHost r).suffixAt cres.Z.rightEnd) cres.Z u cres.attainer
      else
        OracleDenseCompCalExit.runC3FundedV2
          ⟨c3Grants r (depot₀ inp) D.acct.grants cres.Z, D.acct.E, D.acct.G_div, D.acct.M_acct⟩
          (depot₀ inp) ((calHost r).prefixAt cres.Z.leftEnd :: (D.acct.grants (depot₀ inp)).erase
            (calHost r)) ((calHost r).suffixAt cres.Z.rightEnd) cres.Z cres.attainer u
  | none => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

end C3Exit

section C3Frag

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5 SmallEData)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The grants of the funded exit of Lemma C.3 satisfy the extended invariant**: the depot's
calibration host, a further piece, is replaced by two of its pieces. -/
theorem frag_c3Grants (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    (A B : CakeSlot)
    (hpw : GrantsPW (Function.update ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).rebGrants
      G' xR) (depot₀ inp) (A :: B :: (((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).rebGrants
        G' xR) (depot₀ inp)).erase (calHost r)))) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk (Function.update
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).rebGrants G' xR) (depot₀ inp)
      (A :: B :: (((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).rebGrants G' xR)
        (depot₀ inp)).erase (calHost r))) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd
  set g := d.rebGrants G' xR with hg
  set dep := depot₀ inp
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs
  set suf := r.st.anchorHost.suffixAt xR
  set gC := Function.update g dep (A :: B :: (g dep).erase (calHost r)) with hgC
  have hperm : ∀ l, (g l).Perm (famOf r.lay Fs ∅ l ++ Xret inp r dst Fs suf l ++ recut dst l) :=
    fun l => OracleDenseF5Recut.rebGrants_perm hinp hr G' xR l
  have hmem : calHost r ∈ g dep := (hperm dep).mem_iff.mpr (List.mem_append_left _
    (List.mem_append_right _ (calHost_mem_Xret dst _ _)))
  have hdec : ∀ l, (g l : Multiset CakeSlot) = (famOf r.lay Fs ∅ l : Multiset CakeSlot) +
      (Xret inp r dst Fs suf l : Multiset CakeSlot) + (recut dst l : Multiset CakeSlot) := by
    intro l
    rw [Multiset.coe_eq_coe.mpr (hperm l)]
    simp only [← Multiset.coe_add]
  have hle : ∀ l, (famOf r.lay Fs ∅ l : Multiset CakeSlot) + (recut dst l : Multiset CakeSlot) ≤
      (gC l : Multiset CakeSlot) := by
    intro l
    by_cases hl : l = dep
    · subst hl
      rw [hgC, Function.update_self]
      have h1 : (famOf r.lay Fs ∅ dep : Multiset CakeSlot) + (recut dst dep : Multiset CakeSlot) +
          {calHost r} ≤ (g dep : Multiset CakeSlot) := by
        rw [hdec dep]
        have hx : ({calHost r} : Multiset CakeSlot) ≤ (Xret inp r dst Fs suf dep : Multiset CakeSlot) :=
          Multiset.singleton_le.mpr (Multiset.mem_coe.mpr (calHost_mem_Xret dst _ _))
        calc (famOf r.lay Fs ∅ dep : Multiset CakeSlot) + (recut dst dep : Multiset CakeSlot) +
              {calHost r}
            = (famOf r.lay Fs ∅ dep : Multiset CakeSlot) + {calHost r} +
              (recut dst dep : Multiset CakeSlot) := by abel
          _ ≤ _ := add_le_add (add_le_add le_rfl hx) le_rfl
      have h2 : (famOf r.lay Fs ∅ dep : Multiset CakeSlot) + (recut dst dep : Multiset CakeSlot) ≤
          ((g dep).erase (calHost r) : Multiset CakeSlot) := by
        rw [← Multiset.coe_erase, ← Multiset.sub_singleton]
        exact le_tsub_of_add_le_right h1
      refine h2.trans ?_
      show ((g dep).erase (calHost r) : Multiset CakeSlot) ≤
        ((A :: B :: (g dep).erase (calHost r)) : Multiset CakeSlot)
      rw [← Multiset.cons_coe, ← Multiset.cons_coe]
      exact (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)
    · rw [hgC, Function.update_of_ne hl, hdec l]
      calc (famOf r.lay Fs ∅ l : Multiset CakeSlot) + (recut dst l : Multiset CakeSlot)
          = (famOf r.lay Fs ∅ l : Multiset CakeSlot) + 0 + (recut dst l : Multiset CakeSlot) := by
            rw [add_zero]
        _ ≤ _ := add_le_add (add_le_add le_rfl (Multiset.zero_le _)) le_rfl
  set X'' : Fin k → List CakeSlot := fun l => (((gC l : Multiset CakeSlot) -
    ((famOf r.lay Fs ∅ l : Multiset CakeSlot) + (recut dst l : Multiset CakeSlot))).toList)
  have hperm'' : ∀ l, (gC l).Perm (famOf r.lay Fs ∅ l ++ X'' l ++ recut dst l) :=
    fun l => OracleDenseF5Recut.perm_of_le (hle l)
  have hXa := OracleDenseF5Recut.sum_Xret_le hr dst Fs suf
  have hm := hr.P_m
  have hlenC : ∑ l, (gC l).length = ∑ l, (g l).length + 1 := by
    have hl : ∀ l, (gC l).length = (g l).length + (if l = dep then 1 else 0) := by
      intro l
      by_cases h : l = dep
      · subst h
        rw [hgC, Function.update_self, ite_eq_left rfl]
        simp only [List.length_cons]
        have := List.length_erase_of_mem hmem
        have h1 : 0 < (g dep).length := List.length_pos_of_mem hmem
        omega
      · rw [hgC, Function.update_of_ne h, ite_eq_right h, add_zero]
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib]
    simp
  have hsg : ∑ l, (g l).length = ∑ l, (famOf r.lay Fs ∅ l).length +
      ∑ l, (Xret inp r dst Fs suf l).length + ∑ l, (recut dst l).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simpa only [List.length_append] using (hperm l).length_eq
  have hsC : ∑ l, (gC l).length = ∑ l, (famOf r.lay Fs ∅ l).length +
      ∑ l, (X'' l).length + ∑ l, (recut dst l).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simpa only [List.length_append] using (hperm'' l).length_eq
  have hX : ∑ l, (X'' l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by
    rw [← hm]; omega
  have hpw' : GrantsPW fun l => gC l ++ (fun _ : Fin k => ([] : List CakeSlot)) l := by
    simpa using hpw
  have := frag_of_decomp_pay_b (Fs := Fs) hh.ctx dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (OracleDenseF5Recut.rebal_part hr hpart) ∅ (by simp) X'' hX
    (OracleDenseFinePrelim.payFam_nil hk) hpw' hperm''
  simpa using this

end C3Frag

section C3ExitSpec

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5 SmallEData)
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The suffix of a host from the left end of `Z ⊆ H` is `Z` followed by the suffix after `Z`. -/
lemma suffix_split (H Z : CakeSlot) (hZ : Z.toSet ⊆ H.toSet) :
    (H.suffixAt Z.leftEnd).toSet = Z.toSet ∪ (H.suffixAt Z.rightEnd).toSet ∧
      Disjoint Z.toSet (H.suffixAt Z.rightEnd).toSet := by
  by_cases hne : Z.toSet.Nonempty
  · have hlt : Z.leftEnd < Z.rightEnd := (CakeSlot.toSet_nonempty_iff Z).mp hne
    have hle := (Set.Ioc_subset_Ioc_iff hlt).mp hZ
    have h1 : H.clamp Z.leftEnd = Z.leftEnd := H.clamp_eq_of_mem hle.2 (hlt.le.trans hle.1)
    have h2 : H.clamp Z.rightEnd = Z.rightEnd := H.clamp_eq_of_mem (hle.2.trans hlt.le) hle.1
    have e1 : (H.suffixAt Z.leftEnd).toSet = Set.Ioc Z.leftEnd H.rightEnd := by
      show Set.Ioc (H.clamp Z.leftEnd) H.rightEnd = _; rw [h1]
    have e2 : (H.suffixAt Z.rightEnd).toSet = Set.Ioc Z.rightEnd H.rightEnd := by
      show Set.Ioc (H.clamp Z.rightEnd) H.rightEnd = _; rw [h2]
    rw [e1, e2]
    exact ⟨(Set.Ioc_union_Ioc_eq_Ioc hlt.le hle.1).symm, Ioc_disj_of_le le_rfl⟩
  · have he : Z.toSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have heq : Z.leftEnd = Z.rightEnd := (CakeSlot.toSet_eq_empty_iff Z).mp he
    rw [he, heq]
    exact ⟨(Set.empty_union _).symm, Set.empty_disjoint _⟩

/-- **The funded exit of Lemma C.3.** At fine stock, if the auxiliary demand of the attaining
row `u` is its calibration difference `|v_u(Z) - c_u|`, every row's calibration difference is at
most its demand, and `u`'s signal is funded, then the exit returns a measured division with
`AuditPost` without a query. -/
theorem c3AuxExit_spec (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    {res : RecutProbeRes k} {dem : Fin k → ℝ} {D : SmallEData k}
    (hx : XCtx C_w j₀ V inp r st ext steps recut res dem D) {u : Fin k}
    (hRu : D.RV u = KtaxF k * dem u) (hfund : D.cV u ≤ tFund k * D.RV u)
    (hfine : r.lay.S.kind = .fine) {cres : CalibrationPrefixResult (Fin k)}
    (hcal : r.cal = some cres)
    (haux : dem u = |inp.mval V u cres.Z.toSet - inp.mval V u r.lay.S.C0.toSet|)
    (hauxle : ∀ a, |inp.mval V a cres.Z.toSet - inp.mval V a r.lay.S.C0.toSet| ≤ dem a) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (c3AuxExit inp r D u) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
  obtain ⟨hk', dst, hP, sR, sS, c0, hdata⟩ := hx.data
  have hF := hx.hyp
  obtain ⟨G', xR, hrb, hacct, hRR⟩ := hx.reb
  obtain ⟨-, -, -, -, -, hC, -, hRdem⟩ := hx.extra
  obtain ⟨-, -, hpos, hshare⟩ := hx.sem
  set d := D.d with hd
  set dep := depot₀ inp
  set H₀ := calHost r with hH₀
  set S := r.lay.S
  -- the reserve is `C₀`
  have hdC : d.C = some S.C0 := by
    rw [hdata]
    show layReserve r.st dst = _
    unfold layReserve
    rw [hr.reserve_eq, ite_eq_right (by rw [hfine]; decide)]
    rfl
  have hcV : ∀ a, D.cV a = inp.mval V a S.C0.toSet := by
    intro a; rw [hx.cV_eq, hC, hdC]; simp [optSet]
  have hRV : ∀ a, D.RV a = inp.mval V a (d.anchor xR).toSet := fun a => by rw [hx.RV_eq, hRR]
  have hU : ∀ a, D.acct.effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) d.E + D.cV a + D.RV a := by
    intro a
    rw [hacct, d.effVal_retAcct G' xR 0 0 0 a, hcV, hRV, hdC]
    simp [optSet]
  -- the calibration
  obtain ⟨-, -, hcres⟩ := hr.cal_fine hfine
  obtain ⟨hZsub, hzVal, -, hatt, -, -, -⟩ := hcres cres (by rw [hcal]; rfl)
  have hsv := hr.sv_eq
  have hspos : ∀ a, 0 < r.full.sv a := fun a => OracleDenseC2Prelim.sv_pos hinp hsv a
  have hZraw : ∀ a, cres.zVal a * r.full.sv a = inp.mval V a cres.Z.toSet := by
    intro a
    rw [hzVal a, OracleDenseC2Prelim.c2Bank_normVal hsv hspos, hsv]
    field_simp [(hinp.mval_pos a).ne']
  set w := cres.attainer
  have hZw : inp.mval V w cres.Z.toSet = inp.mval V w S.C0.toSet := by
    have h := hatt
    rw [OracleDenseC2Prelim.c2Bank_normVal hsv hspos, hr.stock_valid.hbVal w,
      OracleDenseC2Prelim.c2Bank_normVal hsv hspos] at h
    have := hinp.mval_pos w
    field_simp at h
    linarith
  have hZH : cres.Z.toSet ⊆ H₀.toSet := by
    show cres.Z.toSet ⊆ (S.specialSlots.slotAt 7).toSet
    exact hZsub
  obtain ⟨hHsplit, hHdisj⟩ := suffix_split H₀ cres.Z hZH
  -- the retained grants hold the calibration host at the depot
  have hpart := hrb.part
  have hg : D.acct.grants = d.rebGrants G' xR := by rw [hacct]; rfl
  have hpermG : ∀ l, (D.acct.grants l).Perm
      (famOf r.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅ l ++
        Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
          (r.st.anchorHost.suffixAt xR) l ++ recut dst l) := by
    intro l; rw [hg, hdata]
    exact OracleDenseF5Recut.rebGrants_perm hinp hr G' xR l
  have hH₀mem : H₀ ∈ D.acct.grants dep :=
    (hpermG dep).mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _
      (calHost_mem_Xret dst _ _)))
  -- the account with the host cut at `Z`
  set g₁ := c3Grants r dep D.acct.grants cres.Z with hg₁
  have hpw0 := (List.perm_cons_erase hH₀mem).pairwise (hx.sem.2.1.cover.grants_pw dep)
    (fun h => h.symm)
  have hset₁ : ∀ l, TK.slotListSet (g₁ l) = TK.slotListSet (D.acct.grants l) := by
    intro l
    by_cases hl : l = dep
    · subst hl
      rw [hg₁, c3Grants, Function.update_self, OracleDenseAuditG3.slotListSet_perm
        (List.perm_cons_erase hH₀mem), TK.slotListSet_cons, TK.slotListSet_cons,
        TK.slotListSet_cons, ← Set.union_assoc, Set.union_comm ((H₀.suffixAt _).toSet),
        H₀.prefixAt_union_suffixAt]
    · rw [hg₁, c3Grants, Function.update_of_ne hl]
  have hpw₁ : ∀ l, PwDisj (g₁ l) := by
    intro l
    by_cases hl : l = dep
    · subst hl
      rw [hg₁, c3Grants, Function.update_self]
      obtain ⟨hH0, hrest⟩ := List.pairwise_cons.mp hpw0
      refine List.pairwise_cons.mpr ⟨fun T hT => ?_, List.pairwise_cons.mpr ⟨fun T hT => ?_, hrest⟩⟩
      · rcases List.mem_cons.mp hT with rfl | hT
        · exact (H₀.disjoint_prefixAt_suffixAt cres.Z.leftEnd).symm
        · exact (hH0 T hT).mono_left (H₀.suffixAt_subset _)
      · exact (hH0 T hT).mono_left (H₀.prefixAt_subset _)
    · rw [hg₁, c3Grants, Function.update_of_ne hl]
      exact hx.sem.2.1.cover.grants_pw l
  set acct₁ : EnclosedAccount k := ⟨g₁, D.acct.E, D.acct.G_div, D.acct.M_acct⟩ with hacct₁
  have hv₁ : acct₁.Valid V inp := valid_of_sets hx.sem.2.1 hset₁ hpw₁
  have heff : ∀ a, acct₁.effVal V inp a = D.acct.effVal V inp a := fun a => rfl
  have hscore : acct₁.effScore V inp = D.acct.effScore V inp := by
    funext a l
    unfold EnclosedAccount.effScore EnclosedLevelInput.score
    show inp.A_mod a l + inp.mval V a (TK.slotListSet (g₁ l)) + _ = _
    rw [hset₁]
  have hGdiv : D.acct.G_div = inp.G := by rw [hacct]; rfl
  have hMacct : D.acct.M_acct = d.M := by rw [hacct]; rfl
  -- the funded rows
  have hsmall := hx.smallE
  have hgt := gGap_le_tFund hk
  have he8 : eStarX k ≤ 1 / 8 := (eStarX_le hk).trans (by norm_num)
  have ht8 : tFund k ≤ 1 / 8 := (tFund_le hk).trans (by norm_num)
  have htF := tFund_pos hk
  have hs0 : ∀ a, 0 ≤ TK.wslotEffVal (V (inp.reader a)) d.E := fun a => hF.held.effVal_nonneg hk _
  have hcv0 : ∀ a, 0 ≤ D.cV a := fun a => by rw [hcV]; exact mval_nonneg a _
  have hRv0 : ∀ a, 0 ≤ D.RV a := fun a => by rw [hRV]; exact mval_nonneg a _
  have hUa : ∀ a, 0 < TK.wslotEffVal (V (inp.reader a)) d.E + D.cV a + D.RV a :=
    fun a => by rw [← hU a]; exact hpos a
  have hsh : ∀ a b, |D.RV a / (TK.wslotEffVal (V (inp.reader a)) d.E + D.cV a + D.RV a) -
        D.RV b / (TK.wslotEffVal (V (inp.reader b)) d.E + D.cV b + D.RV b)| < gGap k ∧
      |D.cV a / (TK.wslotEffVal (V (inp.reader a)) d.E + D.cV a + D.RV a) -
        D.cV b / (TK.wslotEffVal (V (inp.reader b)) d.E + D.cV b + D.RV b)| < gGap k := by
    intro a b
    have h2 := (hshare a b).2.1
    have h3 := (hshare a b).2.2
    rw [← hx.RV_eq a, ← hx.RV_eq b, hU a, hU b] at h3
    rw [← hx.cV_eq a, ← hx.cV_eq b, hU a, hU b] at h2
    exact ⟨h3, h2⟩
  have hsle : ∀ a, TK.wslotEffVal (V (inp.reader a)) d.E ≤
      eStarX k * (TK.wslotEffVal (V (inp.reader a)) d.E + D.cV a + D.RV a) :=
    fun a => by rw [← hU a]; exact hsmall a
  have hrowu := funded_row he8 htF.le ht8 hgt (hUa u) (hUa u) rfl (hs0 u) (hs0 u) (hcv0 u)
    (hsle u) (hsle u) (hsh u u).1 (hsh u u).2 hfund
  -- the room for the refund of `Z`
  have hRdem' : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet := fun a => by
    rw [← hRR]; exact hRdem a
  have hdemK : ∀ a, d.Ktax * d.demand a = KtaxF k * dem a := by
    intro a; rw [hx.dem_eq, hdata]; rfl
  have hroom : ∀ a, acct₁.G_div.rowShortfall (acct₁.effScore V inp) acct₁.M_acct a +
      ypow k 84 * inp.mval V a cres.Z.toSet ≤
      a_tol TK.A_trial k inp.j / k * acct₁.effVal V inp a := by
    intro a
    rw [hscore, heff]
    have h1 := ret_short hF hrb hRdem' a
    have e1 : D.acct.G_div.rowShortfall (D.acct.effScore V inp) D.acct.M_acct a =
        inp.G.rowShortfall ((d.retAcct inp.G G' xR 0 0 0).effScore V inp) d.M a := by
      rw [hacct]; rfl
    show D.acct.G_div.rowShortfall (D.acct.effScore V inp) D.acct.M_acct a + _ ≤ _
    rw [e1, hU a, hcV a, hRV a]
    have hoC : inp.mval V a (optSet d.C) = inp.mval V a S.C0.toSet := by rw [hdC]; simp [optSet]
    rw [hoC] at h1
    -- `v_a(Z) ≤ c_a + R_a`
    have hZle : inp.mval V a cres.Z.toSet ≤ inp.mval V a S.C0.toSet +
        inp.mval V a (d.anchor xR).toSet := by
      have h2 := hauxle a
      have h3 := hRdem' a
      rw [hdemK a] at h3
      have hK1 := KtaxF_ge_one hk
      have hd0 : 0 ≤ dem a := le_trans (abs_nonneg _) h2
      have : dem a ≤ KtaxF k * dem a := by nlinarith
      have := (abs_le.mp (h2.trans (this.trans h3))).2
      linarith
    have hα := atol_ge hinp
    have hθ : 24 * θf k + ypow k 84 ≤ a_tol TK.A_trial k inp.j / k / 2 := by
      unfold θf
      have e1 : ypow k 83 = ypow k 22 * ypow k 61 := ypow_add' k (by norm_num)
      have e2 : ypow k 84 = ypow k 22 * ypow k 62 := ypow_add' k (by norm_num)
      have h61 : ypow k 61 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have h62 : ypow k 62 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have hp := (ypow_pos hk 22).le
      rw [e1, e2]
      nlinarith
    have hsE := hs0 a
    have hC0 : 0 ≤ inp.mval V a S.C0.toSet := mval_nonneg a _
    have hR0 : 0 ≤ inp.mval V a (d.anchor xR).toSet := mval_nonneg a _
    have hθ0 : 0 ≤ θf k := (θf_pos hk).le
    have hy0 := (ypow_pos hk 84).le
    generalize inp.G.rowShortfall ((d.retAcct inp.G G' xR 0 0 0).effScore V inp) d.M a = sf at h1 ⊢
    generalize TK.wslotEffVal (V (inp.reader a)) d.E = s at h1 hsE ⊢
    generalize inp.mval V a S.C0.toSet = c at h1 hC0 hZle ⊢
    generalize inp.mval V a (d.anchor xR).toSet = R at h1 hR0 hZle ⊢
    generalize inp.mval V a cres.Z.toSet = z at hZle ⊢
    generalize a_tol TK.A_trial k inp.j / k = A at h1 hθ ⊢
    generalize θf k = θ at h1 hθ hθ0 ⊢
    generalize ypow k 84 = y at hθ hy0 ⊢
    have h4 : 24 * θ * (c + R) ≤ 24 * θ * (s + c + R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : y * z ≤ y * (s + c + R) := mul_le_mul_of_nonneg_left (by linarith) hy0
    have h6 : (24 * θ + y) * (s + c + R) ≤ A / 2 * (s + c + R) :=
      mul_le_mul_of_nonneg_right hθ (by linarith)
    nlinarith
  have hcap : acct₁.refundTitles.card + 1 ≤ refundCap K inp.j := by
    show (⟨g₁, D.acct.E, D.acct.G_div, D.acct.M_acct⟩ : EnclosedAccount k).refundTitles.card + 1 ≤ _
    rw [refundTitles_eq, hacct]
    simp only [F5Data.retAcct, F5Data.retE, titlesOf_append, titlesOf_setStat, titlesOf_plain,
      Finset.union_empty]
    have h3 := hF.held.titles
    have h4 := refundCap_succ_add_two K hinp.j_le
    omega
  have hstat : ∀ a, TK.wslotStatInt (V (inp.reader a)) acct₁.E = 0 := by
    intro a
    show TK.wslotStatInt (V (inp.reader a)) D.acct.E = 0
    rw [hacct]
    simp only [F5Data.retAcct, F5Data.retE, TK.wslotStatInt_append, statInt_setStat,
      statInt_plain, zero_mul, add_zero]
  have hfull : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∈ acct₁.G_div.edges := by
    intro a b hab; show (a, b) ∈ D.acct.G_div.edges; rw [hGdiv]; exact hab
  have hperm₁ : (acct₁.grants dep).Perm (H₀.suffixAt cres.Z.leftEnd ::
      (H₀.prefixAt cres.Z.leftEnd :: (D.acct.grants dep).erase H₀)) := by
    show (g₁ dep).Perm _
    rw [hg₁, c3Grants, Function.update_self]
  have hpos₁ : ∀ a, 0 < acct₁.effVal V inp a := fun a => by rw [heff]; exact hpos a
  -- the separation
  have hKinv : 1 / (4 * KtaxF k) = ypow k 1245 / 4 := by
    unfold KtaxF; field_simp
  have hsep0 : ypow k 1400 + gGap k ≤ ypow k 1245 / 4 := by
    have e1 : ypow k 1400 = ypow k 1245 * ypow k 155 := ypow_add' k (by norm_num)
    have e2 : gGap k = ypow k 1245 * ypow k 17755 := by
      unfold gGap; exact ypow_add' k (by norm_num)
    have h1 : ypow k 155 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have h2 : ypow k 17755 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp := (ypow_pos hk 1245).le
    rw [e1, e2]; nlinarith
  have hUu := hUa u
  have hUw := hUa w
  have hRuU : (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) / (4 * KtaxF k) ≤
      dem u := by
    rw [div_le_iff₀ (by have := KtaxF_pos hk; positivity)]
    have := hrowu.1
    rw [hRu] at this
    linarith
  have hfracR : ypow k 1245 / 4 ≤ dem u /
      (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) := by
    rw [← hKinv, le_div_iff₀ hUu]
    calc 1 / (4 * KtaxF k) * (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u)
        = (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) / (4 * KtaxF k) := by ring
      _ ≤ dem u := hRuU
  have hcsh := (abs_lt.mp (hsh u w).2)
  have hcw : D.cV w ≤ TK.wslotEffVal (V (inp.reader w)) d.E + D.cV w + D.RV w := by
    linarith [hs0 w, hRv0 w]
  -- the outcome
  have hpost : ∀ (uu ww : Fin k),
      SpecDep V (fun out q => q = 0 ∧ out.Sem C_w V inp ∧
          ∀ acct' kind, out = .earlyDivision acct' kind → acct'.E.length = acct₁.E.length + 1)
        (OracleDenseCompCalExit.runC3FundedV2 acct₁ dep
          (H₀.prefixAt cres.Z.leftEnd :: (D.acct.grants dep).erase H₀)
          (H₀.suffixAt cres.Z.rightEnd) cres.Z uu ww) →
      SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
        (OracleDenseCompCalExit.runC3FundedV2 acct₁ dep
          (H₀.prefixAt cres.Z.leftEnd :: (D.acct.grants dep).erase H₀)
          (H₀.suffixAt cres.Z.rightEnd) cres.Z uu ww) := by
    intro uu ww hs
    unfold OracleDenseCompCalExit.runC3FundedV2 at hs ⊢
    cases hs with
    | pure h =>
      obtain ⟨-, hsem, hlen⟩ := h
      refine .pure ⟨by simpa using hB0, hsem, ?_, fun acct' kind hk' => ?_⟩
      · -- the extended invariant of the new grants
        have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
        unfold DenseOutFrag2
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk
          (OracleDenseCompCalExit.c3Acct acct₁ dep
            (H₀.prefixAt cres.Z.leftEnd :: (D.acct.grants dep).erase H₀)
            (H₀.suffixAt cres.Z.rightEnd) cres.Z).grants
        have hgr : (OracleDenseCompCalExit.c3Acct acct₁ dep
            (H₀.prefixAt cres.Z.leftEnd :: (D.acct.grants dep).erase H₀)
            (H₀.suffixAt cres.Z.rightEnd) cres.Z).grants =
            Function.update (d.rebGrants G' xR) dep (H₀.suffixAt cres.Z.rightEnd ::
              H₀.prefixAt cres.Z.leftEnd :: ((d.rebGrants G' xR) dep).erase H₀) := by
          show Function.update g₁ dep _ = _
          rw [hg₁, c3Grants, Function.update_idem, hg]
        have hpwg : GrantsPW (OracleDenseCompCalExit.c3Acct acct₁ dep
            (H₀.prefixAt cres.Z.leftEnd :: (D.acct.grants dep).erase H₀)
            (H₀.suffixAt cres.Z.rightEnd) cres.Z).grants := hpwO
        rw [hgr] at hpwg ⊢
        have hpart' := hpart
        rw [hdata] at hpwg hpart' ⊢
        exact frag_c3Grants hh hpart' _ _ hpwg
      · rw [hlen acct' kind hk']
        show D.acct.E.length + 1 ≤ _
        rw [hacct]
        simp only [F5Data.retAcct, F5Data.retE, List.length_append, setStat, List.length_map,
          plainEntries, List.length_singleton]
        have hEl := hh.ctx.recHeld_len hh.children.Elen dst
        have hCl : d.C.toList.length ≤ 1 := by cases d.C <;> simp
        have h6 := OracleDenseF5Recut.divSlotCap_add_six hdense
        have hdE : d.E = recHeld (steps dst) := by rw [hdata]; rfl
        rw [hdE]
        omega
  unfold c3AuxExit
  rw [hcal]
  dsimp only
  split_ifs with hcu
  · refine hpost u w (OracleDenseCompCalExit.runC3FundedV2_spec hk hv₁ hpos₁ hfull hperm₁
      hHsplit hHdisj hcap hroom hstat ?_ ?_)
    · rw [heff, heff, hU u, hU w]
      have hZu : inp.mval V u cres.Z.toSet = D.cV u + dem u := by
        have hc1 : D.cV u ≤ inp.mval V u cres.Z.toSet := by rw [← hZraw u]; exact hcu
        rw [hcV u] at hc1 ⊢
        rw [abs_of_nonneg (by linarith)] at haux
        linarith
      rw [hZu, hZw, ← hcV w]
      have : (D.cV u + dem u) / (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) =
          D.cV u / (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) +
            dem u / (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) := by ring
      rw [this]
      linarith [hcsh.1, hcsh.2]
    · rw [heff, hU w, hZw, ← hcV w]; exact hcw
  · push Not at hcu
    refine hpost w u (OracleDenseCompCalExit.runC3FundedV2_spec hk hv₁ hpos₁ hfull hperm₁
      hHsplit hHdisj hcap hroom hstat ?_ ?_)
    · rw [heff, heff, hU u, hU w]
      have hZu : inp.mval V u cres.Z.toSet = D.cV u - dem u := by
        have hc1 : inp.mval V u cres.Z.toSet < D.cV u := by rw [← hZraw u]; exact hcu
        rw [hcV u] at hc1 ⊢
        rw [abs_of_neg (by linarith)] at haux
        linarith
      rw [hZu, hZw, ← hcV w]
      have : (D.cV u - dem u) / (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) =
          D.cV u / (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) -
            dem u / (TK.wslotEffVal (V (inp.reader u)) d.E + D.cV u + D.RV u) := by ring
      rw [this]
      linarith [hcsh.1, hcsh.2]
    · rw [heff, hU u]
      have hZu : inp.mval V u cres.Z.toSet < D.cV u := by
        rw [← hZraw u]; exact hcu
      linarith [hs0 u, hRv0 u]

end C3ExitSpec

end LeanCubic.UpperBound.OracleDenseSmallEPayExits
