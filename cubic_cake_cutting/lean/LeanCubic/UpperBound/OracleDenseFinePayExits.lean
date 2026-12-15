import LeanCubic.UpperBound.OracleDenseFineNeutralPosted
import LeanCubic.UpperBound.OracleDenseFineRootTail
import LeanCubic.UpperBound.OracleDenseF5ProbeBridge
import LeanCubic.UpperBound.OracleDenseSmallEPay
import LeanCubic.UpperBound.OracleDenseNarrowPay
import LeanCubic.UpperBound.OracleDenseProp334
import LeanCubic.UpperBound.OracleDenseCompCalExit
import LeanCubic.UpperBound.OracleDensePayPlan

/-!
# The funded payments of Section F.5 in the fine regime, and the neutral level around them

`OracleDenseF5ProbeBridge.runProbeAndF5` leaves the two funded payments after close shares on a
small held chart as exits: the private-price payment of Lemma D.1 and the signed exchange of
Proposition 3.3.4. `OracleDenseFineNeutralPosted` builds the hand-off of a failed packet test on top
of it, with these payments still open. This module builds both payments into the runner of the fine
regime (`runProbeAndF5Fine`), so that only the auxiliary exit and the calibrated exit stay callbacks,
and closes the hand-off of a failed packet test and the neutral dense level up to the hand-off of
passed packets.

## The idea

A funded payment needs a pool whose shortfall it can afford. We want to keep both the reserve `C₀`
and the anchor `R` in the pool, and grant only the held chart `E` to the depot. The account on the
pool `[C₀, R]` then holds `B_a = c_a + R_a`, and its shortfall has no term in `c_a` at all. Since the
held chart is at most `N^{-996}` of the account, the account falls short by at most `3/4` of its
tolerance `a_j / k`, whatever the demands. So the signal of the attaining row `u` only needs
`R_u ≥ N^{-85} c_u` to be funded, and then the anchor is at least `N^{-85} / 2` of the pool. A signal
that is not funded leaves the reserve with most of every row's account, and every demand below
`N^{-83}` times the reserve, which is what the calibrated exit needs.

The exchange needs the signed differences of the witness's arms to be small in every row of the
retained heavy component it uses. As in Section F.5, we extend the anchor once, to cover `K_tax |z_a|`
in every row linked to the witness's other row. The extension cuts a new mark only in the rows whose
demand rises, so the final attainer is the old attainer or a row raised to its signed difference, and
its anchor is at most `N^5 K_tax |z_u|`. The walk of links from `u` to the witness's other row, where
the signed difference vanishes, then ends in a retained heavy component of linked rows, where every
signed difference is at most `1 / K_tax` of the pool.

## The protocol

1. *The probe and the marks* (`runProbeAndF5Fine`, `afterProbeF`). The probe runs on the recut
   grants, and the anchor is marked at every row's demand.
2. *A signed attainer* (`signedStage`). The runner reads the arms `X, Y` of the attaining row's
   witness in every row (`2k` queries). An excessive signed difference returns a fresh measurement
   on one of the arms (`excDisc`). Otherwise the runner extends the marks (`extMarks`, `k` cuts) and
   retains the layout opposite to the witness.
3. *Section F.5* runs on the marks (`afterMarksF`). After close shares on a small held chart, the
   runner reads the anchor and tests the signal of the final attainer (`smallEF`). An unfunded
   signal goes to the calibrated exit. A funded one pays: the auxiliary exit for an auxiliary demand,
   `fitExit` for a compression error, and `exchExit` for a signed demand.
4. *The payments* pay from the pool `[C₀, R]` on the grants that give the held chart to the depot
   (`poolAcctOf`). `fitExit` pays the batch of Lemma D.1 (`payOnPool`). `exchExit` installs the two
   hosts of the witness at the titles of the retained heavy component and pays the certified plan
   (`exchPlacementR`, `OracleDenseFinePrelim.runPlacementOrd`).
5. *The hand-off of a failed packet test* (`runMissHandOffComplete`) moves every row's matched-entry
   error into the children (`OracleDenseSmallEPay.zeroMErrStage`), runs both layouts and the audit's
   stages on the refined state, and runs the fine runner with the exits that measure the failed
   packet (`missCbF`).
6. *The neutral level* (`runNeutralLevelModPackets`) runs the neutral stage, returns a verified
   outcome, sends a failed packet test to the hand-off of step 5, and sends a passed packet test, or
   an outcome outside the neutral regime, through the arm test, the layouts and the audit to the
   hand-off `H`.

## What the module proves

* *The account on the pool* (Part 2). It is valid, and its shortfall is at most `3/4` of its
  tolerance (`poolAcct_valid`, `poolAcct_short`), given the passed rebalancing of the share stage
  (`f5Rest_reb`, Part 1).
* *Payments from two slots* (Parts 3, 4 and 11). With a pool of two slots, the reference buyer fills
  the quotas from the first slot and then from the second, whatever the replies
  (`leaves_fillSlotQuotas_two`). So a verified payment is a consecutive cut of each slot
  (`leaves_payTwoSlot`, `PayFam2`), which adds at most two runs per joint block
  (`blockRuns_payFam2`), and the grants keep the extended fragmentation invariant
  (`frag_poolGrants_pay2`, `frag_exchHold2`, `runPlacementOrd_spec2`).
* *The funding test* (Part 5): `pool_room`, `funded_pool` and `unfunded_rows`.
* *Lemma D.1* (Parts 6 and 15). The fit error of the attaining row's class is at least
  `N^{-1330} / 2` in units of the pool, so a plan deleting a heavy private batch of the class is
  certified (`fitPlan_pool`), and the payment returns an outcome with the guarantee of the audit
  within `(4/64)` of the level budget (`fitExit_spec`).
* *Proposition 3.3.4* (Parts 7–10, 16 and 17). The exchange confined to the titles of one retained
  heavy component pays when the hosts are close to the backups only in the readers of the backup's
  title and of the depot, and the signed differences are small only on the component
  (`exchange_pays_rd`). The hosts are public stock slots within `5 η c_a ≤ 5 η B_a` of every home
  backup (`host_interchange`), the signal is at least `N^{-1335} / 2` (`exchExit_spec`), and the
  outcome has the guarantee of the audit within `(4/64)` of the level budget.
* *The runner* (Parts 12–14 and 18–20). `runProbeAndF5Fine_spec`: within `(16/64)` of the level
  budget, every outcome has `AuditPost`, given the probe's hypotheses (`RunHyp`), the facts of the
  fine regime (`FineHyp`) and valid callbacks (`FineCb.Valid`).
* *The hand-off of a failed packet test* (Parts 21 and 22). Its exits are valid on the refined state
  (`missCbF_valid`), and it returns an outcome with `AuditPost` within `(19/64)` of the level budget
  (`runMissHandOffComplete_spec`).
* *The neutral level* (Part 23). It meets `MasterPost` within the level budget
  (`runNeutralLevelModPackets_spec`).

## Where this departs from the prompt

* *Two-slot payments needed their own fragmentation lemma.* `OracleDenseFinePrelim` proves the shape
  of a payment from one slot only. A payment from `[C₀, R]` hands out a consecutive cut of each slot,
  so Part 3 proves the two-slot chain and Part 4 counts two runs per joint block.
* *The shortfall of the payments is the pool account's own.* We did not bound the shortfall on the
  last matching by `N^{-80}`. The account's tolerance gives `3/4 · a_j / k`, and
  `8 k² · (3/4) · a_j / k ≤ 6/1000`, which leaves room for the exchange's readings.
* *The extension keeps the old marks of the rows whose demand does not rise*, and cuts new marks
  only in the raised rows. Otherwise a fresh cut of a row's old target could move, and the old
  attainer could lose its place to a row outside the class of the witness's other row.
* *The witness of a probe demand needs a link.* The probe's witness pairs row `u` with the child's
  reader of `u`. That this row is linked to `u` holds by the construction of the children, but it is
  not recorded, so `FineHyp.link` asks it for the state of the runner, and the hand-off of a failed
  packet test asks it for the ready state (`hlink`). An extra witness must have its hosts among the
  whole special slots at the depot of the retained layout other than the anchor host (`HostIdx`).
* *The calibrated exit learns two facts*: every demand is below `N^{-83}` times the reserve, and the
  anchor holds less than a quarter of the attaining row's account. The second one is what the
  measurement of a failed packet needs.
* *The neutral level takes one hand-off for passed packets and for the other regimes.* An outcome
  outside the neutral regime (`PayOutcome.other`) is decided by the stage, so the inputs cannot
  exclude it. It goes to the same hand-off `H` as passed packets.
* *The refinement's `ZeroMErrHyp` is a hypothesis*, as in `OracleDenseFineRootTail`, for every
  failed packet test of the level (`hmissH`, together with `hlink`). The loop invariant of the ready
  hand-off's children is a hypothesis of `runMissHandOffComplete_spec`, which the level obtains from
  `leaves_pay_child`. The exchange's charging needs the route `hcharge` of the neutral modules.
* *A failed packet test skips the arm test*, since its hand-off does not need close arms.

## What the module does not build

* *The hand-off of passed packets*, which stays the input `H` of the neutral level, as in
  `OracleDenseFineNeutralPosted`.
* *The auxiliary exit*, which stays a callback of the runner. Its uses (the one-piece exit and the
  failed calibration) are not part of the neutral level.
-/

namespace LeanCubic.UpperBound.OracleDenseFinePayExits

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

/-! ## Part 2: The account on the pool `C₀ ⊔ R`

After close shares on a small held chart, the exits pay from the reserve and the anchor together.
So we grant only the held chart to the depot and keep the reserve and the anchor as the held chart
(`poolAcct`). The account holds `B_a = c_a + R_a`, and its shortfall has no term in `c_a`: the
rebalanced grants fall short by at most half the tolerance of the old account and
`12 θ (c^0 + R)`, the forgotten refunds cost at most the held chart, and the new depot grant costs
at most the held chart again. Since the held chart is a negligible part of the account, the
shortfall fits `3/4` of the tolerance `a_j / k` of the pool (`poolAcct_short`), whatever the
demands. -/

section PoolAcct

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

/-- The pool of the exits: the reserve and the anchor. -/
def poolOf (d : F5Data k) (xR : ℝ) : List CakeSlot := d.C.toList ++ [d.anchor xR]

/-- The grants of the account on the pool: the rebalanced grants, and at the depot the held
chart. -/
def poolGrants (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) : Fin k → List CakeSlot :=
  fun l => d.rebGrants G' xR l ++ if l = d.depot then d.E.map TK.WeightedSlot.slot else []

/-- **The account on the pool** `C ⊔ R`. -/
def poolAcct (G : BipOpenGraph (Fin k) (Fin k)) (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) :
    EnclosedAccount k :=
  ⟨poolGrants d G' xR, plainEntries (poolOf d xR) 0, G, d.M⟩

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k} {j₀ : ℕ}

/-- The cover of the account on the pool. -/
lemma poolGrants_cover (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (xR : ℝ) :
    SlotCover inp.W_slot (poolGrants d G' xR) (poolOf d xR) := by
  have hc := h.rebalanced_cover hG' xR
  have e : d.retRest ++ [d.anchorHost.prefixAt xR] =
      d.E.map TK.WeightedSlot.slot ++ poolOf d xR := by
    simp [F5Data.retRest, poolOf, F5Data.anchor]
  rw [e] at hc
  exact slotCover_moveTo d.depot hc

/-- The pool's value is the reserve's and the anchor's. -/
lemma mval_poolOf (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (xR : ℝ) (a : Fin k) :
    inp.mval V a (TK.slotListSet (poolOf d xR)) =
      inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet := by
  have hpw := (poolGrants_cover h hG' xR).rest_pw
  unfold poolOf at hpw ⊢
  rw [mval_append a (pwDisj_append_iff.mp hpw).2.2, TK.slotListSet_singleton]
  rfl

lemma poolAcct_effVal (G' : Fin k → CakeSlot) (xR : ℝ) (a : Fin k) :
    (poolAcct inp.G d G' xR).effVal V inp a =
      inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet := by
  unfold EnclosedAccount.effVal poolAcct poolOf
  simp only
  rw [OracleDenseAuditF5.effVal_plain, List.map_append, List.sum_append, sum_map_optSet]
  simp [EnclosedLevelInput.mval]

lemma poolAcct_effScore (G : BipOpenGraph (Fin k) (Fin k)) (G' : Fin k → CakeSlot) (xR : ℝ)
    (a l : Fin k) :
    (poolAcct G d G' xR).effScore V inp a l = inp.score V (poolGrants d G' xR) a l := by
  unfold EnclosedAccount.effScore poolAcct
  simp only
  rw [OracleDenseAuditF5.refundVal_plain, add_zero]

/-- The score of the new grants: the rebalanced score, and at the depot the held chart. -/
lemma score_poolGrants (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (xR : ℝ) (a l : Fin k) :
    inp.score V (poolGrants d G' xR) a l = inp.score V (d.rebGrants G' xR) a l +
      (if l = d.depot then inp.mval V a (TK.wslotSet d.E) else 0) := by
  have hcov := h.rebalanced_cover hG' xR
  have hdisj : Disjoint (TK.slotListSet (d.rebGrants G' xR l))
      (TK.slotListSet (if l = d.depot then d.E.map TK.WeightedSlot.slot else [])) := by
    have h1 := hcov.grants_rest_disj l
    refine h1.mono_right ?_
    split_ifs
    · unfold F5Data.retRest
      rw [TK.slotListSet_append, TK.slotListSet_append]
      exact Set.subset_union_left.trans Set.subset_union_left
    · simp
  unfold EnclosedLevelInput.score
  unfold poolGrants
  rw [mval_append a hdisj]
  split_ifs with hl
  · unfold TK.wslotSet; ring
  · simp [EnclosedLevelInput.mval]

/-- **The shortfall of the account on the pool** is at most the inherited shortfall, the
rebalancing error `12 θ (c^0 + R)` and twice the held chart. -/
theorem poolAcct_short_raw (h : F5Hyp V inp d) {G' : Fin k → CakeSlot} {xR : ℝ}
    (hreb : RebalOK V inp d G' xR) (a : Fin k) :
    inp.G.rowShortfall ((poolAcct inp.G d G' xR).effScore V inp) d.M a ≤
      inp.G.rowShortfall (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M a +
        12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) +
        2 * inp.mval V a (TK.wslotSet d.E) := by
  have hk := d.hk
  have hM := h.match_ret a
  have hpwE : (d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    have := h.cover.rest_pw
    unfold F5Data.retRest at this
    exact (pwDisj_append_iff.mp this).1
  set ePh := inp.mval V a (TK.wslotSet d.E) with hePh
  have hrefle : ∀ l, TK.wslotRefundVal (V (inp.reader a)) d.E l ≤ ePh :=
    fun l => held_refundVal_le h.held hk (V (inp.reader a)) hpwE l
  have hrefnn : ∀ l, 0 ≤ TK.wslotRefundVal (V (inp.reader a)) d.E l :=
    fun l => held_refundVal_nonneg h.held (V (inp.reader a)) l
  have hE0 : 0 ≤ ePh := mval_nonneg a _
  have hne : (inp.G.neighbors a).Nonempty := ⟨d.M a, inp.G.mem_neighbors.mpr hM⟩
  conv_lhs => unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hl' := inp.G.mem_neighbors.mp hl
  have hsc : ∀ l', (poolAcct inp.G d G' xR).effScore V inp a l' =
      effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E a l' -
        TK.wslotRefundVal (V (inp.reader a)) d.E l' -
        anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchor xR).toSet d.shellGrants
          G' a l' +
        (if l' = d.depot then ePh else 0) := by
    intro l'
    rw [poolAcct_effScore, score_poolGrants h hreb.part xR a l',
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
  have h5 : (if l = d.depot then ePh else 0) ≤ ePh := by split_ifs <;> linarith
  have h6 : 0 ≤ (if d.M a = d.depot then ePh else 0) := by split_ifs <;> linarith
  linarith

/-- **The account on the pool falls short by at most `3/4` of the tolerance of the pool**, when
the held chart is negligible: `α / (2k) s_a + 24 θ (c_a + R_a) + 2 E_a ≤ α / (4k) (c_a + R_a)`. -/
theorem poolAcct_short (h : F5Hyp V inp d) {G' : Fin k → CakeSlot} {xR : ℝ}
    (hreb : RebalOK V inp d G' xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet)
    (hroom : ∀ a, a_tol TK.A_trial k inp.j / k / 2 * TK.wslotEffVal (V (inp.reader a)) d.E +
        24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) +
        2 * inp.mval V a (TK.wslotSet d.E) ≤
      a_tol TK.A_trial k inp.j / k / 4 *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet)) (a : Fin k) :
    inp.G.rowShortfall ((poolAcct inp.G d G' xR).effScore V inp) d.M a ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
  have hk := d.hk
  have hraw := poolAcct_short_raw h hreb a
  have hshort := h.short_ret a
  have hc0le := h.c0_le a
  have hc0 := h.c0_nonneg a
  have hRd := hRdem a
  have hθ0 : 0 ≤ θf k := (θf_pos hk).le
  have hR0 : 0 ≤ inp.mval V a (d.anchor xR).toSet := mval_nonneg a _
  set α := a_tol TK.A_trial k inp.j / k with hα
  have hα0 : 0 ≤ α / 2 := by
    have := a_tol_nonneg hk TK.A_trial inp.j
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have e1 : 12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) ≤
      24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
    nlinarith
  have e2 : α / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
      d.Ktax * d.demand a) ≤ α / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E +
        inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) :=
    mul_le_mul_of_nonneg_left (by linarith) hα0
  have e3 := hroom a
  nlinarith

/-- **The account on the pool is valid** when the held chart is negligible. -/
theorem poolAcct_valid (h : F5Hyp V inp d) {G' : Fin k → CakeSlot} {xR : ℝ}
    (hreb : RebalOK V inp d G' xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet)
    (hroom : ∀ a, a_tol TK.A_trial k inp.j / k / 2 * TK.wslotEffVal (V (inp.reader a)) d.E +
        24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) +
        2 * inp.mval V a (TK.wslotSet d.E) ≤
      a_tol TK.A_trial k inp.j / k / 4 *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet)) :
    (poolAcct inp.G d G' xR).Valid V inp := by
  have hk := d.hk
  have hcov := poolGrants_cover h hreb.part xR
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, h.match_ret, ?_, ?_⟩
  · show SlotCover inp.W_slot (poolGrants d G' xR)
      ((plainEntries (poolOf d xR) 0).map TK.WeightedSlot.slot)
    rw [map_slot_plain]; exact hcov
  · intro e he l
    rw [(mem_plain he).1]
  · intro e he
    have h1 := mem_plain he
    have : TK.wslotResidual e = 1 := by
      unfold TK.wslotResidual; rw [h1.1]; simp
    rw [this]
    exact floor_le_one hk
  · intro e he
    rw [(mem_plain he).2]; norm_num
  · rw [refundTitles_eq]
    show (titlesOf (plainEntries (poolOf d xR) 0)).card ≤ _
    rw [titlesOf_plain]; simp
  · intro a b hab hnot; exact absurd hab hnot
  · intro a
    have hs := poolAcct_short h hreb hRdem hroom a
    rw [poolAcct_effVal G' xR a]
    have hα0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
      have := a_tol_nonneg hk TK.A_trial inp.j
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hp : 0 ≤ inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet :=
      add_nonneg (mval_nonneg a _) (mval_nonneg a _)
    have : 3 / 4 * (a_tol TK.A_trial k inp.j / k) *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) ≤
        a_tol TK.A_trial k inp.j / k *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by nlinarith
    exact hs.trans this

end PoolAcct

/-! ## Part 3: A payment from two slots is two consecutive families

The exits pay from the pool `[C₀, R]` (Lemma A.3, `TK.payClosedComparisonsSlot` with one further
slot). The reference buyer cuts off the tail from the first slot and fills the quotas of the titles
one after the other from the rest of the first slot, and then from the second slot. So, whatever the
replies, the grants are a consecutive cut of the first slot followed by a consecutive cut of the
second, and the title where the first slot runs out holds a piece of each (`leaves_payTwoSlot`). In
the stock's order, each of the two cuts adds at most one run per joint block, which is what the
extended fragmentation invariant needs (`PayFam2`). -/

section PayChain2

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseFinePrelim (ChainP leaves_fillSlotQuotas_nil
  leaves_fillSlotQuotas_one chainP_points mono_points leaves_evalSlotsWithVals_fst leaves_and)

variable {n : ℕ}

/-- Grants taken in order from `(a, b₁]` and then from `(a₂, b₂]`: each grant either stays in the
first slot, or takes the rest of it and a first interval of the second slot, after which the grants
follow the second slot (`ChainP`). -/
def Chain2P : ℝ → ℝ → ℝ → ℝ → List (List CakeSlot) → List CakeSlot → Prop
  | a, b₁, a₂, b₂, [], rem => a ≤ b₁ ∧ a₂ ≤ b₂ ∧
      TK.slotListSet rem = Set.Ioc a b₁ ∪ Set.Ioc a₂ b₂ ∧ rem.length ≤ 2
  | a, b₁, a₂, b₂, g :: G, rem =>
      (∃ y, a ≤ y ∧ TK.slotListSet g = Set.Ioc a y ∧ g.length ≤ 1 ∧ Chain2P y b₁ a₂ b₂ G rem) ∨
      (∃ y, a ≤ b₁ ∧ a₂ ≤ y ∧ TK.slotListSet g = Set.Ioc a b₁ ∪ Set.Ioc a₂ y ∧ g.length ≤ 2 ∧
        ChainP y b₂ G rem)

/-- **From two slots, the grants are taken in order**, whatever the replies. -/
lemma leaves_fillSlotQuotas_two (r : Fin n) :
    ∀ (qs : List ℝ) (R₁ : CakeSlot) (v₁ : ℝ) (R₂ : CakeSlot) (v₂ : ℝ),
      Leaves (fun res : List (List CakeSlot) × List (CakeSlot × ℝ) =>
        Chain2P R₁.leftEnd R₁.rightEnd R₂.leftEnd R₂.rightEnd res.1 (res.2.map Prod.fst))
        (TK.fillSlotQuotas r qs [(R₁, v₁), (R₂, v₂)])
  | [], R₁, v₁, R₂, v₂ => .pure ⟨R₁.hLe, R₂.hLe, by
      simp [TK.slotListSet_cons, CakeSlot.toSet], by simp⟩
  | q :: qs, R₁, v₁, R₂, v₂ => by
      simp only [TK.fillSlotQuotas, TK.fillOneSlotQuota]
      split_ifs with h1 h2 h3 h4
      · refine (leaves_fillSlotQuotas_two r qs R₁ v₁ R₂ v₂).map fun res hres => ?_
        exact Or.inl ⟨R₁.leftEnd, le_rfl, by simp [TK.slotListSet_nil], by simp, hres⟩
      · refine .cut fun x => ?_
        refine (leaves_fillSlotQuotas_two r qs (R₁.suffixAt x) (v₁ - q) R₂ v₂).map
          fun res hres => ?_
        refine Or.inl ⟨R₁.clamp x, R₁.leftEnd_le_clamp x, ?_, by simp, hres⟩
        rw [TK.slotListSet_singleton]
        rfl
      · show Leaves _ (RWTree.map _ (TK.fillSlotQuotas r qs [(R₂, v₂)]))
        refine (leaves_fillSlotQuotas_one r qs R₂ v₂).map fun res hres => ?_
        refine Or.inr ⟨R₂.leftEnd, R₁.hLe, le_rfl, ?_, by simp, hres⟩
        simp [TK.slotListSet_cons, CakeSlot.toSet]
      · refine .cut fun x => ?_
        show Leaves _ (RWTree.map _ (TK.fillSlotQuotas r qs [(R₂.suffixAt x, v₂ - (q - v₁))]))
        refine (leaves_fillSlotQuotas_one r qs (R₂.suffixAt x) _).map fun res hres => ?_
        refine Or.inr ⟨R₂.clamp x, R₁.hLe, R₂.leftEnd_le_clamp x, ?_, by simp, hres⟩
        simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty]
        rfl
      · show Leaves _ (RWTree.map _ (TK.fillSlotQuotas r qs []))
        refine (leaves_fillSlotQuotas_nil r R₂.rightEnd qs).map fun res hres => ?_
        refine Or.inr ⟨R₂.rightEnd, R₁.hLe, R₂.hLe, ?_, by simp, hres⟩
        simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty]
        rfl

end PayChain2

section PayChain2b

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseFinePrelim (ChainP leaves_fillSlotQuotas_nil
  leaves_fillSlotQuotas_one chainP_points mono_points leaves_evalSlotsWithVals_fst leaves_and)

variable {n : ℕ}

/-- The cut points of a chain over two slots: one sequence in each slot. -/
lemma chain2_points : ∀ (a b₁ a₂ b₂ : ℝ) (G : List (List CakeSlot)) (rem : List CakeSlot),
    Chain2P a b₁ a₂ b₂ G rem → ∃ y z : ℕ → ℝ, y 0 = a ∧ z 0 = a₂ ∧
      (∀ i, i < G.length → y i ≤ y (i + 1) ∧ z i ≤ z (i + 1)) ∧
      y G.length ≤ b₁ ∧ z G.length ≤ b₂ ∧
      (∀ i (h : i < G.length), TK.slotListSet G[i] =
        Set.Ioc (y i) (y (i + 1)) ∪ Set.Ioc (z i) (z (i + 1)) ∧ G[i].length ≤ 2) ∧
      TK.slotListSet rem = Set.Ioc (y G.length) b₁ ∪ Set.Ioc (z G.length) b₂ ∧ rem.length ≤ 2
  | a, b₁, a₂, b₂, [], rem, ⟨hab, hab₂, hset, hlen⟩ =>
      ⟨fun _ => a, fun _ => a₂, rfl, rfl, fun i h => by simp at h, hab, hab₂,
        fun i h => by simp at h, hset, hlen⟩
  | a, b₁, a₂, b₂, g :: G, rem, Or.inl ⟨y₀, hay, hg, hgl, hch⟩ => by
      obtain ⟨y, z, hy0, hz0, hmono, hy1, hz1, hstep, hrem, hreml⟩ :=
        chain2_points y₀ b₁ a₂ b₂ G rem hch
      refine ⟨fun i => if i = 0 then a else y (i - 1), fun i => if i = 0 then a₂ else z (i - 1),
        by simp, by simp, fun i hi => ?_, by simpa using hy1, by simpa using hz1,
        fun i hi => ?_, by simpa using hrem, hreml⟩
      · rcases i with _ | i
        · simp [hy0, hz0, hay]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact hmono i (by simp at hi; omega)
      · rcases i with _ | i
        · simp [hy0, hz0, hg, hgl.trans (by norm_num : 1 ≤ 2)]
        · simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel]
          exact hstep i (by simp at hi; omega)
  | a, b₁, a₂, b₂, g :: G, rem, Or.inr ⟨y₀, hab, hay, hg, hgl, hch⟩ => by
      obtain ⟨w, hw0, hmono, hlast, hstep, hrem, hreml⟩ := chainP_points y₀ b₂ G rem hch
      refine ⟨fun i => if i = 0 then a else b₁, fun i => if i = 0 then a₂ else w (i - 1),
        by simp, by simp, fun i hi => ?_, by simp, by simpa using hlast, fun i hi => ?_, ?_,
        hreml.trans (by norm_num)⟩
      · rcases i with _ | i
        · simp [hw0, hab, hay]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            le_refl, true_and]
          exact hmono i (by simp at hi; omega)
      · rcases i with _ | i
        · simp [hw0, hg, hgl]
        · simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel, Set.Ioc_self, Set.empty_union]
          obtain ⟨h1, h2⟩ := hstep i (by simp at hi; omega)
          exact ⟨h1, h2.trans (by norm_num)⟩
      · simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Set.Ioc_self, Set.empty_union]
        exact hrem

/-- **Points of a slot give a consecutive partition of it**: the parts are `(y t, y (t + 1)]`,
and the last part runs to the end of the slot. -/
lemma exists_part_of_points {m : ℕ} (hm : 1 ≤ m) (S : CakeSlot) (y : ℕ → ℝ)
    (hy0 : y 0 = S.leftEnd) (hmono : ∀ i, i < m → y i ≤ y (i + 1)) (hlast : y m ≤ S.rightEnd) :
    ∃ F : Fin m → CakeSlot, IsConsecutiveShellPartition hm S F ∧ ∀ t : Fin m,
      (F t).toSet = Set.Ioc (y t.val) (if t.val = m - 1 then S.rightEnd else y (t.val + 1)) := by
  have hpts := mono_points hmono
  set e : Fin m → ℝ := fun t => if t.val = m - 1 then S.rightEnd else y (t.val + 1) with he
  have hy_lo : ∀ i, i ≤ m → S.leftEnd ≤ y i := fun i hi => hy0 ▸ (hpts i hi).1
  have hy_hi : ∀ i, i ≤ m → y i ≤ S.rightEnd := fun i hi => (hpts i hi).2.trans hlast
  have hey : ∀ t : Fin m, y t.val ≤ e t := by
    intro t
    simp only [e]
    split_ifs
    · exact hy_hi _ (by omega)
    · exact hmono _ t.isLt
  let F : Fin m → CakeSlot := fun t =>
    ⟨y t.val, max (y t.val) (e t), S.hLeft.trans (hy_lo _ (by omega)), le_max_left _ _,
      max_le ((hy_hi _ (by omega)).trans S.hRight) (by
        simp only [e]
        split_ifs
        · exact S.hRight
        · exact (hy_hi _ (by omega)).trans S.hRight)⟩
  have hFr : ∀ t, (F t).rightEnd = e t := fun t => max_eq_right (hey t)
  refine ⟨F, ⟨?_, fun a ha => ?_, ?_⟩, fun t => ?_⟩
  · show y 0 = S.leftEnd; exact hy0
  · rw [hFr]
    show (if a = m - 1 then S.rightEnd else y (a + 1)) = y (a + 1)
    rw [ite_eq_right (by omega)]
  · rw [hFr]
    show (if m - 1 = m - 1 then S.rightEnd else y (m - 1 + 1)) = S.rightEnd
    simp
  · show Set.Ioc (y t.val) (F t).rightEnd = _
    rw [hFr]

/-- What a recut of two slots gives: a consecutive cut of each slot, with grant `t` covering the
`t`-th part of both, and at most two pieces per grant except the last, which has at most four. -/
def TwoSlotCut {m : ℕ} (hm : 1 ≤ m) (S₁ S₂ : CakeSlot) (out : Fin m → List CakeSlot) : Prop :=
  ∃ F₁ F₂ : Fin m → CakeSlot, IsConsecutiveShellPartition hm S₁ F₁ ∧
    IsConsecutiveShellPartition hm S₂ F₂ ∧
    (∀ t, TK.slotListSet (out t) = (F₁ t).toSet ∪ (F₂ t).toSet) ∧
    ∀ t, (out t).length ≤ 2 + (if t.val = m - 1 then 2 else 0)

/-- **The recut of two slots is a consecutive cut of each**, whatever the replies. -/
theorem leaves_recutSlotPool_two (r : Fin n) (S₁ S₂ : CakeSlot) {m : ℕ} (hm : 0 < m)
    (quota : Fin m → ℝ) :
    Leaves (TwoSlotCut (m := m) hm S₁ S₂) (TK.recutSlotPool r [S₁, S₂] hm quota) := by
  unfold TK.recutSlotPool
  refine (leaves_evalSlotsWithVals_fst r [S₁, S₂]).bind fun wpool hw => ?_
  obtain ⟨v₁, v₂, rfl⟩ : ∃ v₁ v₂, wpool = [(S₁, v₁), (S₂, v₂)] := by
    rcases wpool with _ | ⟨⟨S', v⟩, _ | ⟨⟨S'', v'⟩, _ | ⟨x, w⟩⟩⟩
    · simp at hw
    · simp at hw
    · simp at hw; exact ⟨v, v', by rw [hw.1, hw.2]⟩
    · simp at hw
  refine (leaves_and (leaves_fillSlotQuotas_two r (List.ofFn quota) S₁ v₁ S₂ v₂)
    (OracleDenseNarrowPay.leaves_fillSlotQuotas r (List.ofFn quota) [(S₁, v₁), (S₂, v₂)])).map
    fun ⟨grants, finalRem⟩ ⟨hch, hlen, _⟩ => ?_
  dsimp only at hch hlen ⊢
  rw [List.length_ofFn] at hlen
  obtain ⟨y, z, hy0, hz0, hmono, hy1, hz1, hstep, hrem, hreml⟩ := chain2_points _ _ _ _ _ _ hch
  rw [hlen] at hmono hy1 hz1 hrem
  have hpy := mono_points fun i hi => (hmono i hi).1
  have hpz := mono_points fun i hi => (hmono i hi).2
  obtain ⟨F₁, hF₁, hF₁s⟩ := exists_part_of_points hm S₁ y hy0 (fun i hi => (hmono i hi).1) hy1
  obtain ⟨F₂, hF₂, hF₂s⟩ := exists_part_of_points hm S₂ z hz0 (fun i hi => (hmono i hi).2) hz1
  have hb : ∀ t : Fin m, (grants[t.val]?).getD [] = grants[t.val]'(by omega) := by
    intro t
    have hlt : t.val < grants.length := by omega
    simp [hlt]
  refine ⟨F₁, F₂, hF₁, hF₂, fun t => ?_, fun t => ?_⟩
  · show TK.slotListSet (if t.val = m - 1 then (grants[t.val]?).getD [] ++ finalRem.map Prod.fst
        else (grants[t.val]?).getD []) = _
    rw [hF₁s t, hF₂s t, hb t]
    obtain ⟨hs, -⟩ := hstep t.val (by omega)
    split_ifs with ht
    · rw [TK.slotListSet_append, hs, hrem]
      have e1 : t.val + 1 = m := by omega
      rw [e1]
      have hE := Set.Ioc_union_Ioc_eq_Ioc ((hpy t.val (by omega)).2) hy1
      have hF := Set.Ioc_union_Ioc_eq_Ioc ((hpz t.val (by omega)).2) hz1
      rw [← hE, ← hF]
      ext x; simp only [Set.mem_union]; tauto
    · exact hs
  · show (if t.val = m - 1 then (grants[t.val]?).getD [] ++ finalRem.map Prod.fst
        else (grants[t.val]?).getD []).length ≤ _
    rw [hb t]
    obtain ⟨-, hl⟩ := hstep t.val (by omega)
    split_ifs with ht
    · rw [List.length_map] at hreml
      rw [List.length_append, List.length_map]; omega
    · omega

end PayChain2b

section PayTwo

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves payLayoutNarrow)
open LeanCubic.UpperBound.OracleDenseProp334 (PayLayout LPlan tailEntry)

variable {n k : ℕ}

/-- Grants that are a consecutive cut of a suffix of `S₁` followed by a consecutive cut of `S₂`, in
position order `pos`, with at most two pieces per title and four at the title in the last
position. -/
def PayFam2 (hk : 1 ≤ k) (pos : Fin k → Fin k) (S₁ S₂ : CakeSlot) (pay : Fin k → List CakeSlot) :
    Prop :=
  ∃ x : ℝ, ∃ F₁ F₂ : Fin k → CakeSlot, IsConsecutiveShellPartition hk (S₁.suffixAt x) F₁ ∧
    IsConsecutiveShellPartition hk S₂ F₂ ∧
    (∀ l, TK.slotListSet (pay l) = (F₁ (pos l)).toSet ∪ (F₂ (pos l)).toSet) ∧
    ∀ l, (pay l).length ≤ 2 + (if (pos l).val = k - 1 then 2 else 0)

/-- The shape of a verified payment from two slots. -/
def PayTwoShape {Buyer : Type} (hk : 1 ≤ k) (te : Fin k ≃ Fin k) (S₁ S₂ : CakeSlot) :
    TK.SlotPaymentOutcome Buyer (Fin k) → Prop
  | .verified grants _ _ _ => PayFam2 hk te.symm S₁ S₂ grants
  | .discrepant _ _ _ _ => True

/-- **A payment from two slots hands out two consecutive families** in the order of the plan. -/
lemma leaves_payTwoSlot {Buyer : Type} [Fintype Buyer] [DecidableEq Buyer]
    (hk : 0 < k) (rd : Buyer → Fin n) (runSlot S₂ : CakeSlot)
    (bankVal : Buyer → ℝ) (runRefVal : ℝ) (G : BipOpenGraph Buyer (Fin k)) (p : Fin k → ℝ)
    (i_ref : Buyer) (te : Fin k ≃ Fin k) (h τ' : ℝ) :
    Leaves (PayTwoShape (Buyer := Buyer) hk te runSlot S₂)
      (TK.payClosedComparisonsSlot hk rd runSlot [S₂] bankVal runRefVal G p i_ref te h τ') := by
  classical
  unfold TK.payClosedComparisonsSlot
  dsimp only
  refine (Leaves.triv _).bind fun x_tail _ => ?_
  refine (leaves_recutSlotPool_two _ _ _ hk _).bind fun outSlots hcut => ?_
  refine (Leaves.triv _).bind fun tailFn _ => ?_
  refine (Leaves.triv _).bind fun obs _ => ?_
  split
  · exact .pure trivial
  · split
    · exact (Leaves.triv _).map fun _ _ => trivial
    · refine .pure ?_
      obtain ⟨F₁, F₂, hF₁, hF₂, hset, hlen⟩ := hcut
      exact ⟨x_tail, F₁, F₂, hF₁, hF₂, fun l => hset _, fun l => hlen _⟩

/-- The shape of an outcome of a layout payment from two slots: the grants of a verified payment
are the holdings and two families in the order `pos`, and a failed reading keeps the saved
grants. -/
def NarrowShape2 (hk : 1 ≤ k) (pos : Fin k → Fin k) (S₁ S₂ : CakeSlot)
    (hold g₀ : Fin k → List CakeSlot) : EnclosedLevelOutcome k → Prop
  | .completed _ _ => False
  | .continued g _ _ _ _ => ∃ pay, PayFam2 hk pos S₁ S₂ pay ∧ g = fun l => hold l ++ pay l
  | .earlyDivision acct _ =>
      (∃ pay, PayFam2 hk pos S₁ S₂ pay ∧ acct.grants = fun l => hold l ++ pay l) ∨
        acct.grants = g₀
  | .discrepancy _ _ _ => False

/-- **Every outcome of a layout payment from two slots has the shape `NarrowShape2`.** -/
lemma leaves_payLayoutNarrow_two {K : ℕ} (inp : EnclosedLevelInput n K k) (L : PayLayout k)
    {S₂ : CakeSlot} (hL : L.others = [S₂]) (pl : LPlan k) :
    Leaves (NarrowShape2 L.hk pl.titleEquiv.symm L.run S₂ L.hold L.acct.grants)
      (payLayoutNarrow inp L pl) := by
  classical
  unfold payLayoutNarrow
  rw [hL]
  refine (leaves_payTwoSlot L.hk inp.reader L.run S₂ L.bankVal L.runRef inp.G pl.p inp.r_ref
    pl.titleEquiv pl.h _).bind fun out hout => ?_
  cases out with
  | verified grants tail ogv tv =>
      refine .pure ?_
      split_ifs
      · exact ⟨grants, hout, rfl⟩
      · exact Or.inl ⟨grants, hout, rfl⟩
  | discrepant piece pv i₁ i₂ =>
      dsimp only
      split_ifs
      · exact (Leaves.triv _).map fun _ _ => Or.inr rfl
      · exact .pure (Or.inr rfl)

/-- **A two-slot payment in the stock's order adds at most two runs per joint block**, when the two
slots are disjoint. -/
lemma blockRuns_payFam2 {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (hcg : ContigBlk (blk ∘ (stockOrder k).symm)) {S₁ S₂ : CakeSlot}
    (hS : Disjoint S₁.toSet S₂.toSet) {pay : Fin k → List CakeSlot}
    (hpay : PayFam2 hk (stockOrder k) S₁ S₂ pay) :
    blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card := by
  classical
  obtain ⟨x, F₁, F₂, hF₁, hF₂, hset, -⟩ := hpay
  set g₁ := OracleDenseBlockPrelim.famGrants F₁ (stockOrder k) ∅
  set g₂ := OracleDenseBlockPrelim.famGrants F₂ (stockOrder k) ∅
  have hg₁ : ∀ l, TK.slotListSet (g₁ l) = (F₁ (stockOrder k l)).toSet := by
    intro l; simp [g₁, OracleDenseBlockPrelim.famGrants, TK.slotListSet_singleton]
  have hg₂ : ∀ l, TK.slotListSet (g₂ l) = (F₂ (stockOrder k l)).toSet := by
    intro l; simp [g₂, OracleDenseBlockPrelim.famGrants, TK.slotListSet_singleton]
  have hsub₁ : ∀ l, (F₁ (stockOrder k l)).toSet ⊆ S₁.toSet := fun l =>
    (hF₁.subset_shell _).trans (S₁.suffixAt_subset x)
  have hsub₂ : ∀ l, (F₂ (stockOrder k l)).toSet ⊆ S₂.toSet := fun l => hF₂.subset_shell _
  have hpw : ∀ {F : Fin k → CakeSlot} {X : CakeSlot}, IsConsecutiveShellPartition hk X F →
      GrantsPW (OracleDenseBlockPrelim.famGrants F (stockOrder k) ∅) := by
    intro F X hF
    refine ⟨fun l => ?_, fun l₁ l₂ hne => ?_⟩
    · simp [OracleDenseBlockPrelim.famGrants, SlotsPW]
    · simp only [OracleDenseBlockPrelim.famGrants, Finset.notMem_empty, ↓reduceIte,
        TK.slotListSet_singleton]
      exact hF.pairwise_disjoint (fun h => hne ((stockOrder k).injective h))
  have hle : blockRuns blk pay ≤ blockRuns blk g₁ + blockRuns blk g₂ :=
    blockRuns_le_of_union blk (fun l => by rw [hset l, hg₁, hg₂]) (hpw hF₁) (hpw hF₂)
      (fun l l' => by rw [hg₁, hg₂]; exact hS.mono (hsub₁ l) (hsub₂ l'))
  have h₁ : blockRuns blk g₁ ≤ (Finset.univ.image blk).card + (∅ : Finset (Fin k)).card :=
    OracleDenseBlockPrelim.blockRuns_famGrants_le hF₁ blk (stockOrder k) hcg ∅
  have h₂ : blockRuns blk g₂ ≤ (Finset.univ.image blk).card + (∅ : Finset (Fin k)).card :=
    OracleDenseBlockPrelim.blockRuns_famGrants_le hF₂ blk (stockOrder k) hcg ∅
  simp only [Finset.card_empty, add_zero] at h₁ h₂
  omega

/-- A two-slot payment holds at most four pieces per title. -/
lemma payLen_of_fam2 {hk : 1 ≤ k} {pos : Fin k → Fin k} {S₁ S₂ : CakeSlot}
    {pay : Fin k → List CakeSlot} (hpay : PayFam2 hk pos S₁ S₂ pay) (l : Fin k) :
    (pay l).length ≤ 4 := by
  obtain ⟨-, -, -, -, -, -, hl⟩ := hpay
  have := hl l
  split_ifs at this <;> omega

/-- The empty payment adds no run. -/
lemma blockRuns_nil_le {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (hcg : ContigBlk (blk ∘ (stockOrder k).symm)) :
    blockRuns blk (fun _ : Fin k => ([] : List CakeSlot)) ≤ 2 * (Finset.univ.image blk).card := by
  classical
  have hc : blockRuns blk (fun _ : Fin k => ([] : List CakeSlot)) =
      blockRuns blk (OracleDenseBlockPrelim.famGrants (fun _ => OracleDenseFinePrelim.e0)
        (stockOrder k) ∅) := by
    refine blockRuns_congr blk fun b => ?_
    ext x
    simp [mem_grantUnion, OracleDenseBlockPrelim.famGrants, TK.slotListSet_singleton,
      OracleDenseFinePrelim.e0_toSet]
  have h := OracleDenseBlockPrelim.blockRuns_famGrants_le (OracleDenseFinePrelim.consec_e0 hk)
    blk (stockOrder k) hcg ∅
  rw [hc]
  simp only [Finset.card_empty, add_zero] at h
  omega

end PayTwo

/-! ## Part 4: The extended invariant of the grants of an exit

Every exit pays from the pool `[C₀, R]` in the stock's order, on top of grants that decompose like
those of the retained account. So the payment adds two consecutive families besides the shell
grants, hence at most two runs per joint block (`frag_of_decomp_pay2_b`). -/

section Frag

open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The extended invariant from a decomposition, with a payment.** As `frag_of_decomp_b`, for
grants `g` followed by a payment `pay` that is one consecutive family in the stock's order. -/
theorem frag_of_decomp_pay2_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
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
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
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
  have hrunsU : blockRuns blk (fun l => pl l ++ pay l) ≤ blockRuns blk pl + blockRuns blk pay :=
    blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) hpwpl' hpwpay hdpp
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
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
      have hB3 : 5 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 5 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact OracleDenseF5Recut.frag2_perm hfrag hperm

end Frag

section FragPool

open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The grants of the account on the pool, with a payment from two disjoint slots in the stock's
order, satisfy the extended invariant.** -/
theorem frag_poolGrants_pay2 (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l =>
      poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l =>
      poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++ pay l := by
  classical
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR
  have hX := OracleDenseF5Recut.sum_Xret_le hr dst Fs suf
  have hlenR : (d.E.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [List.length_map]; exact hh.ctx.recHeld_len hh.children.Elen dst
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  refine frag_of_decomp_pay2_b (Fs := Fs) hc dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (OracleDenseF5Recut.rebal_part hr hpart) ∅ (by simp)
    (fun l => Xret inp r dst Fs suf l ++
      (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else [])) ?_ hrunsP hpaylen hpw
    (fun l => ?_)
  · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []).length =
        (d.E.map TK.WeightedSlot.slot).length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e]
    omega
  · have h := OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
    unfold poolGrants
    rw [OracleDenseF5Recut.mkF5Data_depot hk]
    refine (h.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

end FragPool

/-! ## Part 5: The arithmetic of the funding test

After close shares on a small held chart, the runner reads the anchor in the attaining row `u` and
calls the signal *funded* when `R_u ≥ t_F c_u` with `t_F = N^{-85}` (Section F.5, `g ≥ t c_0`).
In a funded row the anchor is at least `t_F / 2` of the pool `B_u = c_u + R_u` (`funded_pool`).
When the signal is not funded, the reserve holds most of every row's account, so the anchor is at
most `6 t_F` times the reserve in every row, and every demand falls below `N^{-83}` times the
reserve (`unfunded_rows`). Whatever the signal, the held chart leaves room for the account on the
pool (`pool_room`). -/

section Funding

variable {k : ℕ}

lemma ypow_small (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) : ypow k m ≤ 1 / 1000 :=
  (ypow_anti hk hm).trans (ypow_one_le hk)

/-- **Room for the account on the pool.** With `s ≤ N^{-996} U`, `U = s + c + R`, a physical held
chart `E` with `N^{-84} E ≤ s`, and `α ≥ N^{-22}`, the extra shortfall of the account on the pool
fits a quarter of its tolerance. -/
lemma pool_room (hk : 1 ≤ k) {α s c R E U : ℝ} (hα : ypow k 22 ≤ α) (hα1 : α ≤ 1)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hR0 : 0 ≤ R) (hU : U = s + c + R)
    (hs : s ≤ ypow k 996 * U) (hE : ypow k 84 * E ≤ s) :
    α / 2 * s + 24 * θf k * (c + R) + 2 * E ≤ α / 4 * (c + R) := by
  unfold θf
  have e1 : ypow k 83 = ypow k 22 * ypow k 61 := ypow_add' k (by norm_num)
  have e2 : ypow k 996 = ypow k 84 * (ypow k 22 * ypow k 890) := by
    rw [← ypow_add' k (rfl : 22 + 890 = 912), ← ypow_add' k (by norm_num : 84 + 912 = 996)]
  have h61 := ypow_small hk (show 1 ≤ 61 by norm_num)
  have h890 := ypow_small hk (show 1 ≤ 890 by norm_num)
  have h22 := ypow_pos hk 22
  have h84 := ypow_pos hk 84
  have h61p := (ypow_pos hk 61).le
  have h890p := (ypow_pos hk 890).le
  have h22le := ypow_le_one hk 22
  have h84le := ypow_le_one hk 84
  rw [e1]
  rw [e2] at hs
  generalize ypow k 22 = y at *
  generalize ypow k 61 = p at *
  generalize ypow k 890 = q at *
  generalize ypow k 84 = f at *
  subst hU
  set w := f * (y * q) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 1000 := by
    have : y * q ≤ 1 * (1 / 1000) := mul_le_mul h22le h890 h890p zero_le_one
    have : f * (y * q) ≤ 1 * (1 * (1 / 1000)) := mul_le_mul h84le this (by positivity) zero_le_one
    linarith
  have hcR : 0 ≤ c + R := by linarith
  -- the held chart is a negligible part of the pool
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
  have hq : q * (y * (c + R)) ≤ 1 / 1000 * (y * (c + R)) := mul_le_mul_of_nonneg_right h890 hyR
  have hp : p * (y * (c + R)) ≤ 1 / 1000 * (y * (c + R)) := mul_le_mul_of_nonneg_right h61 hyR
  have hαc : y / 4 * (c + R) ≤ α / 4 * (c + R) := mul_le_mul_of_nonneg_right (by linarith) hcR
  nlinarith

/-- **A funded row.** If `t c_u ≤ R_u` with `0 < t ≤ 1`, the anchor is at least `t / 2` of the
pool. -/
lemma funded_pool {t c R : ℝ} (ht1 : t ≤ 1) (hR0 : 0 ≤ R) (hfund : t * c ≤ R) :
    t * (c + R) ≤ 2 * R := by
  have : t * R ≤ R := by nlinarith
  linarith

/-- **The rows of an unfunded call.** If the attaining row has `R_u < t c_u`, every held chart is
at most `e ≤ 1/8` of its account, and the shares agree within `g ≤ t ≤ 1/1000`, then every row has
`R_a < 6 t c_a`, and the attaining row's anchor is below a quarter of its account. -/
lemma unfunded_rows {e g t : ℝ} (he : e ≤ 1 / 8) (hg0 : 0 ≤ g) (hg : g ≤ t) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 1000) {s c R U : Fin k → ℝ} (hU : ∀ a, U a = s a + c a + R a)
    (hUpos : ∀ a, 0 < U a) (hs0 : ∀ a, 0 ≤ s a) (hR0 : ∀ a, 0 ≤ R a) (hs : ∀ a, s a ≤ e * U a)
    (hshC : ∀ a b, |c a / U a - c b / U b| < g) (hshR : ∀ a b, |R a / U a - R b / U b| < g)
    {u : Fin k} (hunf : R u < t * c u) :
    (∀ a, R a < 6 * t * c a) ∧ R u < 1 / 4 * U u := by
  have hUu := hUpos u
  have hcu0 : 0 ≤ c u := by
    by_contra h
    push Not at h
    have : t * c u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h.le
    linarith [hR0 u]
  have hcuU : c u ≤ U u := by linarith [hU u, hs0 u, hR0 u]
  -- the reserve holds at least `7/16` of the attaining row's account
  have hcu : 7 / 16 * U u ≤ c u := by
    have h1 : U u ≤ e * U u + c u + t * c u := by linarith [hU u, hs u]
    have h2 : e * U u ≤ 1 / 8 * U u := mul_le_mul_of_nonneg_right he hUu.le
    have h3 : t * c u ≤ c u := by nlinarith
    nlinarith
  have hRu : R u < t * U u := lt_of_lt_of_le hunf (mul_le_mul_of_nonneg_left hcuU ht0)
  refine ⟨fun a => ?_, by nlinarith⟩
  have hUa := hUpos a
  have h1 : 7 / 16 ≤ c u / U u := by rw [le_div_iff₀ hUu]; linarith
  have h2 : R u / U u < t := by rw [div_lt_iff₀ hUu]; linarith
  have h3 := (abs_lt.mp (hshC a u)).1
  have h4 := (abs_lt.mp (hshR a u)).2
  have h5 : 3 / 8 * U a < c a := by
    have : 3 / 8 < c a / U a := by linarith
    rwa [lt_div_iff₀ hUa] at this
  have h6 : R a < 2 * t * U a := by
    have : R a / U a < 2 * t := by linarith
    rwa [div_lt_iff₀ hUa] at this
  nlinarith

/-- `6 N^{-85} ≤ N^{-83}`. -/
lemma six_tF_le (hk : 1 ≤ k) : 6 * ypow k 85 ≤ ypow k 83 := by
  have e : ypow k 85 = ypow k 83 * ypow k 2 := ypow_add' k (by norm_num)
  have h2 : ypow k 2 ≤ 1 / 1000 := ypow_small hk (by norm_num)
  have h83 := (ypow_pos hk 83).le
  rw [e]; nlinarith

/-- `g_gap ≤ N^{-85}`. -/
lemma gGap_le_tF (hk : 1 ≤ k) : gGap k ≤ ypow k 85 := by
  unfold gGap; exact ypow_anti hk (by norm_num)

end Funding

/-! ## Part 6: Paying a certified batch from the pool

The private-price payment of Lemma D.1 pays on the grants of the account on the pool. `payOnPool`
reads the table of the grants, the pool in every row and the paying slot in the reference row, and
pays a plan certified on the recorded table in the stock's order
(`OracleDenseNarrowPay.payLayoutNarrow`). When some plan is certified on the true table, every
outcome is verified and has the shape of a two-slot payment (`payOnPool_spec`). The plan itself
comes from the entrance fit of the attaining row's class (`fitPlan_pool`): on the heavy private
incidences of a class, each new grant has one value throughout the class, so the table in units
of the pool is the normalized entrance table scaled by `σ_c(W) / B_c` plus title offsets. -/

section PayOnPool

open LeanCubic.UpperBound.OracleDenseProp334 (LPlan LCert PayLayout readHold readBank readCost
  gTable ScOK tailEntry readHold_spec readBank_spec payCost lplan_exists)
open LeanCubic.UpperBound.OracleDenseNarrowPay (payLayoutNarrow payCostNarrow)

variable {n K k : ℕ}

open Classical in
/-- **Pay a certified batch from the pool `[run, other]`**, on the grants of the account `acct`. -/
noncomputable def payOnPool (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (run other : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (readHold inp acct.grants).bind fun T =>
  (readBank inp [run, other]).bind fun bank =>
  (readSlotIn (inp.reader inp.r_ref) run).bind fun rr =>
    if hpl : ∃ pl : LPlan k, LCert inp bank pl ∧ pl.sc = T then
      payLayoutNarrow inp ⟨hk, acct, acct.grants, run, [other], bank, rr⟩
        { Classical.choose hpl with titleEquiv := (stockOrder k).symm }
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- Queries of `payOnPool`. -/
noncomputable def payOnPoolCost (inp : EnclosedLevelInput n K k) (acct : EnclosedAccount k) : ℕ :=
  readCost inp acct.grants + (2 * k + (1 + (8 * k + inp.activeEdges.card + 9)))

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Paying from the pool.** If the account is valid with a positive value in every row, its held
chart is the pool `[run, other]`, `run` holds a fraction `N^{-40}` of the pool in the reference
row, and some plan is certified on the true table, then every outcome is verified, has the shape
of a two-slot payment in the stock's order on the account's grants, and holds at most
`max 1 (3 |E|)` slots if it is an account. -/
theorem payOnPool_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k) {acct : EnclosedAccount k}
    {run other : CakeSlot} (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a)
    (hpw : PwDisj [run, other]) (hset : TK.slotListSet [run, other] = TK.wslotSet acct.E)
    (hcov : SlotCover inp.W_slot acct.grants [run, other])
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [run, other]) ≤
      inp.mval V inp.r_ref run.toSet)
    (hcomp : ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a (TK.slotListSet [run, other])) pl ∧
      pl.sc = gTable V inp acct.grants) :
    RWTree.Spec V (fun out => out.Sem C_w V inp ∧
        NarrowShape2 hk (stockOrder k) run other acct.grants acct.grants out ∧
        ∀ acct' kind, out = .earlyDivision acct' kind → acct'.E.length ≤ max 1 (3 * acct.E.length))
      (payOnPoolCost inp acct) (payOnPool inp hk acct run other) := by
  classical
  unfold payOnPool payOnPoolCost
  refine (readHold_spec V inp (fun t => hcov.grants_pw t)).bind fun T hT => ?_
  refine (readBank_spec V inp hpw).bind fun bank hbank => ?_
  refine (readSlotIn_spec V _ run).bind fun rr hrr => ?_
  have hbank' : bank = fun a => inp.mval V a (TK.slotListSet [run, other]) := funext hbank
  subst hT hbank'
  rw [dite_eq_left hcomp]
  set pl := Classical.choose hcomp with hpl_def
  obtain ⟨hcert, hsc⟩ := Classical.choose_spec hcomp
  set L : PayLayout k := ⟨hk, acct, acct.grants, run, [other],
    fun a => inp.mval V a (TK.slotListSet [run, other]), rr⟩
  have hL : L.Valid V inp := by
    refine ⟨hacct, hpos, hpw, hset, hcov, fun a => rfl, hrr, ?_⟩
    show ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [run, other]) ≤ rr
    rw [hrr]; exact hrun
  have hsc' : ScOK V inp L { pl with titleEquiv := (stockOrder k).symm } := by
    intro a b hab
    show pl.sc a b = inp.score V acct.grants a b
    rw [hsc]; unfold gTable; rw [ite_eq_left hab]
  have hcert' := OracleDenseFinePrelim.lcert_order hcert (stockOrder k).symm
  have hspec := OracleDenseNarrowPay.payLayoutNarrow_spec C_w hCw hinp hdense hL hsc' hcert'
    (by show 1 + 2 ≤ 100 * k + 10; omega)
  have hleaves := leaves_payLayoutNarrow_two inp L (S₂ := other) rfl
    { pl with titleEquiv := (stockOrder k).symm }
  have hcomb := OracleDenseNarrowPay.spec_and_leaves hspec hleaves
  refine (hcomb.mono_post ?_).mono_budget ?_
  · intro out ho
    obtain ⟨⟨hsem, hfrag⟩, hshape⟩ := ho
    refine ⟨hsem, by simpa using hshape, fun acct' kind hout => ?_⟩
    subst hout
    exact hfrag.1
  · unfold payCostNarrow payCost
    have h0 : L.others.length = 1 := rfl
    rw [h0]
    omega

/-- The shortfall of a pool account's table, in units of the pool. -/
lemma pool_table_short {acct : EnclosedAccount k} {P : List CakeSlot} {t : ℝ}
    (hacct : acct.Valid V inp) (hE : acct.E = plainEntries P 0) (hG : acct.G_div = inp.G)
    (hpos : ∀ a, 0 < inp.mval V a (TK.slotListSet P))
    (hshort : ∀ a, inp.G.rowShortfall (acct.effScore V inp) acct.M_acct a ≤
      t * inp.mval V a (TK.slotListSet P)) (a : Fin k) :
    inp.G.rowShortfall (fun a l => gTable V inp acct.grants a l / inp.mval V a (TK.slotListSet P))
      acct.M_acct a ≤ t := by
  have hM : inp.G.IsPerfectMatching acct.M_acct := by
    have := hacct.matching; rw [hG] at this; exact this
  have h1 := OracleDensePayPlan.rowShortfall_div_le inp.G (gTable V inp acct.grants)
    (fun a => inp.mval V a (TK.slotListSet P)) acct.M_acct (hpos a) (hM a)
  have h2 : inp.G.rowShortfall (gTable V inp acct.grants) acct.M_acct a =
      inp.G.rowShortfall (acct.effScore V inp) acct.M_acct a := by
    refine OracleDensePlacements.rowShortfall_congr (fun a' t ht => ?_) hM a
    unfold gTable EnclosedAccount.effScore
    rw [ite_eq_left ht, hE, OracleDenseAuditF5.refundVal_plain, add_zero]
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (hpos a)]
  exact hshort a

/-- `8 k² (a_j / k) ≤ 1`. -/
lemma atol_aff (hinp : inp.Valid j₀ V) : 8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) ≤ 1 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have h := OracleDensePayPlan.a_tol_le hk inp.j
  have e : 8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) =
      8 * ((k : ℝ) * a_tol TK.A_trial k inp.j) := by
    field_simp
  rw [e]; linarith

/-- **The private-price plan from the entrance fit, on the pool.** If the account holds the pool,
its shortfall fits the tolerance `a_j / k` of the pool, and the fit error of class `c` in units of
the pool is at least `k N^{-2000}`, a plan deleting a heavy private batch of the class is certified
on the true table. -/
theorem fitPlan_pool (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {acct : EnclosedAccount k} {P : List CakeSlot} (hacct : acct.Valid V inp)
    (hE : acct.E = plainEntries P 0) (hG : acct.G_div = inp.G)
    (hpos : ∀ a, 0 < inp.mval V a (TK.slotListSet P))
    (hshort : ∀ a, inp.G.rowShortfall (acct.effScore V inp) acct.M_acct a ≤
      a_tol TK.A_trial k inp.j / k * inp.mval V a (TK.slotListSet P))
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (c : Fin inp.numCls)
    (hb : (k : ℝ) * ypow k 2000 ≤
      sv (inp.clsRep c) / inp.mval V (inp.clsRep c) (TK.slotListSet P) *
        (OracleDenseStockPrelim.fitC inp sv c).b) :
    ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a (TK.slotListSet P)) pl ∧
      pl.sc = gTable V inp acct.grants := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set B : Fin k → ℝ := fun a => inp.mval V a (TK.slotListSet P) with hB
  set T : Fin k → Fin k → ℝ := fun a l => gTable V inp acct.grants a l / B a with hT
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp T
  set M := OracleDensePrelim.optMatch inp T
  have hsupp : inp.G.IsSupportingSubsidy T M (inp.G.minSubsidy T M) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne T hMmem hopt
  set r := inp.clsRep c
  have hsr : 0 < sv r := by rw [hsv]; exact hinp.mval_pos r
  set lam := sv r / B r with hlam
  have hlam_pos : 0 < lam := div_pos hsr (hpos r)
  set fit := OracleDenseStockPrelim.fitC inp sv c
  set fit' := chooseOptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp c)
    (OracleDensePrelim.dLev inp) (fun i l => lam * OracleDensePrelim.normTable inp sv i l)
  have hb' : fit'.b = lam * fit.b := OracleDensePayPlan.optimalPrivateFit_b_smul fit hlam_pos fit'
  have hbpos : 0 < fit'.b := by
    rw [hb']; exact lt_of_lt_of_le (mul_pos hk0 (ypow_pos hk 2000)) hb
  set cf : Fin k → ℝ := fun l => inp.mval V r (TK.slotListSet (acct.grants l)) / B r with hcf
  have hshift : ∀ e ∈ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp c)
      (OracleDensePrelim.dLev inp),
      T e.1 e.2 = lam * OracleDensePrelim.normTable inp sv e.1 e.2 + 0 + cf e.2 := by
    intro e he
    have hmem := BipOpenGraph.mem_heavyPrivateEdges.mp he
    have hcls : inp.cls e.1 = c := by simpa [OracleDenseStockPrelim.clsSet] using hmem.2.1
    have hbk : B e.1 = B r := OracleDensePayPlan.mval_cls hinp hcls _
    have hsve : sv e.1 = sv r := by rw [hsv, hsv]; exact OracleDensePayPlan.mval_cls hinp hcls _
    have hgr : inp.mval V e.1 (TK.slotListSet (acct.grants e.2)) =
        inp.mval V r (TK.slotListSet (acct.grants e.2)) := OracleDensePayPlan.mval_cls hinp hcls _
    have hedge : (e.1, e.2) ∈ inp.G.edges := hmem.1
    have hsv0 : sv r ≠ 0 := hsr.ne'
    have hR0 : B r ≠ 0 := (hpos r).ne'
    simp only [hT, hcf, gTable, ite_eq_left hedge, EnclosedLevelInput.score,
      OracleDensePrelim.normTable, hbk, hgr, hlam, hsve]
    field_simp
    ring
  obtain ⟨Bt, hBsub, -, hwt, -, hloss, -⟩ := fit'.exists_payable_subset (A_true := T)
    (r := fun _ => (0 : ℝ)) (c := cf) hbpos (fun e he => hshift e he) hMmem hsupp
  have hBH : Bt ⊆ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp c)
      (OracleDensePrelim.dLev inp) :=
    hBsub.trans (fit'.payableEdges_subset _ _ _)
  have hBG : Bt ⊆ inp.G.edges := fun e he => (BipOpenGraph.mem_heavyPrivateEdges.mp (hBH he)).1
  have hBne : Bt.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  have hcut : levelCutoff K inp.j = OracleDensePrelim.dLev inp := by
    unfold levelCutoff OracleDensePrelim.dLev
    simp [hdense]
  have hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      ⟨inp.G.edges \ Bt⟩ inp.j := by
    refine OracleDenseStockPrelim.privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hBG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt.le
    rw [hcut]
    exact (BipOpenGraph.mem_heavyPrivateEdges.mp (hBH he)).2.2.2
  have hM₀ : inp.G.IsPerfectMatching acct.M_acct := by
    have := hacct.matching; rw [hG] at this; exact this
  have ht0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp (sc := gTable V inp acct.grants)
    (bk := B) hBG hBne (η := fit'.b) (by rw [hb']; exact hb)
    (fun i l hil => hloss (i, l) hil) hM₀ ht0 (atol_aff hinp)
    (fun a => pool_table_short hacct hE hG hpos hshort a) (Or.inl ⟨inp.j, le_rfl, hev⟩)
  exact ⟨pl, hcert, hsc⟩

end PayOnPool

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
          refine ordinaryBatch_dense_any hj1 hdense hS' (q := 1000) (by norm_num) le_rfl hd hScard
            ?_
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
            ((if l = j then
              ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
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
          show T₀ a t +
            (if exCond R_T (j, h) then exShift z (some (j, h)) else fun _ _ => 0) a t = _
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


/-! ## Part 8: The exchange hosts on the account on the pool

The witness of a signed demand lies on two whole stock slots `H₁ ⊇ X` and `H₂ ⊇ Y` at the depot of
the retained layout, and every title `t` holds its home backup whole. We split each host around its
arm (`restAround`), remove the backups and the two hosts from the grants (`exBaseOf`), and get the
decomposition of the working slot outside the pool that the exchange placement needs
(`piecesValid_exch`). -/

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

lemma exBaseOf_sub (g : Fin k → List CakeSlot) (d : Fin k) (bk : Fin k → CakeSlot)
    (H₁ H₂ : CakeSlot)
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
theorem piecesValid_exch {W : CakeSlot} {P : List CakeSlot} {g : Fin k → List CakeSlot}
    (hcov : SlotCover W g P)
    {d : Fin k} {bk : Fin k → CakeSlot} {H₁ H₂ X Y : CakeSlot} (hbk : ∀ t, bk t ∈ g t)
    (hH₁ : H₁ ∈ (g d).erase (bk d)) (hH₂ : H₂ ∈ ((g d).erase (bk d)).erase H₁)
    (hX : X.toSet.Nonempty → X.toSet ⊆ H₁.toSet) (hY : Y.toSet.Nonempty → Y.toSet ⊆ H₂.toSet) :
    OracleLastStep2.PiecesValid (W.toSet \ TK.slotListSet P) (exBaseOf g d bk H₁ H₂)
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
    have hU : (⋃ t, TK.slotListSet (g t)) = W.toSet \ TK.slotListSet P := by
      have hd : Disjoint (⋃ t, TK.slotListSet (g t)) (TK.slotListSet P) := by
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
at most eight more further pieces, and a payment from the pool adds two consecutive families
(`frag_exchHold2`). -/

section ExchFrag

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The further pieces of the account on the pool. -/
noncomputable def XaOf (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (dst : Fin 2)
    (Fs : Fin k → CakeSlot) (suf : CakeSlot) (d : F5Data k) (l : Fin k) : List CakeSlot :=
  Xret inp r dst Fs suf l ++ (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else [])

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
      (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
        (XaOf inp r dst Fs suf d t : Multiset CakeSlot) := by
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
        (([atom r.lay.S (.home t 0), atom r.lay.S (.home t 1)] : List CakeSlot) :
          Multiset CakeSlot)) +
        (if t = depot₀ inp then
          (((ex5 r.lay.S.numForeground dst).map (atom r.lay.S) : List CakeSlot) : Multiset CakeSlot)
          else 0) + Rst := by
    refine ⟨(((if t = depot₀ inp then [Fs t, suf] else []) : List CakeSlot) : Multiset CakeSlot) +
      (((armsAt r.lay t).map (atom r.lay.S) : List CakeSlot) : Multiset CakeSlot) +
      (((if t = depot₀ inp then r.lay.depT.map Prod.fst else []) : List CakeSlot) :
        Multiset CakeSlot) +
      (((if t = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []) : List CakeSlot) :
        Multiset CakeSlot), ?_⟩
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
  have hex : (↑[atom S (.sp i₁), atom S (.sp i₂)] : Multiset CakeSlot) ≤
      (ex5L : Multiset CakeSlot) := by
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
      (OracleLastStep2.ownedHold (exBaseOf g dep bk H₁ H₂) (exHosts g dep bk H₁ H₂ X Y).piece own
        t : Multiset CakeSlot) + outOf Eh dep bk H₁ H₂ t := by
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
    calc {bk t} + (if t = dep then ↑[H₁, H₂] else 0) +
          (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot)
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
    calc {bk t} + (if t = dep then ↑[H₁, H₂] else 0) +
          (exBaseOf g dep bk H₁ H₂ t : Multiset CakeSlot)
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
  have hl : ∀ t, (g t).length =
      1 + (if t = dep then 2 else 0) + (exBaseOf g dep bk H₁ H₂ t).length := by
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

/-- The account on the pool decomposes into the family, the further pieces and the recut
grants. -/
lemma poolGrants_perm (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l).Perm
      (famOf r.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅ l ++
        XaOf inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
          (r.st.anchorHost.suffixAt xR) (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) l ++
        recut dst l) := by
  have h := OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
    (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
  unfold poolGrants XaOf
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
      ≤ ∑ t, ((famOf L Fs Eh t).length + (if t ∈ Eh then 2 else 0)) :=
        Finset.sum_le_sum fun t _ => h t
    _ = ∑ t, (famOf L Fs Eh t).length + 2 * Eh.card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_comm]

/-- **The holdings of an exchange candidate, with a payment in the stock's order, satisfy the
extended invariant.** -/
theorem frag_exchHold2 (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (X Y : CakeSlot)
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t, t ∉ Eh → own (.inl t) = t)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l => OracleLastStep2.ownedHold
      (exBaseOf (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂)))
      (exHosts (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂))
        X Y).piece own l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => OracleLastStep2.ownedHold
      (exBaseOf (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂)))
      (exHosts (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂))
        X Y).piece own l ++ pay l := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set g := poolGrants d G' xR with hg_def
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
    rw [Multiset.coe_eq_coe.mpr (poolGrants_perm (steps := steps) (recut := recut) (hP := hP)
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
        _ ≤ ((famOf r.lay Fs ∅ t : Multiset CakeSlot) +
              (XaOf inp r dst Fs suf d t : Multiset CakeSlot)) +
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
  have hlenR : (d.E.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [List.length_map]; exact hh.ctx.recHeld_len hh.children.Elen dst
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  have hsXa : ∑ t, (XaOf inp r dst Fs suf d t).length ≤
      1007 * GlobalComplexity.stockM K inp.j + 35 := by
    unfold XaOf
    rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []).length =
        (d.E.map TK.WeightedSlot.slot).length := by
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
    have := (poolGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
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
  exact frag_of_decomp_pay2_b (Fs := Fs) hh.ctx dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (OracleDenseF5Recut.rebal_part hr hpart) Eh hEh X'' hX hrunsP hpaylen hpw hperm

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

/-! ## Part 11: The ordered placement from two slots, and the grants of the pool account

`OracleDenseFinePrelim.runPlacementOrd_spec` proves the guarantees of the ordered placement for a
pool of one slot. We restate it for the pool `[C₀, R]` of two slots (`runPlacementOrd_spec2`): the
proof is the same, and a verified payment adds two consecutive families (`PlShape2`). The grants of
the pool account itself satisfy the extended invariant (`frag_poolGrants`). -/

section PlaceTwo

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves payLayoutNarrow payLayoutNarrow_spec
  costNarrow)
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseFinePrelim (runPlacementOrd lcert_order)

variable {n K k : ℕ}

/-- The shape of a placement outcome paid from two slots in the order `σ`. -/
def PlShape2 {m : ℕ} {ι C : Type} [Fintype ι] (P : Placement k m ι C) (σ : Fin k ≃ Fin k)
    (S₂ : CakeSlot) : PlOutcome k → Prop
  | .done out => ∃ c, NarrowShape2 P.hk σ.symm P.run S₂ (P.hold c) P.acct.grants out
  | .declined => True

/-- **Every outcome of the ordered placement from two slots has the shape `PlShape2`**. -/
lemma leaves_runPlacementOrd2 {m : ℕ} {ι C : Type} [Fintype ι] (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) {S₂ : CakeSlot} (hP : P.others = [S₂]) (σ : Fin k ≃ Fin k) :
    Leaves (PlShape2 P σ S₂) (runPlacementOrd inp P σ) := by
  classical
  unfold runPlacementOrd
  refine (Leaves.triv _).bind fun T₀ _ => (Leaves.triv _).bind fun bank _ =>
    (Leaves.triv _).bind fun rr _ => (Leaves.triv _).bind fun pv _ => ?_
  split_ifs with hM hsel
  · refine (Leaves.triv _).bind fun T₁ _ => ?_
    split_ifs with hpl
    · exact (leaves_payLayoutNarrow_two inp _ hP _).map fun out h => ⟨_, h⟩
    · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The ordered placement from two slots** has the guarantees of `runPlacementOrd_spec`, and
every outcome has the shape `PlShape2`. -/
theorem runPlacementOrd_spec2 {m : ℕ} {ι C : Type} [Fintype ι] [Fintype C]
    (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {P : Placement k m ι C} (hP : P.Valid V inp)
    {S₂ : CakeSlot} (htwo : P.others = [S₂]) (σ : Fin k ≃ Fin k) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        (∀ hM : inp.G.perfectMatchings.Nonempty, P.Pays V inp hM → ∃ out, o = .done out) ∧
        PlShape2 P σ S₂ o ∧
        ∀ out, o = .done out → ∀ acct' kind, out = .earlyDivision acct' kind →
          acct'.E.length ≤ max 1 (3 * P.acct.E.length))
      (costNarrow inp P) (runPlacementOrd inp P σ) := by
  classical
  have hnar : P.others.length + 2 ≤ 100 * k + 10 := by rw [htwo]; simp
  suffices hmain : RWTree.Spec V (fun o => o.Sem C_w V inp ∧
      (∀ hM : inp.G.perfectMatchings.Nonempty, P.Pays V inp hM → ∃ out, o = .done out) ∧
      ∀ out, o = .done out → ∀ acct' kind, out = .earlyDivision acct' kind →
          acct'.E.length ≤ max 1 (3 * P.acct.E.length))
      (costNarrow inp P) (runPlacementOrd inp P σ) by
    exact (OracleDenseNarrowPay.spec_and_leaves hmain
      (leaves_runPlacementOrd2 inp P htwo σ)).mono_post
      fun o h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩
  have hcov0 := hP.cover P.c₀
  unfold runPlacementOrd costNarrow
  refine (readHold_spec V inp (fun t => hcov0.grants_pw t)).bind fun T₀ hT₀ => ?_
  refine (readBank_spec V inp hP.pool_pw).bind fun bank hbank => ?_
  refine (readSlotIn_spec V _ P.run).bind fun rr hrr => ?_
  refine (readProbes_spec V inp P.probes).bind fun pv hpv => ?_
  have hbank' : bank = P.bankTrue V inp := funext hbank
  have hpv' : pv = P.pvTrue V inp := funext fun i => funext fun a => hpv i a
  subst hT₀ hbank' hpv'
  by_cases hM : inp.G.perfectMatchings.Nonempty
  · rw [dite_eq_left hM]
    by_cases hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c)
    · have hsel' : ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_left hsel']
      set c := Classical.choose hsel' with hc
      have hcspec : ModelOK inp hM (P.model V inp c) (P.thr c) := Classical.choose_spec hsel'
      have hcov := hP.cover c
      have hle : readCost inp (P.hold c) ≤ P.maxRead inp :=
        Finset.le_sup (f := fun c => readCost inp (P.hold c)) (Finset.mem_univ c)
      refine ((readHold_spec V inp (fun t => hcov.grants_pw t)).bind
        (q₂ := P.payQ inp + 2 * (P.others.length + 2))
        fun T₁ hT₁ => ?_).mono_budget (Nat.add_le_add_right hle _)
      subst hT₁
      by_cases hpl : ypow k 40 * P.bankTrue V inp inp.r_ref ≤ rr ∧
          ∃ pl : LPlan k, LCert inp (P.bankTrue V inp) pl ∧ pl.sc = gTable V inp (P.hold c)
      · rw [dite_eq_left hpl]
        obtain ⟨hcert, hsc⟩ := Classical.choose_spec hpl.2
        have hL : (P.layout c (P.bankTrue V inp) rr).Valid V inp := by
          refine ⟨hP.acct_valid, hP.acct_pos, hP.pool_pw, hP.pool_set, hcov, fun a => rfl, ?_,
            hpl.1⟩
          rw [hrr]; rfl
        have hscOK : ScOK V inp (P.layout c (P.bankTrue V inp) rr)
            { Classical.choose hpl.2 with titleEquiv := σ } := by
          intro a b hab
          show (Classical.choose hpl.2).sc a b = _
          rw [hsc]
          unfold gTable
          rw [ite_eq_left hab]
          rfl
        refine RWTree.Spec.map (payLayoutNarrow_spec C_w hCw hinp hdense hL hscOK
          (lcert_order hcert σ) hnar) fun out ⟨hout, hfrag⟩ => ⟨hout, fun _ _ => ⟨out, rfl⟩,
            fun out' h acct' kind hk' => ?_⟩
        cases h
        subst hk'
        exact hfrag.1
      · rw [dite_eq_right hpl]
        refine .pure ⟨trivial, fun hM' hpays => ?_, fun _ h => by cases h⟩
        exfalso
        apply hpl
        refine ⟨?_, hpays.plan c hcspec⟩
        rw [hrr]; exact hpays.run_frac
    · have hsel' : ¬ ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_right hsel']
      exact .pure ⟨trivial, fun hM' hpays => absurd hpays.sel hsel, fun _ h => by cases h⟩
  · rw [dite_eq_right hM]
    exact .pure ⟨trivial, fun hM' _ => absurd hM' hM, fun _ h => by cases h⟩

end PlaceTwo

section FragPoolNoPay

open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The grants of the account on the pool satisfy the extended invariant.** -/
theorem frag_poolGrants (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    (hpw : GrantsPW (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) := by
  classical
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR
  have hX := OracleDenseF5Recut.sum_Xret_le hr dst Fs suf
  have hlenR : (d.E.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [List.length_map]; exact hh.ctx.recHeld_len hh.children.Elen dst
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  refine frag_of_decomp_b (Fs := Fs) hc dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (OracleDenseF5Recut.rebal_part hr hpart) ∅ (by simp)
    (fun l => Xret inp r dst Fs suf l ++
      (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else [])) ?_ hpw (fun l => ?_)
  · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []).length =
        (d.E.map TK.WeightedSlot.slot).length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e]
    omega
  · have h := OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
    unfold poolGrants
    rw [OracleDenseF5Recut.mkF5Data_depot hk]
    refine (h.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

end FragPoolNoPay

/-! ## Part 12: The runner with a funded test and the built-in payments

`runProbeAndF5Fine` runs the probe, marks the anchor at every row's demand, and finds the attaining
row `u₀` (as `OracleDenseF5ProbeBridge.runProbeAndF5`). If `u₀`'s demand is a signed transfer
demand, the runner reads the witness's arms `X, Y` in every row, returns a fresh measurement if
some row's signed difference `z_a = v_a(X) - v_a(Y)` exceeds the anchor's threshold, and
otherwise extends the anchor once, to cover `K_tax |z_a|` in every row linked to the witness's
other row (Section F.5, "If necessary, we extend the anchor once"). It retains the layout opposite
to the witness, and the final attainer is `u₀` or an extending row. After close shares on a small
held chart, the signal is funded when `R_u ≥ N^{-85} c_u`. An unfunded signal goes to the
calibrated exit. A funded one pays: the auxiliary exit for an auxiliary demand, the private-price
payment of Lemma D.1 for a compression error (`fitExit`), and the signed exchange of
Proposition 3.3.4 for a transfer demand (`exchExit`). The last two pay from the pool `[C₀, R]` of
the account that grants only the held chart to the depot (`poolAcctOf`). -/

section FineRunner

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (gTable)

variable {n K k : ℕ}

/-- A witness of a signed transfer demand: its layout, the row `ro` that values the two arms
equally, the indices of the two special slots that host the arms, and the arms. -/
structure ExtraWit (k : ℕ) where
  lay : Fin 2
  ro : Fin k
  s₁ : Fin 8
  s₂ : Fin 8
  X : CakeSlot
  Y : CakeSlot

/-- The callbacks of the fine runner: the auxiliary and extra demands with their witnesses, the
default retained layout, the auxiliary exit and the calibrated exit. -/
structure FineCb (n K k : ℕ) where
  aux_p : Fin k → ℝ
  extraD : Fin k → ℝ
  extraW : Fin k → ExtraWit k
  defaultDst : Fin 2
  runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)

/-- The outcome of a branch that the specification excludes. -/
def nilF (inp : EnclosedLevelInput n K k) : EnclosedLevelOutcome k :=
  .discrepancy inp.W_slot inp.r_ref inp.r_ref

/-- The demand of row `i` before the extension. -/
noncomputable def demF (st : DensePrelimState n K k) (res : RecutProbeRes k) (cb : FineCb n K k) :
    Fin k → ℝ :=
  demOf st (DtOf res cb.extraD) cb.aux_p

/-- **The witness of row `u`'s signed demand**: the extra witness if the extra demand attains it,
and otherwise the probe's witness. -/
noncomputable def sigWit (cb : FineCb n K k) (res : RecutProbeRes k) (dem : Fin k → ℝ) (u : Fin k) :
    ExtraWit k :=
  if cb.extraD u = dem u then cb.extraW u
  else match res.wit u with
    | some w => ⟨w.lay, w.r_other, wI w.lay, spI w.lay, w.X, w.Y⟩
    | none => cb.extraW u

/-- **The extended transfer demand**: the transfer demand, raised to `|z_i|` in every row linked to
the witness's other row. -/
noncomputable def extDt (inp : EnclosedLevelInput n K k) (res : RecutProbeRes k)
    (cb : FineCb n K k) (ro : Fin k) (zR : Fin k → ℝ) : Fin k → ℝ :=
  fun i => max (DtOf res cb.extraD i)
    (if (OracleDensePrelim.linkGraph inp).Reachable i ro then |zR i| else 0)

/-- **The extension of the marks**: a new cut in every row whose demand rose, the old mark
elsewhere. -/
noncomputable def extMarks (inp : EnclosedLevelInput n K k) (A : CakeSlot) (Kt : ℝ)
    (dem dem' : Fin k → ℝ) (marks : Fin k → ℝ) : RWTree n (Fin k → ℝ) :=
  runFin k fun a => if dem a < dem' a then RWTree.askCut (inp.reader a) A.leftEnd (Kt * dem' a)
    else .pure (marks a)

/-- The pool `C ⊔ R` of an exit's data. -/
def poolL (D : SmallEData k) : List CakeSlot := D.C.toList ++ [D.R]

/-- **The account on the pool of an exit**: the grants with the held chart at the depot, and the
reserve and the anchor as the held chart. -/
def poolAcctOf (D : SmallEData k) : EnclosedAccount k :=
  ⟨fun l => D.acct.grants l ++ if l = D.d.depot then D.d.E.map TK.WeightedSlot.slot else [],
    plainEntries (poolL D) 0, D.acct.G_div, D.acct.M_acct⟩

/-- The paying slot and the other slot of the pool: the reserve or the anchor, whichever the
reference row values more. -/
noncomputable def runOther (inp : EnclosedLevelInput n K k) (D : SmallEData k) (C0 : CakeSlot) :
    CakeSlot × CakeSlot :=
  if D.RV inp.r_ref ≤ D.cV inp.r_ref then (C0, D.R) else (D.R, C0)

/-- **The private-price payment of Lemma D.1** from the pool. -/
noncomputable def fitExit (inp : EnclosedLevelInput n K k) (D : SmallEData k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    match D.C with
    | some C0 => payOnPool inp hk (poolAcctOf D) (runOther inp D C0).1 (runOther inp D C0).2
    | none => .pure (nilF inp)
  else .pure (nilF inp)

/-- The signed differences in units of the pool, as the exchange reads them:
`(v_a(Y) - v_a(X)) / B_a = -z_a / B_a`. -/
noncomputable def zPoolE (D : SmallEData k) (zR : Fin k → ℝ) (a : Fin k) : ℝ :=
  -zR a / (D.cV a + D.RV a)

/-- The range threshold of the exchange: `λ = g / (1600 (k + 1)) / (10^7 (K + 1)^3)`. -/
noncomputable def lamOf (K k : ℕ) (g : ℝ) : ℝ :=
  g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3)

/-- The exchange hosts on the pool account. -/
noncomputable def exHostsOf (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (D : SmallEData k) (w : ExtraWit k) : OracleLastStep2.ExchangeHosts k :=
  exHosts (poolAcctOf D).grants (depot₀ inp) (fun t => atom r.lay.S (.home t 0))
    (atom r.lay.S (.sp w.s₁)) (atom r.lay.S (.sp w.s₂)) w.X w.Y

/-- What the exchange needs of a retained heavy component: two rows whose signed differences rise
by at least `g`, and every row linked to the witness's other row. -/
def RetOK (inp : EnclosedLevelInput n K k) (ro : Fin k) (z : Fin k → ℝ) (g : ℝ)
    (R_T : Finset (Fin k)) : Prop :=
  ∃ R_B : Finset (Fin k), inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
    (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
    (∀ y ∈ R_B, (OracleDensePrelim.linkGraph inp).Reachable y ro) ∧
    ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B, g ≤ z i₂ - z i₁

/-- **The signed exchange of Proposition 3.3.4** from the pool, at the titles of a retained heavy
component where the signed differences of the witness's arms rise by `|z_u| / k`. -/
noncomputable def exchExit (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (D : SmallEData k) (u : Fin k) (w : ExtraWit k) (zR : Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    match D.C with
    | some C0 =>
        if hR : ∃ R_T, RetOK inp w.ro (zPoolE D zR) (|zPoolE D zR u| / k) R_T then
          (OracleDenseFinePrelim.runPlacementOrd inp
            (exchPlacementR hk (poolAcctOf D) (runOther inp D C0).1 [(runOther inp D C0).2]
              (exHostsOf inp r D w) (Classical.choose hR)
              (lamOf K k (|zPoolE D zR u| / k) / (100 * ((K : ℝ) + 1)))
              (lamOf K k (|zPoolE D zR u| / k)))
            (stockOrder k).symm).map fun o => match o with
              | .done out => out
              | .declined => nilF inp
        else .pure (nilF inp)
    | none => .pure (nilF inp)
  else .pure (nilF inp)

/-- **The stage after close shares**: read the anchor, check that the held chart is small, and
call the calibrated exit for an unfunded signal, or pay a funded one. `sig` carries the witness and
the signed differences of a signed attainer. -/
noncomputable def smallEF (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (cb : FineCb n K k) (dem : Fin k → ℝ) (u : Fin k) (sig : Option (ExtraWit k × (Fin k → ℝ)))
    (d : F5Data k) (cV : Fin k → ℝ) (acct : EnclosedAccount k)
    (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot) (R : CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
    if ∃ i, ypow k 996 * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i then .pure (nilF inp)
    else if ¬ (0 < dem u ∧ ypow k 85 * cV u ≤ fR (inp.reader u)) then
      cb.runCal (mkSE d acct held C R cV fun a => fR (inp.reader a))
    else match sig with
      | some (w, zR) => exchExit inp r (mkSE d acct held C R cV fun a => fR (inp.reader a)) u w zR
      | none =>
          if cb.aux_p u = dem u then
            cb.runAux (mkSE d acct held C R cV fun a => fR (inp.reader a)) u
          else fitExit inp (mkSE d acct held C R cV fun a => fR (inp.reader a))

/-- **Section F.5 on the marks**, with the retained layout `dst` and the final attainer `u`. -/
noncomputable def afterMarksF (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) (dem : Fin k → ℝ) (hk : 1 ≤ k) (marks : Fin k → ℝ) (dst : Fin 2)
    (u : Fin k) (sig : Option (ExtraWit k × (Fin k → ℝ))) : RWTree n (EnclosedLevelOutcome k) :=
  if hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      (shellByPos inp r.st dst) then
    (readRestore inp ((recHeld (steps dst)).map TK.WeightedSlot.slot) (layReserve r.st dst)
        (fun _ => [])).bind fun oR =>
    (readRestore inp ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev)
        (fun _ => [])).bind fun oS =>
      (f5Rest inp (dataP inp r hk dst steps recut hP oR oS dem) (fun _ => none) marks).bind fun o =>
        match o with
        | .done out => .pure out
        | .smallCrops _ _ _ => .pure (nilF inp)
        | .sharesClose acct held C R =>
            smallEF inp r cb dem u sig (dataP inp r hk dst steps recut hP oR oS dem)
              (fun a => oR.fC (inp.reader a)) acct held C R
  else .pure (nilF inp)

/-- The fresh measurement of an excessive signed difference in row `a`: the arm whose share in
row `a` differs more from its share in the witness's other row. -/
noncomputable def excDisc (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (w : ExtraWit k)
    (fX fY : Fin n → ℝ) (a : Fin k) : EnclosedLevelOutcome k :=
  if |fY (inp.reader a) / sv a - fY (inp.reader w.ro) / sv w.ro| ≤
      |fX (inp.reader a) / sv a - fX (inp.reader w.ro) / sv w.ro| then .discrepancy w.X a w.ro
  else .discrepancy w.Y a w.ro

/-- **The signed attainer**: read the arms, test for an excessive difference, extend the anchor once
on the rows linked to the witness's other row, and run Section F.5 on the extended marks. -/
noncomputable def signedStage (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : FineCb n K k) (res : RecutProbeRes k)
    (hk : 1 ≤ k) (marks : Fin k → ℝ) (u₀ : Fin k) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [(sigWit cb res (demF st res cb) u₀).X] (readerSet inp)).bind fun fX =>
  (TK.evalSlotListOnFinset [(sigWit cb res (demF st res cb) u₀).Y] (readerSet inp)).bind fun fY =>
    if hbad : ∃ a, Fm k * r.full.sv a / (200 * k) <
        KtaxF k * |fX (inp.reader a) - fY (inp.reader a)| then
      .pure (excDisc inp r.full.sv (sigWit cb res (demF st res cb) u₀) fX fY hbad.choose)
    else
      (extMarks inp r.st.anchorHost (KtaxF k) (demF st res cb)
          (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
            fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks).bind fun marks' =>
        afterMarksF inp r steps recut cb
          (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
            fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) hk marks'
          (sigWit cb res (demF st res cb) u₀).lay.rev
          (if marks' u₀ = marks' (topOf hk (demOf st (extDt inp res cb
              (sigWit cb res (demF st res cb) u₀).ro
              fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks') then u₀
            else topOf hk (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
              fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks')
          (some (sigWit cb res (demF st res cb) u₀, fun a => fX (inp.reader a) - fY (inp.reader a)))

/-- **Section F.5 after the probe**: mark the anchor once, and handle a signed attainer by the
extension of `signedStage`. -/
noncomputable def afterProbeF (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : FineCb n K k) (res : RecutProbeRes k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    (markDem inp r.st.anchorHost (KtaxF k) (demF st res cb)).bind fun marks =>
      if 0 < demF st res cb (topOf hk (demF st res cb) marks) ∧
          cb.aux_p (topOf hk (demF st res cb) marks) ≠
            demF st res cb (topOf hk (demF st res cb) marks) ∧
          st.bErr (topOf hk (demF st res cb) marks) ≠
            demF st res cb (topOf hk (demF st res cb) marks) then
        signedStage inp r st steps recut cb res hk marks (topOf hk (demF st res cb) marks)
      else afterMarksF inp r steps recut cb (demF st res cb) hk marks cb.defaultDst
        (topOf hk (demF st res cb) marks) none
  else .pure (nilF inp)

/-- **The probe and Section F.5 on the recut grants, with the funded payments built in.** -/
noncomputable def runProbeAndF5Fine (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runF5RecutProbe inp st ext (spareHost r) steps recut).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr res => afterProbeF inp r st steps recut cb res

end FineRunner

/-! ## Part 13: Section F.5 on the marks, with the funding test

We prove the guarantee of `afterMarksF` for any marks of a demand `demOf st Dt aux` whose transfer
part `Dt` dominates the probe's demand and fits the anchor, any retained layout, and any final
attainer `u` whose mark is the latest. Each exit receives what the runner learned (`FCtx`): the
context of the probe, the data of Section F.5, the guarantees of the share stage with the
rebalancing certificate, exact readings of the reserve and the anchor, and a small held chart. A
funded exit also learns that the anchor holds exactly `K_tax` times the attaining demand and at
least `N^{-85}` times its reserve (`Funded`). The calibrated exit learns that every row's demand is
below `N^{-83}` times its reserve, and that the anchor is below a quarter of the attaining row's
account (`unfunded_rows`). -/

section MarksSpec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **What an exit of the fine runner may use** after close shares on a small held chart, for the
demand `dem` and the retained layout `dst`. -/
structure FCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (dem : Fin k → ℝ) (dst : Fin 2) (D : SmallEData k) : Prop where
  ctx : BridgeCtx C_w j₀ V inp r st ext steps recut
  hyp : F5Hyp V inp D.d
  data : ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      (shellByPos inp r.st dst)) (sR sS : Fin k → ℝ),
    D.d = mkF5Data inp r hk dst steps recut hP sR sS D.cV dem
  sem : F5Outcome.Sem C_w V inp (.sharesClose D.acct D.held D.C D.R)
  extra : F5Extra V inp D.d (.sharesClose D.acct D.held D.C D.R)
  reb : RebLeaf V inp D.d (.sharesClose D.acct D.held D.C D.R)
  cV_eq : ∀ a, D.cV a = inp.mval V a (optSet D.C)
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  smallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.d.E ≤ ypow k 996 * D.acct.effVal V inp i

/-- **A funded attainer**: a positive demand, an anchor of exactly `K_tax` times it, and at least
`N^{-85}` times the reserve. -/
def Funded (dem : Fin k → ℝ) (u : Fin k) (D : SmallEData k) : Prop :=
  0 < dem u ∧ D.RV u = KtaxF k * dem u ∧ ypow k 85 * D.cV u ≤ D.RV u

/-- An exit returns an outcome with the guarantee of the audit within `b` of the level budget. -/
def ExitOK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (blk : Fin k → β) (b : ℝ) (t : RWTree n (EnclosedLevelOutcome k)) : Prop :=
  SpecDep V (fun out q => (q : ℝ) ≤ b * levelWorkBudget C_w K inp.j ∧
    AuditPost C_w V inp blk out) t

/-- The cost of the stage on the marks, with up to `21 k` queries before and in the rest of
Section F.5. -/
lemma fine_cost_le (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {H₁ H₂ m₁ m₂ m₃ m₄ m₅ : ℕ}
    (hH₁ : H₁ ≤ divSlotCap K (inp.j + 1) + 3) (hH₂ : H₂ ≤ divSlotCap K (inp.j + 1) + 3)
    (hm₁ : m₁ ≤ restoreReadCost inp H₁ 0) (hm₂ : m₂ ≤ restoreReadCost inp H₂ 0)
    (hm₃ : m₃ ≤ 21 * k + 4 * inp.activeEdges.card + 4) (hm₄ : m₄ ≤ k)
    (hm₅ : (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j) :
    ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have haud := hinp.audience
  unfold C_aud at haud
  have hdk := OracleDenseF5Recut.divSlotCap_mul_k_le hinp hdense
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hA
  set act := inp.activeEdges.card
  have hcost : ∀ {H m : ℕ}, H ≤ divSlotCap K (inp.j + 1) + 3 → m ≤ restoreReadCost inp H 0 →
      (m : ℝ) ≤ A + 5 * k := by
    intro H m hH hm
    unfold restoreReadCost at hm
    have hm' : (m : ℝ) ≤ (H : ℝ) * k + k := by
      have : m ≤ H * k + k := by simpa using hm
      exact_mod_cast this
    have hHr : (H : ℝ) ≤ ((divSlotCap K (inp.j + 1) : ℕ) : ℝ) + 3 := by exact_mod_cast hH
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have c1 := hcost hH₁ hm₁
  have c2 := hcost hH₂ hm₂
  have c3 : (m₃ : ℝ) ≤ 21 * k + 4 * (act : ℝ) + 4 := by exact_mod_cast hm₃
  have c4 : (m₄ : ℝ) ≤ k := by exact_mod_cast hm₄
  have hB : levelWorkBudget C_w K inp.j = C_w * (128 : ℝ) ^ (inp.j - 1) * A :=
    levelWorkBudget_eq_budgetA C_w K inp.j
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (30000 : ℝ) ≤ C_w := by unfold OracleDenseF5Recut.C_w_f5_recut at hCw; exact hCw
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have h6 : 30000 * A ≤ levelWorkBudget C_w K inp.j := by
    rw [hB]
    have : (30000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  push_cast
  nlinarith

/-- **Section F.5 on the marks, with the funding test.** -/
theorem afterMarksF_spec (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {cb : FineCb n K k}
    (hauxle : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k)
    {Dt : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hDt0 : ∀ i, 0 ≤ Dt i)
    (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demOf st Dt cb.aux_p) a (marks a))
    (dst : Fin 2) (u : Fin k)
    (hu : marks u = marks (topOf hk (demOf st Dt cb.aux_p) marks))
    (hupos : (∃ a, 0 < demOf st Dt cb.aux_p a) → 0 < demOf st Dt cb.aux_p u)
    (sig : Option (ExtraWit k × (Fin k → ℝ)))
    (hcal : ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      (∀ a, KtaxF k * demOf st Dt cb.aux_p a < ypow k 83 * D.cV a) →
      D.RV u < 1 / 4 * D.acct.effVal V inp u → ExitOK C_w V inp blk (4 / 64) (cb.runCal D))
    (haux : sig = none → ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → cb.aux_p u = demOf st Dt cb.aux_p u →
      ExitOK C_w V inp blk (4 / 64) (cb.runAux D u))
    (hfit : sig = none → ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → cb.aux_p u ≠ demOf st Dt cb.aux_p u →
      ExitOK C_w V inp blk (4 / 64) (fitExit inp D))
    (hexch : ∀ w zR, sig = some (w, zR) →
      ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → ExitOK C_w V inp blk (4 / 64) (exchExit inp r D u w zR))
    (x : ℕ) (hx : x ≤ 4 * k) :
    SpecDep V (fun out q => ((x + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarksF inp r steps recut cb (demOf st Dt cb.aux_p) hk marks dst u sig) := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  set dem := demOf st Dt cb.aux_p with hdem_def
  have hP := OracleDenseF5Recut.shellByPos_part hr hk dst
  unfold afterMarksF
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
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc ((ProbeShort.of_probe hk hres).mono hD) hDt0
    hDtfit hauxle hk dst hP hsR hsS hc0
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = topOf hk dem marks := rfl
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (f5Rest_spec C_w hCw0 hF hinp hdense hmd)
    (f5Rest_reb hF hinp hmd))).bind fun o m₃ ⟨⟨⟨⟨hosem, hoext⟩, hleaf⟩, hrebl⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := fine_cost_le hCw hinp hdense (m₃ := x + m₃)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 h5
    have e : x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) = m₁ + (m₂ + ((x + m₃) + (m₄ + m₅))) := by omega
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
      exact (smallCrops_false_probe hc hres hD hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEF
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hRtop : R = d.anchor (marks (topOf hk dem marks)) := hleaf acct held C R rfl
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hpos := hosem.2.2.1
      have hshare := hosem.2.2.2
      have hcV : ∀ a, c0 a = inp.mval V a (optSet C) := by
        intro a; rw [hc0 a, hC]; rfl
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          ypow k 996 * acct.effVal V inp i),
          FCtx C_w j₀ V inp r st ext steps recut dem dst
            (mkSE d acct held C R c0 fun a => fR (inp.reader a)) := fun hsmall =>
        { ctx := hc
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := hext
          reb := hrebl
          cV_eq := hcV
          RV_eq := hfR
          smallE := hsmall }
      by_cases hsig : ∃ i, ypow k 996 * (d.sRec i + c0 i + fR (inp.reader i)) < d.sRec i
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_probe hc hres hD hk dst hP (le_refl _)
          (ypow_le_one hk 996) hosem hext ⟨i, ?_⟩
        show ypow k 996 * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
        rw [hU i, ← hF.sRec i]
        exact hi
      rw [ite_eq_right hsig]
      push Not at hsig
      by_cases hfd : 0 < dem u ∧ ypow k 85 * c0 u ≤ fR (inp.reader u)
      swap
      · -- the calibrated exit
        rw [ite_eq_left hfd]
        have hunf := hfd
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            ypow k 996 * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        have hs0 : ∀ a, 0 ≤ d.sRec a := fun a => by
          rw [hF.sRec a]; exact held_effVal_nonneg hF.held hk _
        have hR0 : ∀ a, 0 ≤ fR (inp.reader a) := fun a => by rw [hfR a]; exact mval_nonneg a _
        have hc00 : ∀ a, 0 ≤ c0 a := fun a => by rw [hcV a]; exact mval_nonneg a _
        have he8 : ypow k 996 ≤ 1 / 8 := (ypow_small hk (by norm_num)).trans (by norm_num)
        have hRu : fR (inp.reader u) < ypow k 85 * c0 u := by
          by_cases hdu : 0 < dem u
          · by_contra hge
            push Not at hge
            exact hunf ⟨hdu, hge⟩
          · have hnone : ¬ ∃ a, 0 < dem a := fun h => hdu (hupos h)
            obtain ⟨-, -, hzero⟩ := anchor_facts hF hmd
            have hx := hzero hnone
            rw [htop] at hx
            have hR0u : fR (inp.reader u) = 0 := by
              rw [hfR u, hRtop, hx]; exact mval_anchor_left d u
            have hUu := hpos u
            rw [hU u, hR0u] at hUu
            have hsu := hsig u
            rw [hR0u] at hsu
            have hcu : 0 < c0 u := by nlinarith [hs0 u]
            rw [hR0u]
            exact mul_pos (ypow_pos hk 85) hcu
        obtain ⟨hall, hquarter⟩ := unfunded_rows (e := ypow k 996) (g := gGap k) (t := ypow k 85)
          (s := d.sRec) (c := c0) (R := fun a => fR (inp.reader a))
          (U := fun a => acct.effVal V inp a) he8 (le_of_lt (by unfold gGap; exact ypow_pos hk _))
          (gGap_le_tF hk) (ypow_pos hk 85).le (ypow_small hk (by norm_num)) hU hpos hs0 hR0
          (fun a => by rw [hU a]; exact hsig a)
          (fun a b => by rw [hcV a, hcV b]; exact (hshare a b).2.1)
          (fun a b => by rw [hfR a, hfR b]; exact (hshare a b).2.2) hRu
        have hdem : ∀ a, KtaxF k * dem a < ypow k 83 * c0 a := by
          intro a
          have h1 : KtaxF k * dem a ≤ fR (inp.reader a) := by rw [hfR a]; exact hRdem a
          have h2 := hall a
          have h3 : 6 * ypow k 85 * c0 a ≤ ypow k 83 * c0 a :=
            mul_le_mul_of_nonneg_right (six_tF_le hk) (hc00 a)
          linarith
        exact (hcal _ (hctx hsmall) hdem hquarter).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · rw [ite_eq_right (not_not.mpr hfd)]
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            ypow k 996 * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        obtain ⟨hdu, hRc⟩ := hfd
        have hRu : fR (inp.reader u) = KtaxF k * dem u := by
          obtain ⟨h1, -, h3⟩ := (hmd u).1 hdu
          rw [hfR u, hRtop, ← hu]
          exact prefix_val _ d.anchorHost h1 h3 (hF.demand_host u)
        have hfund : Funded dem u (mkSE d acct held C R c0 fun a => fR (inp.reader a)) :=
          ⟨hdu, hRu, hRc⟩
        cases sig with
        | none =>
            dsimp only
            by_cases hA : cb.aux_p u = dem u
            · rw [ite_eq_left hA]
              exact (haux rfl _ (hctx hsmall) hfund hA).mono fun out m₅ ⟨h5, hpost⟩ =>
                ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
            · rw [ite_eq_right hA]
              exact (hfit rfl _ (hctx hsmall) hfund hA).mono fun out m₅ ⟨h5, hpost⟩ =>
                ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
        | some p =>
            obtain ⟨w, zR⟩ := p
            dsimp only
            exact (hexch w zR rfl _ (hctx hsmall) hfund).mono fun out m₅ ⟨h5, hpost⟩ =>
              ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

end MarksSpec

/-! ## Part 14: What a funded exit knows about its pool

In the fine regime both layouts keep the reserve `C₀`, so an exit's account holds the held chart,
`C₀` and the anchor `R`. The account on the pool `[C₀, R]` is valid, falls short by at most `3/4`
of the pool's tolerance, and holds a positive pool in every row (`FCtx.poolFacts`). We also bound
the queries of an exit by its readings of the grants (`le_budget_of_A`). -/

section PoolFactsSec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- In the fine regime both layouts keep the reserve `C₀`. -/
lemma layReserve_fineV2 (hr : r.Valid j₀ V inp) (hfine : r.lay.S.kind = .fine) (a : Fin 2) :
    layReserve r.st a = some r.lay.S.C0 := by
  unfold layReserve
  rw [hr.reserve_eq a, ite_eq_right (by rw [hfine]; decide)]
  rfl

/-- **What an exit learns about its pool** `[C₀, R]`. -/
structure PoolFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (C0 : CakeSlot)
    (dem : Fin k → ℝ) (D : SmallEData k) : Prop where
  C_eq : D.C = some C0
  valid : (poolAcctOf D).Valid V inp
  short : ∀ a, inp.G.rowShortfall ((poolAcctOf D).effScore V inp) (poolAcctOf D).M_acct a ≤
    3 / 4 * (a_tol TK.A_trial k inp.j / k) * (D.cV a + D.RV a)
  pool_val : ∀ a, inp.mval V a (TK.slotListSet [C0, D.R]) = D.cV a + D.RV a
  pos : ∀ a, 0 < D.cV a + D.RV a
  cover : SlotCover inp.W_slot (poolAcctOf D).grants [C0, D.R]
  E_eq : (poolAcctOf D).E = plainEntries [C0, D.R] 0
  G_eq : (poolAcctOf D).G_div = inp.G
  effVal : ∀ a, (poolAcctOf D).effVal V inp a = D.cV a + D.RV a
  U_eq : ∀ a, D.acct.effVal V inp a = D.d.sRec a + D.cV a + D.RV a
  dem_le : ∀ a, KtaxF k * dem a ≤ D.RV a
  cV0 : ∀ a, 0 ≤ D.cV a
  RV0 : ∀ a, 0 ≤ D.RV a

/-- **The pool of an exit of the fine runner.** -/
theorem FCtx.poolFacts {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) (hfine : r.lay.S.kind = .fine) :
    PoolFacts V inp r.lay.S.C0 dem D := by
  have hc := hF.ctx
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hsem := hF.sem
  have hsmall := hF.smallE
  have hyp := hF.hyp
  have hcV := hF.cV_eq
  have hRV := hF.RV_eq
  obtain ⟨G', xR, hreb, hacct, hRR⟩ := hF.reb
  obtain ⟨G'', xR'', -, -, -, hC, -, hRdem⟩ := hF.extra
  obtain ⟨_hk, hP, sR, sS, hd⟩ := hF.data
  obtain ⟨d, acct, held, C, R, cV, RV⟩ := D
  dsimp only at hacct hRR hC hRdem hd hsem hsmall hyp hcV hRV hreb ⊢
  have hdC : d.C = some r.lay.S.C0 := by rw [hd]; exact layReserve_fineV2 hr hfine dst
  have hCC : C = some r.lay.S.C0 := hC.trans hdC
  subst hacct hRR hCC
  have hdem : d.demand = dem := by rw [hd]; rfl
  have hKt : d.Ktax = KtaxF k := by rw [hd]; rfl
  have hpoolEq : poolAcctOf ⟨d, d.retAcct inp.G G' xR 0 0 0, held, some r.lay.S.C0,
      d.anchor xR, cV, RV⟩ = poolAcct inp.G d G' xR := by
    unfold poolAcctOf poolAcct poolL poolOf
    rw [hdC]
    rfl
  have hU : ∀ a, (d.retAcct inp.G G' xR 0 0 0).effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        inp.mval V a (d.anchor xR).toSet := fun a => d.effVal_retAcct G' xR 0 0 0 a
  have hoptC : ∀ a, inp.mval V a (optSet d.C) = inp.mval V a r.lay.S.C0.toSet := by
    intro a; rw [hdC]; simp [optSet, TK.slotListSet_singleton]
  have hcV' : ∀ a, cV a = inp.mval V a (optSet d.C) := by
    intro a; rw [hcV a, hoptC a]; simp [optSet, TK.slotListSet_singleton]
  have hRdem' : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet := hRdem
  have hcV0 : ∀ a, cV a = inp.mval V a r.lay.S.C0.toSet := by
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
    pool_room hk hα hα1 (held_effVal_nonneg hyp.held hk _) (mval_nonneg a _) (mval_nonneg a _)
      (hU a) (hsmall a) (hpwE a)
  have hvalid := poolAcct_valid hyp hreb hRdem' hroom
  have hcov := poolGrants_cover hyp hreb.part xR
  have hpoolOf : poolOf d xR = [r.lay.S.C0, d.anchor xR] := by
    unfold poolOf; rw [hdC]; rfl
  rw [hpoolOf] at hcov
  have hpw2 : PwDisj [r.lay.S.C0, d.anchor xR] := hcov.rest_pw
  have hval2 : ∀ a, inp.mval V a (TK.slotListSet [r.lay.S.C0, d.anchor xR]) =
      cV a + inp.mval V a (d.anchor xR).toSet := by
    intro a
    have hdj : Disjoint (TK.slotListSet [r.lay.S.C0]) (TK.slotListSet [d.anchor xR]) :=
      (pwDisj_append_iff (L₁ := [r.lay.S.C0]) (L₂ := [d.anchor xR])).mp hpw2 |>.2.2
    have e : TK.slotListSet [r.lay.S.C0, d.anchor xR] =
        TK.slotListSet ([r.lay.S.C0] ++ [d.anchor xR]) := rfl
    rw [e, mval_append a hdj, TK.slotListSet_singleton, TK.slotListSet_singleton, hcV0 a]
  have hpos : ∀ a, 0 < cV a + RV a := by
    intro a
    have h1 := hsem.2.2.1 a
    rw [hU a] at h1
    have h2 := hsmall a
    rw [hU a] at h2
    have h3 := held_effVal_nonneg hyp.held hk (V (inp.reader a))
    have he : ypow k 996 ≤ 1 / 8 := (ypow_small hk (by norm_num)).trans (by norm_num)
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
    show inp.mval V a (TK.slotListSet [r.lay.S.C0, d.anchor xR]) = cV a + RV a
    rw [hval2 a, hRV a]
  · rw [hpoolEq]; exact hcov
  · rw [hpoolEq]; show plainEntries (poolOf d xR) 0 = _; rw [hpoolOf]
  · intro a
    show _ = cV a + RV a
    rw [hpoolEq, poolAcct_effVal G' xR a, hcV' a, hRV a]
  · intro a
    show _ = d.sRec a + cV a + RV a
    rw [hU a, ← hyp.sRec a, hcV' a, hRV a]
  · intro a
    show KtaxF k * dem a ≤ RV a
    rw [hRV a, ← hKt, ← hdem]; exact hRdem a
  · intro a; show 0 ≤ cV a; rw [hcV a]; exact mval_nonneg a _
  · intro a; show 0 ≤ RV a; rw [hRV a]; exact mval_nonneg a _

/-- **Small exits fit the level budget**: `10⁵ A_{j-1}` queries are at most `1/64` of it. -/
lemma le_budget_of_A (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V) {q : ℝ}
    (hq : q ≤ 100000 * GlobalComplexity.budgetA K (inp.j - 1)) :
    q ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA1 := one_le_A hinp
  rw [levelWorkBudget_eq_budgetA]
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (60000000000 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; exact hCw
  have hA0 : 0 ≤ A := by linarith
  have h1 : 60000000000 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- The readings of grants that satisfy the extended invariant cost at most `21002 A_{j-1}`. -/
lemma readCost_le_of_frag2 (hinp : inp.Valid j₀ V) {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) :
    (OracleDenseProp334.readCost inp g : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : OracleDenseProp334.readCost inp g =
      ∑ l, (g l).length * (OracleDenseAuditG3.titleReaders inp l).card := by
    unfold OracleDenseProp334.readCost OracleDenseAuditG3.titleReaders; rfl
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

end PoolFactsSec

/-! ## Part 15: The private-price payment of Lemma D.1

A funded compression error `b_u` of the attaining row is the fit error of its class on the
normalized entrance table. In units of the pool, it is at least `t_F / (2 K_tax) = N^{-1330} / 2`,
far above the payment floor `k N^{-2000}`, so `fitPlan_pool` certifies a plan that deletes a
heavy private batch of the class, and `payOnPool` pays it from the pool (`fitExit_spec`). The
paying slot is the one of `C₀` and `R` that the reference row values more, so it holds at least half
of the pool there. -/

section FitExit

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (LPlan LCert gTable)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

lemma slotListSet_pair_comm (A B : CakeSlot) : TK.slotListSet [B, A] = TK.slotListSet [A, B] := by
  simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty]
  exact Set.union_comm _ _

/-- A cover with a remainder of two slots survives their swap. -/
lemma slotCover_swap {W : CakeSlot} {g : Fin k → List CakeSlot} {A B : CakeSlot}
    (h : SlotCover W g [A, B]) : SlotCover W g [B, A] := by
  have hAB : Disjoint A.toSet B.toSet := by
    have := h.rest_pw
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at this
    exact this
  refine ⟨h.grants_pw, ?_, h.grants_disj, fun l => ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact hAB.symm
  · rw [slotListSet_pair_comm]; exact h.grants_rest_disj l
  · rw [slotListSet_pair_comm]; exact h.cover

/-- **The paying slot and the other slot of the pool**: they are disjoint, form the pool, cover
with the grants, and the paying slot holds at least `N^{-40}` of the pool in the reference row. -/
lemma runOther_facts {D : SmallEData k} {C0 : CakeSlot} {g : Fin k → List CakeSlot}
    (hcov : SlotCover inp.W_slot g [C0, D.R])
    (hcV : D.cV inp.r_ref = inp.mval V inp.r_ref C0.toSet)
    (hRV : D.RV inp.r_ref = inp.mval V inp.r_ref D.R.toSet) (hk : 1 ≤ k) :
    PwDisj [(runOther inp D C0).1, (runOther inp D C0).2] ∧
      TK.slotListSet [(runOther inp D C0).1, (runOther inp D C0).2] =
        TK.slotListSet [C0, D.R] ∧
      SlotCover inp.W_slot g [(runOther inp D C0).1, (runOther inp D C0).2] ∧
      Disjoint (runOther inp D C0).1.toSet (runOther inp D C0).2.toSet ∧
      ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [C0, D.R]) ≤
        inp.mval V inp.r_ref (runOther inp D C0).1.toSet := by
  have hAB : Disjoint C0.toSet D.R.toSet := by
    have := hcov.rest_pw
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at this
    exact this
  have hval : inp.mval V inp.r_ref (TK.slotListSet [C0, D.R]) =
      inp.mval V inp.r_ref C0.toSet + inp.mval V inp.r_ref D.R.toSet := by
    have e : TK.slotListSet [C0, D.R] = C0.toSet ∪ D.R.toSet := by
      simp [TK.slotListSet_cons]
    rw [e]; exact mval_union _ hAB (CakeSlot.measurableSet _)
  have h40 : ypow k 40 ≤ 1 / 2 := (ypow_small hk (by norm_num)).trans (by norm_num)
  have h0C := mval_nonneg (V := V) (inp := inp) inp.r_ref C0.toSet
  have h0R := mval_nonneg (V := V) (inp := inp) inp.r_ref D.R.toSet
  have hy0 := (ypow_pos hk 40).le
  unfold runOther
  by_cases hro : D.RV inp.r_ref ≤ D.cV inp.r_ref
  · rw [ite_eq_left hro]
    refine ⟨hcov.rest_pw, rfl, hcov, hAB, ?_⟩
    rw [hval]
    rw [hcV, hRV] at hro
    nlinarith
  · rw [ite_eq_right hro]
    refine ⟨(slotCover_swap hcov).rest_pw, slotListSet_pair_comm _ _, slotCover_swap hcov,
      hAB.symm, ?_⟩
    rw [hval]
    rw [hcV, hRV] at hro
    push Not at hro
    nlinarith

/-- `k N^{-2000} ≤ N^{-1330} / 2`. -/
lemma k_ypow2000_le (hk : 1 ≤ k) : (k : ℝ) * ypow k 2000 ≤ ypow k 1330 / 2 := by
  have e : ypow k 2000 = ypow k 1330 * (ypow k 1 * ypow k 669) := by
    rw [← ypow_add' k (rfl : 1 + 669 = 670), ← ypow_add' k (by norm_num : 1330 + 670 = 2000)]
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have h669 := ypow_le_one hk 669
  have hp := (ypow_pos hk 1330).le
  have hp669 := (ypow_pos hk 669).le
  rw [e]
  have : (k : ℝ) * (ypow k 1330 * (ypow k 1 * ypow k 669)) =
      ypow k 1330 * ((k * ypow k 1) * ypow k 669) := by ring
  rw [this, hy]
  nlinarith

/-- **The guarantee of a payment from the pool**: a verified outcome with the shape of a two-slot
payment on holdings `hold`, or the saved grants `g₀`, satisfies `AuditPost`. -/
lemma auditPost_of_shape2 (hk : 1 ≤ k) {run other : CakeSlot} {hold g₀ : Fin k → List CakeSlot}
    {out : EnclosedLevelOutcome k} (hsem : out.Sem C_w V inp)
    (hshape : NarrowShape2 hk (stockOrder k) run other hold g₀ out)
    (hE : ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j)
    (hpay : ∀ pay, PayFam2 hk (stockOrder k) run other pay → GrantsPW (fun l => hold l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => hold l ++ pay l))
    (h₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g₀) :
    AuditPost C_w V inp blk out := by
  refine ⟨hsem, ?_, hE⟩
  cases out with
  | completed g M => exact hshape.elim
  | continued g tail G' M' A' =>
      obtain ⟨pay, hpf, rfl⟩ := hshape
      exact hpay pay hpf (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover hsem.1))
  | earlyDivision acct kind =>
      show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
      rcases hshape with ⟨pay, hpf, hg⟩ | hg
      · have hpw : GrantsPW acct.grants :=
          GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover hsem.1.cover)
        rw [hg] at hpw ⊢
        exact hpay pay hpf hpw
      · rw [hg]; exact h₀
  | discrepancy D i₁ i₂ => exact hshape.elim

/-- The grants of the account on an exit's pool, in the form of the frag lemmas. -/
lemma poolAcctOf_grants {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) :
    ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      (shellByPos inp r.st dst)) (sR sS : Fin k → ℝ) (G' : Fin k → CakeSlot) (xR : ℝ),
      IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS D.cV dem).hk
        (mkF5Data inp r hk dst steps recut hP sR sS D.cV dem).shell G' ∧
      (poolAcctOf D).grants =
        poolGrants (mkF5Data inp r hk dst steps recut hP sR sS D.cV dem) G' xR := by
  obtain ⟨G', xR, hreb, hacct, hRR⟩ := hF.reb
  obtain ⟨hk, hP, sR, sS, hd⟩ := hF.data
  refine ⟨hk, hP, sR, sS, G', xR, ?_, ?_⟩
  · rw [← hd]; exact hreb.part
  · rw [← hd]
    funext l
    show D.acct.grants l ++ _ = _
    rw [hacct]
    rfl

/-- **The private-price exit pays.** A funded compression error that is the class's fit error is
paid from the pool, with the guarantee of the audit, within `(4/64)` of the level budget. -/
theorem fitExit_spec (hCw : C_w_f5_probe ≤ C_w) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hfine : r.lay.S.kind = .fine) {dem : Fin k → ℝ} {dst : Fin 2} {u : Fin k} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) (hfund : Funded dem u D)
    (hfitb : dem u = (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b * r.full.sv u) :
    ExitOK C_w V inp blk (4 / 64) (fitExit inp D) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : 0 < k := hk
  have PF := hF.poolFacts hfine
  unfold fitExit
  rw [dite_eq_left hk0]
  have hDC := PF.C_eq
  obtain ⟨hpw2, hset2, hcov2, hdisj2, hrun⟩ := runOther_facts (D := D) PF.cover
    (by rw [hF.cV_eq, hDC]; simp [optSet, TK.slotListSet_singleton]) (hF.RV_eq _) hk
  set ro := runOther inp D r.lay.S.C0 with hro_def
  have hbank : ∀ a, inp.mval V a (TK.slotListSet [ro.1, ro.2]) = D.cV a + D.RV a := by
    intro a; rw [hset2]; exact PF.pool_val a
  have hposB : ∀ a, 0 < inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := fun a => by
    rw [PF.pool_val a]; exact PF.pos a
  -- the plan of Lemma D.1
  obtain ⟨hdu, hRu, hRc⟩ := hfund
  have hsv : ∀ a, r.full.sv a = inp.mval V a inp.W_slot.toSet := hr.sv_eq
  have hcomp : ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a (TK.slotListSet [ro.1, ro.2])) pl ∧
      pl.sc = gTable V inp (poolAcctOf D).grants := by
    have hshort : ∀ a, inp.G.rowShortfall ((poolAcctOf D).effScore V inp) (poolAcctOf D).M_acct a ≤
        a_tol TK.A_trial k inp.j / k * inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := by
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
        r.full.sv (inp.clsRep (inp.cls u)) /
          inp.mval V (inp.clsRep (inp.cls u)) (TK.slotListSet [r.lay.S.C0, D.R]) *
          (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b := by
      have e1 : r.full.sv (inp.clsRep (inp.cls u)) = r.full.sv u := by
        rw [hsv, hsv]; exact (OracleDensePayPlan.mval_cls hinp rfl _).symm
      have e2 : inp.mval V (inp.clsRep (inp.cls u)) (TK.slotListSet [r.lay.S.C0, D.R]) =
          D.cV u + D.RV u := by
        rw [← OracleDensePayPlan.mval_cls hinp rfl _]; exact PF.pool_val u
      rw [e1, e2]
      have hB := PF.pos u
      have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
      have hfp := funded_pool (ypow_le_one hk 85) (PF.RV0 u) hRc
      have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
      have e3 : ypow k 1330 = ypow k 85 * ypow k 1245 := ypow_add' k (by norm_num)
      have hkb := k_ypow2000_le hk
      have h1 : r.full.sv u * (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b =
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
        fun a => inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := by
      funext a; rw [hset2]
    rw [this]; exact hcert
  have hpos : ∀ a, 0 < (poolAcctOf D).effVal V inp a := fun a => by
    rw [PF.effVal a]; exact PF.pos a
  have hsetE : TK.slotListSet [ro.1, ro.2] = TK.wslotSet (poolAcctOf D).E := by
    rw [hset2, PF.E_eq]; unfold TK.wslotSet; rw [OracleDenseAuditF5.map_slot_plain]
  have hrun' : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [ro.1, ro.2]) ≤
      inp.mval V inp.r_ref ro.1.toSet := by rw [hset2]; exact hrun
  -- the frag of the grants
  obtain ⟨hk', hP, sR, sS, G', xR, hpart, hgr⟩ := poolAcctOf_grants hF
  have hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants := by
    rw [hgr]
    refine frag_poolGrants hh hpart ?_
    rw [← hgr]
    exact GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover PF.cover)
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
    · rw [hgr] at hpw ⊢
      exact frag_poolGrants_pay2 hh hpart
        (blockRuns_payFam2 blk hk hh.contig hdisj2 hpf) (payLen_of_fam2 hpf) hpw

end FitExit

/-! ## Part 16: The exchange hosts on the pool account

The exchange moves the home backups of the two exchanged titles to the depot and the two hosts of
the witness's arms to the titles. The backups and the hosts lie in the grants of the pool account
(`exch_mem_pool`), and the saved holdings of the placement cover exactly the grants
(`slotListSet_hold₀`), so the saved table is the pool account's table (`exBase_eq`). Every host is a
public stock slot, so the stock bounds its difference to every home backup by `5 η c_a` in the
readers of the backup's title and of the depot (`host_interchange`). -/

section ExchHosts

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)
open LeanCubic.UpperBound.OracleDenseProp334 (gTable exZ exBase)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The backups and the hosts lie in the grants of the pool account.** -/
lemma exch_mem_pool (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂)
    (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) :
    (∀ t, atom r.lay.S (.home t 0) ∈
      poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR t) ∧
    atom r.lay.S (.sp i₁) ∈
      (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR (depot₀ inp)).erase
        (atom r.lay.S (.home (depot₀ inp) 0)) ∧
    atom r.lay.S (.sp i₂) ∈
      ((poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR (depot₀ inp)).erase
        (atom r.lay.S (.home (depot₀ inp) 0))).erase (atom r.lay.S (.sp i₁)) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set g := poolGrants d G' xR with hg_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR with hsuf
  set bk : Fin k → CakeSlot := fun t => atom r.lay.S (.home t 0) with hbk_def
  set H₁ := atom r.lay.S (.sp i₁)
  set H₂ := atom r.lay.S (.sp i₂)
  have hdec : ∀ t, (g t : Multiset CakeSlot) = (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
      (XaOf inp r dst Fs suf d t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) := by
    intro t
    rw [Multiset.coe_eq_coe.mpr (poolGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR t)]
    simp only [← Multiset.coe_add]
    rfl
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
  exact exch_mem hK0

/-- The rest of a host around its arm and the arm make up the host. -/
lemma mval_restAround {H X : CakeSlot} (hX : X.toSet.Nonempty → X.toSet ⊆ H.toSet) (a : Fin k) :
    inp.mval V a (TK.slotListSet (restAround H X)) + inp.mval V a X.toSet =
      inp.mval V a H.toSet := by
  obtain ⟨hpw, hset⟩ := restAround_spec H X hX
  have hdj := (pwDisj_append_iff.mp hpw).2.2
  rw [← hset, mval_append a hdj, TK.slotListSet_singleton]

/-- **The saved holdings of the exchange cover exactly the grants.** -/
lemma slotListSet_hold₀ {g : Fin k → List CakeSlot} {dep : Fin k} {bk : Fin k → CakeSlot}
    {H₁ H₂ X Y : CakeSlot} (hbk : ∀ t, bk t ∈ g t) (hH₁ : H₁ ∈ (g dep).erase (bk dep))
    (hH₂ : H₂ ∈ ((g dep).erase (bk dep)).erase H₁)
    (hX : X.toSet.Nonempty → X.toSet ⊆ H₁.toSet) (hY : Y.toSet.Nonempty → Y.toSet ⊆ H₂.toSet)
    (t : Fin k) :
    TK.slotListSet (OracleLastStep2.ownedHold (exBaseOf g dep bk H₁ H₂)
      (exHosts g dep bk H₁ H₂ X Y).piece (exHosts g dep bk H₁ H₂ X Y).own₀ t) =
      TK.slotListSet (g t) := by
  have hperm := exBaseOf_perm hbk hH₁ hH₂ t
  have hset : TK.slotListSet (g t) = (bk t).toSet ∪
      ((if t = dep then H₁.toSet ∪ H₂.toSet else ∅) ∪
        TK.slotListSet (exBaseOf g dep bk H₁ H₂ t)) := by
    rw [OracleDenseAuditG3.slotListSet_perm hperm, TK.slotListSet_cons, TK.slotListSet_append]
    split_ifs <;> simp [TK.slotListSet_cons]
  obtain ⟨-, hR₁⟩ := restAround_spec H₁ X hX
  obtain ⟨-, hR₂⟩ := restAround_spec H₂ Y hY
  rw [TK.slotListSet_append, TK.slotListSet_singleton] at hR₁ hR₂
  rw [hset, OracleLastStep2.slotListSet_ownedHold]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (hz | ⟨i, hi, hz⟩)
    · exact Or.inr (Or.inr hz)
    · rcases i with t' | m
      · have : t' = t := hi
        subst this
        left
        simpa [exHosts, OracleLastStep2.ExchangeHosts.piece, TK.slotListSet_singleton] using hz
      · have hd : dep = t := hi
        subst hd
        right; left
        rw [ite_eq_left rfl]
        fin_cases m
        · left; rw [← hR₁]; exact Or.inl hz
        · left; rw [← hR₁]; right
          simpa [exHosts, OracleLastStep2.ExchangeHosts.piece, TK.slotListSet_singleton] using hz
        · right; rw [← hR₂]; exact Or.inl hz
        · right; rw [← hR₂]; right
          simpa [exHosts, OracleLastStep2.ExchangeHosts.piece, TK.slotListSet_singleton] using hz
  · rintro (hz | hz | hz)
    · right
      exact ⟨.inl t, rfl, by
        simpa [exHosts, OracleLastStep2.ExchangeHosts.piece, TK.slotListSet_singleton] using hz⟩
    · split_ifs at hz with ht
      · subst ht
        right
        rcases hz with hz | hz
        · rw [← hR₁] at hz
          rcases hz with hz | hz
          · exact ⟨.inr 0, rfl, hz⟩
          · exact ⟨.inr 1, rfl, by
              simpa [exHosts, OracleLastStep2.ExchangeHosts.piece, TK.slotListSet_singleton]
                using hz⟩
        · rw [← hR₂] at hz
          rcases hz with hz | hz
          · exact ⟨.inr 2, rfl, hz⟩
          · exact ⟨.inr 3, rfl, by
              simpa [exHosts, OracleLastStep2.ExchangeHosts.piece, TK.slotListSet_singleton]
                using hz⟩
      · exact absurd hz (Set.notMem_empty z)
    · exact Or.inl hz

/-- Holdings with the same sets have the same table. -/
lemma gTable_congr {g h : Fin k → List CakeSlot}
    (hs : ∀ t, TK.slotListSet (h t) = TK.slotListSet (g t)) : gTable V inp h = gTable V inp g := by
  funext a t
  unfold gTable EnclosedLevelInput.score
  rw [hs t]

/-- **A host is interchangeable with every home backup** in the readers of the backup's title and of
the depot: within `5 η c_a`, with `c_a = v_a(C₀)`. -/
lemma host_interchange (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.lay.S.kind = .fine) (s : Fin 8) (t : Fin k) {a : Fin k}
    (ha : a ∈ inp.G.readers t ∨ a ∈ inp.G.readers (depot₀ inp)) :
    |inp.mval V a (atom r.lay.S (.sp s)).toSet - inp.mval V a (atom r.lay.S (.home t 0)).toSet| ≤
      5 * ypow k 1411 * inp.mval V a r.lay.S.C0.toSet := by
  obtain ⟨h8, hsp⟩ := hr.stock_valid.hSpecialFromPublic
  have hat : atom r.lay.S (.sp s) = r.lay.S.publicStock ⟨s.val, Nat.lt_of_lt_of_le s.isLt h8⟩ :=
    hsp s
  have hhome : atom r.lay.S (.home t 0) = r.lay.S.homeBackup (t, 0) := rfl
  rw [hat, hhome]
  have h := OracleDenseF5Recut.v2_home_interchange hinp hr (t, 0)
    ⟨s.val, Nat.lt_of_lt_of_le s.isLt h8⟩ a (by
      rcases ha with ha | ha
      · exact Or.inl (BipOpenGraph.mem_readers.mp ha)
      · exact Or.inr (BipOpenGraph.mem_readers.mp ha))
  have he : r.P.e0 r.lay.S.kind = ypow k 1411 := by
    simp only [StockParams.e0, hfine]
    rw [hr.P_prec.2.1, OracleDenseC2Prelim.ηS, OracleDensePrelimV2.ypow_eq_yp]
  rw [he] at h
  exact h

end ExchHosts

/-! ## Part 17: The signed exchange of Proposition 3.3.4

A funded signed attainer `u` reads its witness's arms with a signed difference `z_u` of at least
`D_u / N^5`, and the anchor covers `K_tax |z_a|` in every row linked to the witness's other row.
In units of the pool the signal is at least `N^{-1335} / 2`, while every linked row reads at most
`1 / K_tax = N^{-1245}`. The walk of links from `u` to the witness's other row, where the signed
difference vanishes, gives a retained heavy component in the linked rows whose differences rise by
`|z_u| / k` (`exists_retained_pair_reach`). The exchange confined to its titles pays
(`exchange_pays_rd`): its hosts are public stock slots within `5 η c_a` of every home backup, and
`c_a ≤ B_a`, so the installation error is `20 η = 20 N^{-1411}`, far below the range. The pool
account falls short by at most `3/4` of its tolerance, which leaves room for the two readings
(`exchExit_spec`). -/

section ExchExit

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (gTable exZ exBase Placement PlOutcome)
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **What the exchange needs of a signed attainer `u`**: the witness's hosts are two different
whole special slots at the depot of the retained layout, the arms lie in them and are worth the same
to the other row `ro`, the readings `zR` are the signed differences, `u` is linked to `ro`, the
demand of `u` is at most `N^5 |z_u|`, and every row linked to `ro` has demand at least `|z_a|`. -/
structure SigOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (dst : Fin 2) (dem : Fin k → ℝ) (u : Fin k) (w : ExtraWit k)
    (zR : Fin k → ℝ) : Prop where
  hne : w.s₁ ≠ w.s₂
  h₁ : HostIdx dst w.s₁
  h₂ : HostIdx dst w.s₂
  X_sub : w.X.toSet ⊆ (atom r.lay.S (.sp w.s₁)).toSet
  Y_sub : w.Y.toSet ⊆ (atom r.lay.S (.sp w.s₂)).toSet
  eq : inp.mval V w.ro w.X.toSet = inp.mval V w.ro w.Y.toSet
  z_eq : ∀ a, zR a = inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet
  reach : (OracleDensePrelim.linkGraph inp).Reachable u w.ro
  dem_le : dem u ≤ N_prec k ^ 5 * |zR u|
  cover : ∀ a, (OracleDensePrelim.linkGraph inp).Reachable a w.ro → |zR a| ≤ dem a

/-- The owners of a restricted candidate keep every title's backup, except at the two exchanged
titles. -/
lemma exOwnR_inl (Hs : OracleLastStep2.ExchangeHosts k) (R_T : Finset (Fin k))
    (c : Option (Fin k × Fin k)) :
    ∃ Eh : Finset (Fin k), Eh.card ≤ 2 ∧ ∀ t, t ∉ Eh → exOwnR Hs R_T c (.inl t) = t := by
  rcases c with _ | ⟨j, l⟩
  · exact ⟨∅, by simp, fun t _ => rfl⟩
  · refine ⟨{j, l}, Finset.card_le_two, fun t ht => ?_⟩
    have h1 : t ≠ j := fun h => ht (by simp [h])
    have h2 : t ≠ l := fun h => ht (by simp [h])
    show (if exCond R_T (j, l) then Hs.own₁ (j, l).1 (j, l).2 else Hs.own₀) (.inl t) = t
    split_ifs
    · show (if t = j ∨ t = l then Hs.d else t) = t
      rw [ite_eq_right (by tauto)]
    · rfl

/-- `k N^{-2000} + 40 k N^{-1411} ≤ N^{-1341}`. -/
lemma exch_floor_arith (hk : 1 ≤ k) :
    (k : ℝ) * ypow k 2000 + 2 * k * (20 * ypow k 1411) ≤ ypow k 1336 * ypow k 5 := by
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
  have a2 : 2 * (k : ℝ) * (20 * (ypow k 1 * (ypow k 1341 * ypow k 69))) =
      40 * (k * ypow k 1) * (ypow k 1341 * ypow k 69) := by ring
  rw [a1, a2, hy]
  nlinarith

/-- `8 k² (3/4 · a_j / k + 2 N^{-1245} + 40 N^{-1411}) ≤ 1`. -/
lemma exch_aff_arith (hk : 1 ≤ k) (j : ℕ) :
    8 * (k : ℝ) ^ 2 * (3 / 4 * (a_tol TK.A_trial k j / k) + 2 * ypow k 1245 +
      2 * (20 * ypow k 1411)) ≤ 1 := by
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
      2 * (20 * ypow k 1411)) = 6 * ((k : ℝ) * a_tol TK.A_trial k j) +
      16 * ((k * ypow k 1) * (k * ypow k 1)) * ypow k 1243 +
      320 * ((k * ypow k 1) * (k * ypow k 1)) * ypow k 1409 := by
    rw [e1, e2]; field_simp; ring
  rw [e, hy]
  nlinarith

/-- `frag_exchHold2` for grants given by an equation. -/
lemma frag_exchHold_of_eq (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {g : Fin k → List CakeSlot}
    (hgr : g = poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (X Y : CakeSlot)
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t, t ∉ Eh → own (.inl t) = t)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l => OracleLastStep2.ownedHold
      (exBaseOf g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)))
      (exHosts g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)) X Y).piece own l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => OracleLastStep2.ownedHold
      (exBaseOf g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)))
      (exHosts g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)) X Y).piece own l ++ pay l := by
  subst hgr
  exact frag_exchHold2 hh hpart hi h₁ h₂ X Y Eh hEh own hown hrunsP hpaylen hpw

/-- **The signed exchange pays.** -/
theorem exchExit_spec (hCw : C_w_f5_probe ≤ C_w) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hfine : r.lay.S.kind = .fine)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    {dem : Fin k → ℝ} {dst : Fin 2} {u : Fin k} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) (hfund : Funded dem u D)
    {w : ExtraWit k} {zR : Fin k → ℝ} (hs : SigOK V inp r dst dem u w zR) :
    ExitOK C_w V inp blk (4 / 64) (exchExit inp r D u w zR) := by
  classical
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hk2 : 2 ≤ k := hinp.two_le_k
  have hk : 1 ≤ k := by omega
  have hk0 : 0 < k := hk
  have hk0R : (0 : ℝ) < k := by exact_mod_cast hk
  have PF := hF.poolFacts hfine
  have hDC := PF.C_eq
  have hcVa : ∀ a, D.cV a = inp.mval V a r.lay.S.C0.toSet := by
    intro a; rw [hF.cV_eq, hDC]; simp [optSet, TK.slotListSet_singleton]
  obtain ⟨hpw2, hset2, hcov2, hdisj2, hrun⟩ := runOther_facts (D := D) PF.cover (hcVa _)
    (hF.RV_eq _) hk
  have hbank : ∀ a, inp.mval V a (TK.slotListSet [(runOther inp D r.lay.S.C0).1,
      (runOther inp D r.lay.S.C0).2]) = D.cV a + D.RV a := by
    intro a; rw [hset2]; exact PF.pool_val a
  have hposB : ∀ a, 0 < inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := fun a => by
    rw [PF.pool_val a]; exact PF.pos a
  -- the signed differences in units of the pool
  have hz_eq : ∀ a, zPoolE D zR a = (inp.mval V a w.Y.toSet - inp.mval V a w.X.toSet) /
      (D.cV a + D.RV a) := by
    intro a
    show -zR a / (D.cV a + D.RV a) = _
    rw [hs.z_eq a]; ring
  have hzcls : ∀ x y, inp.cls x = inp.cls y → zPoolE D zR x = zPoolE D zR y := by
    intro x y hxy
    rw [hz_eq x, hz_eq y, hcVa x, hcVa y, hF.RV_eq x, hF.RV_eq y]
    simp only [OracleDenseCompCalExit.mval_cls hxy]
  have hzro : zPoolE D zR w.ro = 0 := by rw [hz_eq, hs.eq, sub_self, zero_div]
  have hexZ : ∀ a, exZ V inp [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2]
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
  obtain ⟨hk', hPs, sR, sS, G', xR, hpart, hgr⟩ := poolAcctOf_grants hF
  obtain ⟨hbk, hH₁, hH₂⟩ := exch_mem_pool hh (hk := hk') (hP := hPs) (sR := sR) (sS := sS)
    (c0 := D.cV) (dem := dem) G' xR hs.hne hs.h₁ hs.h₂
  rw [← hgr] at hbk hH₁ hH₂
  -- the placement is valid
  have hpos : ∀ a, 0 < (poolAcctOf D).effVal V inp a := fun a => by
    rw [PF.effVal a]; exact PF.pos a
  have hsetE : TK.slotListSet [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2] =
      TK.wslotSet (poolAcctOf D).E := by
    rw [hset2, PF.E_eq]; unfold TK.wslotSet; rw [OracleDenseAuditF5.map_slot_plain]
  have hsub : TK.slotListSet [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2] ⊆
      inp.W_slot.toSet := by
    rw [← hcov2.cover]; exact Set.subset_union_right
  have hpieces := piecesValid_exch (W := inp.W_slot)
    (P := [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2]) hcov2 hbk hH₁ hH₂
    (X := w.X) (Y := w.Y) (fun _ => hs.X_sub) (fun _ => hs.Y_sub)
  set lam := lamOf K k (|zPoolE D zR u| / k) with hlam_def
  set R_T' := Classical.choose hRex with hRT'
  set P := exchPlacementR hk0 (poolAcctOf D) (runOther inp D r.lay.S.C0).1
    [(runOther inp D r.lay.S.C0).2] (exHostsOf inp r D w) R_T' (lam / (100 * ((K : ℝ) + 1))) lam
    with hP_def
  have hPv : P.Valid V inp := ⟨PF.valid, hpos, hpw2, hsetE, hsub, hpieces⟩
  -- the readings of the exchange
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hM₀ : inp.G.IsPerfectMatching (poolAcctOf D).M_acct := by
    have := PF.valid.matching; rw [PF.G_eq] at this; exact this
  have hold₀ := slotListSet_hold₀ hbk hH₁ hH₂ (X := w.X) (Y := w.Y) (fun _ => hs.X_sub)
    (fun _ => hs.Y_sub)
  have ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp [(runOther inp D r.lay.S.C0).1,
      (runOther inp D r.lay.S.C0).2] (exHostsOf inp r D w)) (poolAcctOf D).M_acct a ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) := by
    intro a
    have hfun : exBase V inp [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2]
        (exHostsOf inp r D w) = fun a t => gTable V inp (poolAcctOf D).grants a t /
          inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := by
      funext a t
      unfold exBase
      rw [hset2]
      congr 1
      exact congrFun (congrFun (gTable_congr hold₀) a) t
    rw [hfun]
    exact pool_table_short PF.valid PF.E_eq PF.G_eq hposB
      (fun a => by rw [PF.pool_val a]; exact PF.short a) a
  have hzB : ∀ a ∈ R_B', |exZ V inp [(runOther inp D r.lay.S.C0).1,
      (runOther inp D r.lay.S.C0).2] (exHostsOf inp r D w) a| ≤ ypow k 1245 := by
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
      20 * ypow k 1411 / 4 * inp.mval V a (TK.slotListSet [(runOther inp D r.lay.S.C0).1,
        (runOther inp D r.lay.S.C0).2]) := by
    intro s Z hZ a t ha
    rw [mval_restAround (fun _ => hZ) a, hbank a]
    have h1 := host_interchange hinp hr hfine s t ha
    have h2 : inp.mval V a r.lay.S.C0.toSet ≤ D.cV a + D.RV a := by
      rw [← hcVa a]; linarith [PF.RV0 a]
    have h3 := (ypow_pos hk 1411).le
    have h4 : 5 * ypow k 1411 * inp.mval V a r.lay.S.C0.toSet ≤
        5 * ypow k 1411 * (D.cV a + D.RV a) := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hlampos : 0 < lam := by
    rw [hlam_def]; unfold lamOf; exact div_pos (div_pos hgpos (by positivity)) (by positivity)
  have hthr := OracleDenseSmallEPay.exchange_thresholds hk2 hinp.K_lt (g := |zPoolE D zR u| / k)
    hgpos.le (e_h := 20 * ypow k 1411) (by have := (ypow_pos hk 1411).le; positivity)
    ((exch_floor_arith hk).trans (mul_le_mul_of_nonneg_right hg (ypow_pos hk 5).le))
  have hpays : P.Pays V inp hM := by
    refine exchange_pays_rd hinp hdense hroute hk0 hPv hM (by rw [hset2]; exact hrun)
      (C_star := TK.C_star_trial) (by unfold TK.C_star_trial; norm_num)
      (OracleDenseFineCycleStage.scaleConditions_inp hinp hdense) hret' hgpos
      ⟨i₁, hi₁, i₂, hi₂, by rw [hexZ, hexZ]; exact hrange⟩ rfl
      (div_pos hlampos (by positivity)) le_rfl
      (by have := (ypow_pos hk 1411).le; positivity)
      (fun a t ha => hint w.s₁ w.X hs.X_sub a t ha) (fun a t ha => hint w.s₂ w.Y hs.Y_sub a t ha)
      hthr.1 hthr.2 hM₀ ht₀ hzB (by have := a_tol_nonneg hk TK.A_trial inp.j; positivity)
      (ypow_pos hk 1245).le (exch_aff_arith hk inp.j)
  have hspec := runPlacementOrd_spec2 C_w hCw0 hinp hdense hPv
    (S₂ := (runOther inp D r.lay.S.C0).2) rfl (stockOrder k).symm
  -- the extended invariant of every candidate's holdings
  have hfragC : ∀ c (pay : Fin k → List CakeSlot),
      blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card → (∀ l, (pay l).length ≤ 4) →
      GrantsPW (fun l => P.hold c l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => P.hold c l ++ pay l) := by
    intro c pay hrunsP hpaylen hpw
    obtain ⟨Eh, hEh, hown⟩ := exOwnR_inl (exHostsOf inp r D w) R_T' c
    exact frag_exchHold_of_eq hh hpart hgr hs.hne hs.h₁ hs.h₂ w.X w.Y Eh hEh _ hown hrunsP
      hpaylen hpw
  have hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants := by
    rw [hgr]
    refine frag_poolGrants hh hpart ?_
    rw [← hgr]
    exact GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover PF.cover)
  have hreadC : ∀ c, (OracleDenseProp334.readCost inp (P.hold c) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
    intro c
    have hpw0 := GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hPv.cover c))
    have hpw : GrantsPW (fun l => P.hold c l ++ ([] : List CakeSlot)) := by simpa using hpw0
    have h := readCost_le_of_frag2 hinp (hfragC c (fun _ => []) (blockRuns_nil_le blk hk hh.contig)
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
          (fun pay hpf hpw => hfragC c pay (blockRuns_payFam2 blk hk hh.contig hdisj2 hpf)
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

end ExchExit

/-! ## Part 18: The extension of the anchor

The marks of the extended demand reuse the old mark of every row whose demand did not rise, and cut
a new, later mark in the others (`extMarks_spec`). So a row outside the class of the witness's other
row keeps its mark, which is at most the old attainer's, and the old attainer's mark only moves
later. Hence the final attainer is the old attainer or a row whose demand the extension raised to
its signed difference (`final_attainer`). -/

section Extension

open Classical

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The attaining row of a demand with a positive part has a positive demand and the latest mark. -/
lemma topOf_spec (hk : 1 ≤ k) (dem marks : Fin k → ℝ) (hex : ∃ a, 0 < dem a) :
    0 < dem (topOf hk dem marks) ∧ ∀ a, 0 < dem a → marks a ≤ marks (topOf hk dem marks) := by
  have hne : (Finset.univ.filter fun a => 0 < dem a).Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hu : topOf hk dem marks = (Finset.exists_max_image _ marks hne).choose := by
    unfold topOf; rw [dite_eq_left hne]
  obtain ⟨hmem, hmax⟩ := (Finset.exists_max_image _ marks hne).choose_spec
  rw [← hu] at hmem hmax
  exact ⟨(Finset.mem_filter.mp hmem).2,
    fun a ha => hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩

/-- **The extended demand** is the old demand, raised to `|z_a|` in the rows linked to `ro`. -/
lemma demOf_extDt (st : DensePrelimState n K k) (res : RecutProbeRes k) (cb : FineCb n K k)
    (ro : Fin k) (zR : Fin k → ℝ) (a : Fin k) :
    demOf st (extDt inp res cb ro zR) cb.aux_p a =
      max (demF st res cb a)
        (if (OracleDensePrelim.linkGraph inp).Reachable a ro then |zR a| else 0) := by
  unfold demOf extDt demF demOf
  ac_rfl

/-- **The extension of the marks.** -/
lemma extMarks_spec (A : CakeSlot) {Kt : ℝ} (hKt : 0 < Kt) {dem dem' marks : Fin k → ℝ}
    (hdem0 : ∀ a, 0 ≤ dem a) (hle : ∀ a, dem a ≤ dem' a)
    (hm : ∀ a, MarkOKD V inp A Kt dem a (marks a))
    (hhost : ∀ a, Kt * dem' a ≤ inp.mval V a A.toSet) :
    RWTree.Spec V (fun marks' => (∀ a, MarkOKD V inp A Kt dem' a (marks' a)) ∧
        (∀ a, ¬ dem a < dem' a → marks' a = marks a) ∧ ∀ a, marks a ≤ marks' a) k
      (extMarks inp A Kt dem dem' marks) := by
  have hrun := spec_runFin (V := V) k
    (fun a x => MarkOKD V inp A Kt dem' a x ∧ (¬ dem a < dem' a → x = marks a) ∧ marks a ≤ x)
    (fun _ => 1)
    (fun a => if dem a < dem' a then RWTree.askCut (inp.reader a) A.leftEnd (Kt * dem' a)
      else .pure (marks a)) (fun a => by
      by_cases hd : dem a < dem' a
      · rw [ite_eq_left hd]
        have hle1 : Kt * dem' a ≤ (V (inp.reader a)).val (Set.Icc A.leftEnd 1) :=
          (hhost a).trans ((V (inp.reader a)).val_mono fun x hx =>
            ⟨hx.1.le, hx.2.trans A.hRight⟩)
        have hd0 : 0 < dem' a := lt_of_le_of_lt (hdem0 a) hd
        refine (RWTree.Spec.askCut (inp.reader a) A.hLeft (A.hLe.trans A.hRight)
          (mul_nonneg hKt.le hd0.le) hle1).mono_post fun x hx => ?_
        refine ⟨⟨fun _ => hx, fun hn => absurd hd0 hn⟩, fun hn => absurd hd hn, ?_⟩
        obtain ⟨hx1, -, hx3⟩ := hx
        by_cases h0 : 0 < dem a
        · obtain ⟨-, -, hv⟩ := (hm a).1 h0
          by_contra hlt
          push Not at hlt
          have hsub : Set.Icc A.leftEnd x ⊆ Set.Icc A.leftEnd (marks a) :=
            Set.Icc_subset_Icc le_rfl hlt.le
          have := (V (inp.reader a)).val_mono hsub
          rw [hx3, hv] at this
          have : Kt * dem' a ≤ Kt * dem a := this
          have := (mul_le_mul_iff_of_pos_left hKt).mp this
          linarith
        · rw [(hm a).2 h0]; exact hx1
      · rw [ite_eq_right hd]
        have heq : dem' a = dem a := le_antisymm (not_lt.mp hd) (hle a)
        refine .pure ⟨?_, fun _ => rfl, le_rfl⟩
        rw [show MarkOKD V inp A Kt dem' a (marks a) = MarkOKD V inp A Kt dem a (marks a) by
          unfold MarkOKD; rw [heq]]
        exact hm a)
  unfold extMarks
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrun
  refine hrun.mono_post fun marks' h => ⟨fun a => (h a).1, fun a => (h a).2.1, fun a => (h a).2.2⟩

/-- **The final attainer** of the extended marks: the old attainer `u₀` if its new mark is the
latest, and otherwise a row whose demand the extension raised. -/
lemma final_attainer (hk : 1 ≤ k) {dem dem' marks marks' : Fin k → ℝ} {u₀ : Fin k}
    (hu₀ : u₀ = topOf hk dem marks) (hpos : 0 < dem u₀)
    (hle : ∀ a, dem a ≤ dem' a) (hkeep : ∀ a, ¬ dem a < dem' a → marks' a = marks a)
    (hmono : ∀ a, marks a ≤ marks' a) (hzero : ∀ a, ¬ 0 < dem a → marks a ≤ marks u₀) :
    let t := topOf hk dem' marks'
    let uf := if marks' u₀ = marks' t then u₀ else t
    marks' uf = marks' t ∧ 0 < dem' uf ∧ (uf = u₀ ∨ dem uf < dem' uf) := by
  intro t uf
  have hex' : ∃ a, 0 < dem' a := ⟨u₀, lt_of_lt_of_le hpos (hle u₀)⟩
  obtain ⟨htpos, htmax⟩ := topOf_spec hk dem' marks' hex'
  obtain ⟨-, hmax⟩ := topOf_spec hk dem marks ⟨u₀, hpos⟩
  rw [← hu₀] at hmax
  by_cases he : marks' u₀ = marks' t
  · have huf : uf = u₀ := by show (if marks' u₀ = marks' t then u₀ else t) = u₀; rw [ite_eq_left he]
    rw [huf]
    exact ⟨he, lt_of_lt_of_le hpos (hle u₀), Or.inl rfl⟩
  · have huf : uf = t := by show (if marks' u₀ = marks' t then u₀ else t) = t; rw [ite_eq_right he]
    rw [huf]
    refine ⟨rfl, htpos, Or.inr ?_⟩
    by_contra hnot
    have h1 : marks' t = marks t := hkeep t hnot
    have h2 : marks t ≤ marks u₀ := by
      by_cases h0 : 0 < dem t
      · exact hmax t h0
      · exact hzero t h0
    have h3 : marks u₀ ≤ marks' u₀ := hmono u₀
    have h4 : marks' u₀ ≤ marks' t := htmax u₀ (lt_of_lt_of_le hpos (hle u₀))
    exact he (le_antisymm h4 (by rw [h1]; linarith))

end Extension

/-! ## Part 19: The validity of the witnesses and of the callbacks -/

section CbValid

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **A good witness** of the signed demand `Dv` of row `i`: two different whole special slots at
the depot of the layout opposite to the witness host its arms, the arms are worth the same to the
row `ro` linked to `i`, and the demand is at most `N^5` times row `i`'s signed difference. -/
structure WitOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (w : ExtraWit k) (i : Fin k) (Dv : ℝ) : Prop where
  hne : w.s₁ ≠ w.s₂
  h₁ : HostIdx w.lay.rev w.s₁
  h₂ : HostIdx w.lay.rev w.s₂
  X_sub : w.X.toSet ⊆ (atom r.lay.S (.sp w.s₁)).toSet
  Y_sub : w.Y.toSet ⊆ (atom r.lay.S (.sp w.s₂)).toSet
  eq : inp.mval V w.ro w.X.toSet = inp.mval V w.ro w.Y.toSet
  reach : (OracleDensePrelim.linkGraph inp).Reachable i w.ro
  le : Dv ≤ N_prec k ^ 5 * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|

/-- **The hypotheses of the fine runner** beyond `RunHyp`: fine stock, a compression error that is
`0` or the class's fit error, child readers linked to their rows, and the route of the exchange's
charging. -/
structure FineHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) : Prop where
  fine : r.lay.S.kind = .fine
  fitB : ∀ i, st.bErr i = 0 ∨
    st.bErr i = (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i
  link : ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (rch st a i)
  route : inp.j = 1 ∨
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
    OracleEncBotFull.ActivePublicNotRetained K inp

/-- **The validity of the callbacks of the fine runner**: the auxiliary and extra demands fit the
anchor, every positive extra demand has a good witness, and the auxiliary and calibrated exits meet
their obligations. -/
structure FineCb.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) : Prop where
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_wit : ∀ i, 0 < cb.extraD i → WitOK V inp r (cb.extraW i) i (cb.extraD i)
  aux_spec : ∀ (res : RecutProbeRes k), res.Valid V inp st ext (spareHost r) steps recut →
    ∀ (u : Fin k) (D : SmallEData k),
    FCtx C_w j₀ V inp r st ext steps recut (demF st res cb) cb.defaultDst D →
    Funded (demF st res cb) u D → cb.aux_p u = demF st res cb u →
    ExitOK C_w V inp blk (4 / 64) (cb.runAux D u)
  cal_spec : ∀ (dem : Fin k → ℝ) (dst : Fin 2) (u : Fin k) (D : SmallEData k),
    FCtx C_w j₀ V inp r st ext steps recut dem dst D →
    (∀ a, KtaxF k * dem a < ypow k 83 * D.cV a) →
    D.RV u < 1 / 4 * D.acct.effVal V inp u → ExitOK C_w V inp blk (4 / 64) (cb.runCal D)

/-- The admissible hosts are whole at the depot of the retained layout. -/
lemma host_mem_placed (hr : r.Valid j₀ V inp) {dst : Fin 2} {s : Fin 8} (hs : HostIdx dst s) :
    atom r.lay.S (.sp s) ∈ (r.st.layout dst).placed (depot₀ inp) := by
  rw [hr.placed_eq dst, ← hr.lay_d]
  refine OracleDensePrelimV2.held_mem_placed ?_
  simp only [HostIdx, List.mem_cons, List.not_mem_nil, or_false] at hs
  fin_cases dst <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The admissible hosts lie in the working slot. -/
lemma host_sub_W (hr : r.Valid j₀ V inp) {dst : Fin 2} {s : Fin 8} (hs : HostIdx dst s) :
    (atom r.lay.S (.sp s)).toSet ⊆ inp.W_slot.toSet := by
  have hcov := hr.st_valid.cover dst
  have hmem := host_mem_placed hr hs
  rw [← hcov.cover]
  refine Set.subset_union_of_subset_left ?_ _
  refine Set.subset_iUnion_of_subset (depot₀ inp) ?_
  intro x hx
  exact mem_sls.mpr ⟨_, hmem, hx⟩

/-- **The witness of a signed attainer is good.** -/
lemma sigWit_ok (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) {u : Fin k}
    (hpos : 0 < demF st res cb u) (hDt : DtOf res cb.extraD u = demF st res cb u) :
    WitOK V inp r (sigWit cb res (demF st res cb) u) u (demF st res cb u) := by
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hh.inp_valid.two_le_k
  by_cases hx : cb.extraD u = demF st res cb u
  · have hw : sigWit cb res (demF st res cb) u = cb.extraW u := by
      unfold sigWit; rw [ite_eq_left hx]
    rw [hw, ← hx]
    exact hcb.extra_wit u (by rw [hx]; exact hpos)
  · have hD : res.D_tr u = demF st res cb u := by
      unfold DtOf at hDt
      rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
      · rw [h] at hDt; exact hDt
      · rw [h] at hDt; exact absurd hDt hx
    obtain ⟨w, hw, hro, -, hXW, hYS, -, heq, hle⟩ := hres.wit_spec u (by rw [hD]; exact hpos)
    have hsw : sigWit cb res (demF st res cb) u =
        ⟨w.lay, w.r_other, wI w.lay, spI w.lay, w.X, w.Y⟩ := by
      unfold sigWit; rw [ite_eq_right hx, hw]
    rw [hsw]
    have hCp : C_probe k ≤ N_prec k ^ 5 := by
      unfold C_probe
      rw [← ypow_def, inv_pow, inv_inv]
      have hN : (1 : ℝ) ≤ N_prec k := by
        unfold N_prec; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact pow_le_pow_right₀ hN (by norm_num)
    refine ⟨(spI_ne_wI w.lay).symm, ?_, ?_, ?_, ?_, heq, ?_, ?_⟩
    · have : ∀ l : Fin 2, HostIdx l.rev (wI l) := by unfold HostIdx; decide
      exact this w.lay
    · have : ∀ l : Fin 2, HostIdx l.rev (spI l) := by unfold HostIdx; decide
      exact this w.lay
    · show w.X.toSet ⊆ (atom r.lay.S (.sp (wI w.lay))).toSet
      rw [← hr.W_slot w.lay, ← hh.same.W_slot w.lay]; exact hXW
    · exact hYS
    · rw [hro]; exact hfh.link w.lay u
    · rw [← hD]
      exact hle.trans (mul_le_mul_of_nonneg_right hCp (abs_nonneg _))

end CbValid

/-! ## Part 20: The guarantee of the fine runner

The signed stage reads the arms (`2k` queries), returns a fresh measurement on an excessive signed
difference (`excDisc_post`), and otherwise extends the anchor (`k` cuts) and runs Section F.5 on the
extended marks (`signedStage_spec`). Together with the marking and the probe, the runner fits
`(16/64)` of the level budget, and every outcome has the guarantee of the audit
(`runProbeAndF5Fine_spec`). -/

section FineSpec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- `N^{-18000} ≤ F / (400 k K_tax)`. -/
lemma exc_gap (hk : 1 ≤ k) : ypow k 18000 ≤ Fm k / (400 * k * KtaxF k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have e1 : Fm k / (400 * k * KtaxF k) = 5 / 2 * (ypow k 3 * ypow k 1245 * ypow k 1) := by
    unfold Fm KtaxF
    have hy1 : ypow k 1 = 1 / (1000 * k) := by
      rw [eq_div_iff (by positivity)]; linarith [hy]
    rw [hy1]
    field_simp
    ring
  have e2 : ypow k 3 * ypow k 1245 * ypow k 1 = ypow k 1249 := by
    rw [← ypow_add' k (rfl : 3 + 1245 = 1248), ← ypow_add' k (rfl : 1248 + 1 = 1249)]
  rw [e1, e2]
  have := ypow_anti hk (show 1249 ≤ 18000 by norm_num)
  have := (ypow_pos hk 1249).le
  linarith

/-- **An excessive signed difference is a fresh measurement.** The other row values the two arms
equally, so one arm's share differs by at least half the signed difference between the two rows. -/
lemma excDisc_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {w : ExtraWit k} {i : Fin k}
    {Dv : ℝ} (hw : WitOK V inp r w i Dv) {fX fY : Fin n → ℝ}
    (hfX : ∀ a, fX (inp.reader a) = inp.mval V a w.X.toSet)
    (hfY : ∀ a, fY (inp.reader a) = inp.mval V a w.Y.toSet) {a : Fin k}
    (ha : Fm k * r.full.sv a / (200 * k) < KtaxF k * |fX (inp.reader a) - fY (inp.reader a)|) :
    AuditPost C_w V inp blk (excDisc inp r.full.sv w fX fY a) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hXW : w.X.toSet ⊆ inp.W_slot.toSet := hw.X_sub.trans (host_sub_W hr hw.h₁)
  have hYW : w.Y.toSet ⊆ inp.W_slot.toSet := hw.Y_sub.trans (host_sub_W hr hw.h₂)
  have hsa : r.full.sv a = inp.mval V a inp.W_slot.toSet := hr.sv_eq a
  have hsr : r.full.sv w.ro = inp.mval V w.ro inp.W_slot.toSet := hr.sv_eq w.ro
  have hpa : 0 < inp.mval V a inp.W_slot.toSet := hinp.mval_pos a
  have hpr : 0 < inp.mval V w.ro inp.W_slot.toSet := hinp.mval_pos w.ro
  set xa := inp.mval V a w.X.toSet / inp.mval V a inp.W_slot.toSet
  set ya := inp.mval V a w.Y.toSet / inp.mval V a inp.W_slot.toSet
  set xr := inp.mval V w.ro w.X.toSet / inp.mval V w.ro inp.W_slot.toSet
  set yr := inp.mval V w.ro w.Y.toSet / inp.mval V w.ro inp.W_slot.toSet
  have hxyr : xr = yr := by simp only [xr, yr, hw.eq]
  have hgap : Fm k / (200 * k * KtaxF k) < |xa - ya| := by
    have h1 : |xa - ya| = |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| /
        inp.mval V a inp.W_slot.toSet := by
      simp only [xa, ya]; rw [← sub_div, abs_div, abs_of_pos hpa]
    rw [h1, lt_div_iff₀ hpa, ← hfX a, ← hfY a]
    rw [hsa] at ha
    have : Fm k / (200 * k * KtaxF k) * inp.mval V a inp.W_slot.toSet =
        (Fm k * inp.mval V a inp.W_slot.toSet / (200 * k)) / KtaxF k := by
      field_simp
    rw [this, div_lt_iff₀ hKpos]
    linarith
  have htri : |xa - ya| ≤ |xa - xr| + |ya - yr| := by
    have : xa - ya = (xa - xr) - (ya - yr) := by rw [hxyr]; ring
    rw [this]; exact abs_sub _ _
  have hhalf : Fm k / (200 * k * KtaxF k) = 2 * (Fm k / (400 * k * KtaxF k)) := by
    field_simp; ring
  have hg := exc_gap hk
  have hdisc : (N_prec k)⁻¹ ^ c_disc = ypow k 18000 := disc_eq k
  have hfrag : DenseOutFrag2 K inp.j inp.G inp.reader blk (excDisc inp r.full.sv w fX fY a) := by
    unfold excDisc; split_ifs <;> exact denseOutFrag2_discrepancy _ _ _ _ _ _ _ _
  refine ⟨?_, hfrag, fun acct kind h => ?_⟩
  · unfold excDisc
    rw [hfX a, hfX w.ro, hfY a, hfY w.ro, hsa, hsr]
    split_ifs with hc
    · refine ⟨hXW, ?_⟩
      rw [hdisc]
      have : Fm k / (400 * k * KtaxF k) ≤ |xa - xr| := by linarith
      linarith
    · refine ⟨hYW, ?_⟩
      rw [hdisc]
      push Not at hc
      have : Fm k / (400 * k * KtaxF k) ≤ |ya - yr| := by linarith
      linarith
  · unfold excDisc at h; split_ifs at h

/-- **The signed stage meets the guarantee** within the budget of the stage on the marks. -/
theorem signedStage_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k)
    {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demF st res cb) a (marks a))
    {u₀ : Fin k} (hu₀ : u₀ = topOf hk (demF st res cb) marks) (hpos : 0 < demF st res cb u₀)
    (hDt : DtOf res cb.extraD u₀ = demF st res cb u₀) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (signedStage inp r st steps recut cb res hk marks u₀) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  set dem := demF st res cb with hdem_def
  set w := sigWit cb res dem u₀ with hw_def
  have hw : WitOK V inp r w u₀ (dem u₀) := sigWit_ok hh hfh hcb hres hpos hDt
  have hN5 : (1 : ℝ) ≤ N_prec k ^ 5 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN : (1 : ℝ) ≤ N_prec k := by unfold N_prec; nlinarith
    exact one_le_pow₀ hN
  -- the base demand
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hDt0 a).trans (le_demOf_D a)
  unfold signedStage
  refine (SpecDep.of_spec (readSlot_spec V inp w.X)).bind fun fX mX ⟨hfX, hmX⟩ => ?_
  refine (SpecDep.of_spec (readSlot_spec V inp w.Y)).bind fun fY mY ⟨hfY, hmY⟩ => ?_
  by_cases hbad : ∃ a, Fm k * r.full.sv a / (200 * k) <
      KtaxF k * |fX (inp.reader a) - fY (inp.reader a)|
  · rw [dite_eq_left hbad]
    refine .pure ⟨?_, excDisc_post hinp hr hw hfX hfY hbad.choose_spec⟩
    have h := le_budget_of_A hCw hinp (q := ((k + (mX + (mY + 0)) : ℕ) : ℝ)) (by
      have hkA := k_le_A hinp
      have hA1 := one_le_A hinp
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
  set Dt' := extDt inp res cb w.ro zR with hDt'_def
  set dem' := demOf st Dt' cb.aux_p with hdem'_def
  have hdemeq : ∀ a, dem' a = max (dem a)
      (if (OracleDensePrelim.linkGraph inp).Reachable a w.ro then |zR a| else 0) :=
    fun a => demOf_extDt st res cb w.ro zR a
  have hle : ∀ a, dem a ≤ dem' a := fun a => by rw [hdemeq a]; exact le_max_left _ _
  have hD' : ∀ i, res.D_tr i ≤ Dt' i := fun i => (le_max_left _ _).trans (le_max_left _ _)
  have hext0 : ∀ a, 0 ≤ (if (OracleDensePrelim.linkGraph inp).Reachable a w.ro then |zR a|
      else 0) := fun a => by split_ifs <;> simp
  have hDt'0 : ∀ a, 0 ≤ Dt' a := fun a => (hDt0 a).trans (le_max_left _ _)
  have hzfit : ∀ a, KtaxF k * |zR a| ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a; rw [← hr.sv_eq a]; exact hbad a
  have hDt'fit : ∀ a, KtaxF k * Dt' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (DtOf res cb.extraD a) _ ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le]
    refine max_le (hDtfit a) ?_
    split_ifs
    · exact hzfit a
    · rw [mul_zero]; exact div_nonneg (mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le)
        (by positivity)
  have hhost' : ∀ a, KtaxF k * dem' a ≤ inp.mval V a r.st.anchorHost.toSet := by
    intro a
    have hfit : KtaxF k * dem' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
      show KtaxF k * max (max (Dt' a) (st.bErr a)) (cb.aux_p a) ≤ _
      rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
      exact max_le (max_le (hDt'fit a) (hh.same.bErr_fit' hr a)) (hcb.aux_le a)
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
      mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hfit.trans (this.trans hA)
  refine (SpecDep.of_spec (extMarks_spec (V := V) (inp := inp) r.st.anchorHost hKpos hdem0 hle hm
    hhost')).bind fun marks' mE ⟨⟨hm', hkeep, hmono⟩, hmE⟩ => ?_
  have hzero : ∀ a, ¬ 0 < dem a → marks a ≤ marks u₀ := by
    intro a ha
    rw [(hm a).2 ha]
    exact ((hm u₀).1 hpos).1
  obtain ⟨huf, hufpos, hufcase⟩ := final_attainer hk hu₀ hpos hle hkeep hmono hzero
  set uf := if marks' u₀ = marks' (topOf hk dem' marks') then u₀ else topOf hk dem' marks'
    with huf_def
  -- what the exchange needs of the final attainer
  have hreachf : (OracleDensePrelim.linkGraph inp).Reachable uf w.ro := by
    rcases hufcase with h | h
    · rw [h]; exact hw.reach
    · by_contra hn
      rw [hdemeq uf, ite_eq_right hn, max_eq_left (hdem0 uf)] at h
      exact lt_irrefl _ h
  have hsig : SigOK V inp r w.lay.rev dem' uf w zR := by
    refine ⟨hw.hne, hw.h₁, hw.h₂, hw.X_sub, hw.Y_sub, hw.eq, hzR, hreachf, ?_, ?_⟩
    · rcases hufcase with h | h
      · rw [h, hdemeq u₀, ite_eq_left hw.reach]
        refine max_le ?_ ?_
        · have := hw.le; rw [← hzR] at this; exact this
        · have := abs_nonneg (zR u₀); nlinarith
      · rw [hdemeq uf, ite_eq_left hreachf] at h ⊢
        have hmx : max (dem uf) |zR uf| = |zR uf| := by
          rcases max_choice (dem uf) |zR uf| with h' | h'
          · rw [h'] at h; exact absurd h (lt_irrefl _)
          · exact h'
        rw [hmx]
        have := abs_nonneg (zR uf); nlinarith
    · intro a ha
      rw [hdemeq a, ite_eq_left ha]
      exact le_max_right _ _
  refine (afterMarksF_spec hCw' hh hcb.aux_le hres hk hD' hDt'0 hDt'fit hm' w.lay.rev uf huf
    (fun _ => hufpos) (some (w, zR))
    (fun D hF hd hq => hcb.cal_spec dem' w.lay.rev uf D hF hd hq) (fun h => by cases h)
    (fun h => by cases h)
    (fun w' zR' hsome D hF hfund => by
      cases hsome
      exact exchExit_spec hCw hh hfh.fine hfh.route hF hfund hsig)
    (k + (mX + (mY + mE))) (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
  have e : k + (mX + (mY + (mE + q))) = k + (mX + (mY + mE)) + q := by omega
  rw [e]; exact hq

/-- **Section F.5 after the probe, with the funded payments.** -/
theorem afterProbeF_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbeF inp r st steps recut cb res) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  have hdem0 : ∀ a, 0 ≤ demF st res cb a := fun a => (hDt0 a).trans (le_demOf_D a)
  have hhost : ∀ a, KtaxF k * demF st res cb a ≤ inp.mval V a r.st.anchorHost.toSet := by
    intro a
    have hfit : KtaxF k * demF st res cb a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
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
  unfold afterProbeF
  rw [dite_eq_left hk]
  refine (SpecDep.of_spec (markDem_spec V inp r.st.anchorHost hKpos.le hdem0 hhost)).bind
    fun marks m₀ ⟨hm, hm₀⟩ => ?_
  have hm₀' : ((m₀ : ℕ) : ℝ) ≤ k := by exact_mod_cast hm₀
  set u₀ := topOf hk (demF st res cb) marks with hu₀
  by_cases hsg : 0 < demF st res cb u₀ ∧ cb.aux_p u₀ ≠ demF st res cb u₀ ∧
      st.bErr u₀ ≠ demF st res cb u₀
  · rw [ite_eq_left hsg]
    have hDt : DtOf res cb.extraD u₀ = demF st res cb u₀ := by
      rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u₀ with
        h | h | h
      · exact absurd h.symm hsg.2.1
      · exact absurd h.symm hsg.2.2
      · exact h.symm
    refine (signedStage_spec hCw hh hfh hcb hres hk hm rfl hsg.1 hDt).mono
      fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    exact this.trans hq
  · rw [ite_eq_right hsg]
    have hupos : (∃ a, 0 < demF st res cb a) → 0 < demF st res cb u₀ := fun hex =>
      (topOf_spec hk _ marks hex).1
    refine (afterMarksF_spec hCw' hh hcb.aux_le hres hk (Dt := DtOf res cb.extraD)
      (fun i => le_max_left _ _) hDt0 hDtfit hm cb.defaultDst u₀ rfl hupos none
      (fun D hF hd hq => hcb.cal_spec _ cb.defaultDst u₀ D hF hd hq)
      (fun _ D hF hfund hA => hcb.aux_spec res hres u₀ D hF hfund hA)
      (fun _ D hF hfund hA => by
        refine fitExit_spec hCw hh hfh.fine hF hfund ?_
        have hpos : 0 < demF st res cb u₀ := hfund.1
        have hA' : cb.aux_p u₀ ≠ demF st res cb u₀ := hA
        have hb : st.bErr u₀ = demF st res cb u₀ := by
          by_contra hb
          exact hsg ⟨hpos, hA', hb⟩
        show demF st res cb u₀ = _
        rcases hfh.fitB u₀ with h0 | h1
        · exfalso; rw [h0] at hb; rw [← hb] at hpos; exact lt_irrefl _ hpos
        · rw [← hb, h1])
      (fun _ _ h => by cases h) k (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    exact this.trans hq

/-- **The fine runner meets its guarantee**: within `(16/64)` of the level budget, every outcome
has the guarantee of the audit, given the probe's hypotheses, the fine regime and valid
callbacks. -/
theorem runProbeAndF5Fine_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runProbeAndF5Fine inp r st ext steps recut cb) := by
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
  unfold runProbeAndF5Fine
  refine (runF5RecutProbe_spec hCw hh.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbeF_spec hCw hh hfh hcb hpost).mono fun out q ⟨hq, hout⟩ => ⟨?_, hout⟩
      push_cast
      linarith

end FineSpec

/-! ## Part 21: The exits of a failed packet test, on any state with the same pieces

After a failed packet test the fine runner's calibrated exit measures the failed packet `I_s`
inside the account (`OracleDenseFineNeutralPosted.missMeas`). The facts it uses are those of
`OracleDenseFineNeutralPosted` Part 4, restated for the context `FCtx` of the fine runner, whose
state need only place the pieces of the ready hand-off (`exit_shapeF`, `exit_lenF`, `exit_fragF`,
`missMeas_specF`). The calibrated exit learns that the anchor holds less than a quarter of the
attaining row's account, so the measurement succeeds (`not_measFails_of_cal`). There is no
auxiliary or extra demand, so the callbacks of a failed packet test are valid (`missCbF_valid`). -/

section MissF

open Classical
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid κS)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutralPosted (missMeas MeasFails measExit_spec
  not_measFails_of_cal meas_cost three_len_le pk_sub_C0 ypow996_le)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The callbacks of a failed packet test**: no auxiliary or extra demand, and the calibrated exit
measures the failed packet. -/
noncomputable def missCbF (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) : FineCb n K k where
  aux_p := fun _ => 0
  extraD := fun _ => 0
  extraW := fun _ => ⟨0, i, 0, 0, OracleDenseFinePrelim.e0, OracleDenseFinePrelim.e0⟩
  defaultDst := 0
  runAux := fun _ _ => .pure (nilF inp)
  runCal := fun D => missMeas inp r pk i s D (.pure (nilF inp))

/-- **The account of an exit**: the held chart, the reserve `C₀` and the anchor. -/
lemma exit_shapeF (hfine : r.lay.S.kind = .fine) {dem : Fin k → ℝ} {dst : Fin 2}
    {D : SmallEData k} (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) :
    D.acct.E.map TK.WeightedSlot.slot = D.d.E.map TK.WeightedSlot.slot ++ [r.lay.S.C0, D.R] ∧
    (∀ a, D.acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) D.d.E +
      inp.mval V a r.lay.S.C0.toSet + inp.mval V a D.R.toSet) ∧
    D.d.E = recHeld (steps dst) := by
  have hr := hF.ctx.ready
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, -⟩ := hF.extra
  obtain ⟨hk, hP, sR, sS, hd⟩ := hF.data
  have hdC : D.d.C = some r.lay.S.C0 := by rw [hd]; exact layReserve_fineV2 hr hfine dst
  have hDC : D.C = some r.lay.S.C0 := hC.trans hdC
  refine ⟨?_, fun a => ?_, by rw [hd]; rfl⟩
  · rw [hF.sem.1, hheld, hDC]
    simp [map_slot_zeroStat, OracleDenseAuditF5.map_slot_plain]
  · rw [hacct, D.d.effVal_retAcct G' xR 0 0 0 a, hdC, ← hRR]
    simp [optSet, TK.slotListSet_singleton]

/-- The held slots of an exit's account: at most `divSlotCap K (j + 1) + 5`. -/
lemma exit_lenF (hfine : r.lay.S.kind = .fine)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) :
    D.acct.E.length ≤ divSlotCap K (inp.j + 1) + 5 := by
  obtain ⟨hE, -, hdE⟩ := exit_shapeF hfine hF
  have h := congrArg List.length hE
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
  have h2 := hF.ctx.recHeld_len hElen dst
  rw [← hdE] at h2
  omega

/-- **The grants of an exit's account satisfy the extended invariant.** -/
theorem exit_fragF (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {dem : Fin k → ℝ}
    {dst : Fin 2} {D : SmallEData k} (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk D.acct.grants := by
  have hc := hF.ctx
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hpw : GrantsPW D.acct.grants :=
    GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover hF.sem.2.1.cover)
  obtain ⟨G', xR, hpart, hacct, -, -, -, -⟩ := hF.extra
  obtain ⟨hk, hP, sR, sS, hd⟩ := hF.data
  obtain ⟨d, acct, held, C, R, cV, RV⟩ := D
  dsimp only at hpart hacct hd hpw ⊢
  subst hd
  subst hacct
  have hm : r.P.m = GlobalComplexity.stockM K inp.j := hr.P_m
  have hX := OracleDenseF5Recut.sum_Xret_le hr dst
    (fun t => G' ((shellTitle (depot₀ inp)).symm t)) (r.st.anchorHost.suffixAt xR)
  exact frag_of_decomp_b hc dst (hh.children.shrink dst) (hh.co dst) blk (hh.children.frag dst)
    (hh.recut_ok dst).2.2 hh.blocks hh.contig hk (OracleDenseF5Recut.rebal_part hr hpart) ∅
    (by simp)
    (fun l => OracleDenseF5Recut.Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR) l) (by omega) hpw
    (fun l => OracleDenseF5Recut.rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := cV) (dem := dem) hinp hr G' xR l)

variable {rr : FinePrelimReady n K k}
  {pk : OracleDenseFineNeutral.Packets k rr.v2.lay.S.numForeground}
  {i : Fin k} {s : Fin rr.v2.lay.S.numForeground}

/-- **The measurement of the failed packet in an exit of the fine runner** has the guarantee of the
audit within `(4/64)` of the level budget, when its fallback has it within `(3/64)` after a failed
measurement. -/
theorem missMeas_specF (hCw : 768 ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk rr.v2 st ext steps recut) (hr : rr.Valid j₀ V inp)
    (hfine : rr.v2.lay.S.kind = .fine) (hmiss : PkMiss.Valid V inp rr pk i s)
    {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp rr.v2 st ext steps recut dem dst D)
    {fb : RWTree n (EnclosedLevelOutcome k)}
    (hfb : MeasFails V inp D.acct (pk.I s) i →
      SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) fb) :
    ExitOK C_w V inp blk (4 / 64) (missMeas inp rr pk i s D fb) := by
  have hinp := hh.inp_valid
  have hdense := hh.dense
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  obtain ⟨hE, -, -⟩ := exit_shapeF hfine hF
  have hacct := hF.sem.2.1
  have hpos := hF.sem.2.2.1
  have hI : (pk.I s).toSet ⊆ TK.wslotSet D.acct.E := by
    unfold TK.wslotSet
    rw [hE, TK.slotListSet_append, TK.slotListSet_cons]
    exact (pk_sub_C0 hmiss).trans (Set.subset_union_of_subset_right Set.subset_union_left _)
  have hvref : inp.mval V inp.r_ref (pk.I s).toSet =
      OracleDenseFineNeutral.yR rr s * OracleDenseFineNeutral.cR rr inp.r_ref := by
    rw [OracleDenseC2Prelim.ref_mval hinp]; exact hmiss.cut.ref_I s
  have hlen := three_len_le hdense (exit_lenF hfine hh.children.Elen hF)
  have hcost : 2 * (D.acct.E.length : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    have h1 := exit_lenF hfine hh.children.Elen hF
    have h2 := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
    have h3 : GlobalComplexity.stockM K inp.j ≤ k := hr.v2.P_m ▸ hr.v2.P_m_le.2
    have h4 : D.acct.E.length ≤ 6 * k := by omega
    have h5 : (D.acct.E.length : ℝ) ≤ 6 * k := by exact_mod_cast h4
    have hkA := k_le_A hinp
    have := OracleDenseFineNeutralPosted.twelveA_le hCw hinp
    nlinarith
  unfold missMeas
  refine (measExit_spec hk hacct hpos hI (hmiss.cut.vals i s).symm hvref
    (exit_fragF hh hF) hlen (by positivity) hfb).mono fun out q ⟨hq, hpost⟩ =>
      ⟨by linarith, hpost⟩

/-- **The callbacks of a failed packet test are valid** on any state with the same pieces: the
auxiliary exit never runs, and the calibrated exit's measurement always succeeds. -/
theorem missCbF_valid (hCw : 768 ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk rr.v2 st ext steps recut) (hr : rr.Valid j₀ V inp)
    (hreg : OracleDenseFineNeutral.RegimeR inp rr) (hmiss : PkMiss.Valid V inp rr pk i s) :
    FineCb.Valid C_w j₀ V inp blk rr.v2 st ext steps recut (missCbF inp rr pk i s) := by
  have hinp := hh.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfine : rr.v2.lay.S.kind = .fine := hreg.1
  have hfit : ∀ a, KtaxF k * (0 : ℝ) ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    rw [mul_zero]
    exact div_nonneg (mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le) (by positivity)
  refine ⟨fun _ => le_rfl, hfit, fun _ => le_rfl, hfit, fun i' h => absurd h (lt_irrefl _), ?_, ?_⟩
  · intro res _ u D _ hfund hA
    exfalso
    have h1 := hfund.1
    have h2 : (0 : ℝ) = demF st res (missCbF inp rr pk i s) u := hA
    linarith
  · intro dem dst u D hF _ hRu
    refine missMeas_specF hCw hh hr hfine hmiss hF fun hf => ?_
    exfalso
    obtain ⟨hE, hU, hdE⟩ := exit_shapeF hfine hF
    have hDC := (hF.poolFacts hfine).C_eq
    have hoptC : optSet D.C = rr.v2.lay.S.C0.toSet := by
      rw [hDC]; simp [optSet, TK.slotListSet_singleton]
    have hcR : ∀ a, OracleDenseFineNeutral.cR rr a = inp.mval V a rr.v2.lay.S.C0.toSet :=
      fun a => OracleDenseFineNeutral.cR_eq hinp hr a
    have hheld : HeldOK K inp.j D.d.E := hF.hyp.held
    have hsem := hF.sem
    have hRu' : inp.mval V u D.R.toSet < 1 / 4 * D.acct.effVal V inp u := by
      rw [← hF.RV_eq u]; exact hRu
    refine not_measFails_of_cal hk hsem.2.1 hsem.2.2.1 hE hheld hU hF.smallE hRu' (fun a b => ?_)
      (fun a b => (hsem.2.2.2 a b).2.2) (pk_sub_C0 hmiss) (y := OracleDenseFineNeutral.yR rr s)
      ?_ ?_ hf
    · have := (hsem.2.2.2 a b).2.1
      rw [hoptC] at this
      exact this
    · have h := hmiss.bad
      rw [hcR i, hmiss.cut.vals i s] at h
      exact h
    · rw [← hcR, OracleDenseC2Prelim.ref_mval hinp]; exact hmiss.cut.ref_I s

end MissF

/-! ## Part 22: The complete hand-off of a failed packet test

After a failed packet test we want every exit of Section F.5 to be verified, the funded payments
included. The private-price payment needs a compression error that is the class's fit error, so the
hand-off first moves every row's matched-entry error into the children
(`OracleDenseSmallEPay.zeroMErrStage`, `6 k` queries). Then both layouts run their children on the
refined tables, the audit lifts their discrepancies and recuts and restores both layouts, and the
fine runner runs with the measuring exits of the failed packet (`runMissHandOffComplete`). Every
outcome has the guarantee of the audit within `(19/64)` of the level budget
(`runMissHandOffComplete_spec`). -/

section MissComplete

open Classical
open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp ZeroMErrPost
  zeroMErrStage_spec)
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid PayOutcome runDenseFineNeutralPay
  runDenseFineNeutralPay_spec)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse stHandOff runDenseF1CoreS_spec
  frag2_intactS small_stages_le)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)

variable {n K k : ℕ}

/-- **The complete hand-off of a failed packet test**: the zero-error refinement, the two layouts
on the refined tables, the audit core, and the fine runner with the measuring exits. -/
noncomputable def runMissHandOffComplete {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) : RWTree n (EnclosedLevelOutcome k) :=
  (zeroMErrStage inp r.v2).bind fun z =>
    match z with
    | .inl out => .pure out
    | .inr p =>
      (OracleDenseMasterV2.runChildLoops rec blk inp p.1).bind fun L =>
        (runDenseF1Core inp (stHandOff p.1 p.2 0 fun _ => .pure (nilF inp)) blk
            (pairSteps L.1 L.2)).bind fun o =>
          match o with
          | .inl out => .pure out
          | .inr recut => runProbeAndF5Fine inp r.v2 p.1 p.2 (pairSteps L.1 L.2) recut
              (missCbF inp r pk i s)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **What the refined state guarantees** at any level: it is valid with a valid audit extension, a
debit-free title in every row, the class's fit error as compression error, the pieces of the ready
hand-off, children coarser than the call, and children that differ from the ready hand-off's only
in their tables. -/
structure ZOKF (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) :
    Prop where
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  fitB : ∀ i, st.bErr i =
    (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  same : SamePhys r.v2 st
  co : Coarse inp st
  child_eq : ∀ a, (st.layout a).child =
    { (r.v2.st.layout a).child with A_mod := (st.layout a).child.A_mod }

/-- **The refined state** meets `ZOKF`. -/
theorem zOKF_of_post {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    (h : ZeroMErrPost C_w j₀ V inp r.v2 blk (.inr (st, ext))) : ZOKF j₀ V inp r st ext := by
  obtain ⟨hst, hext, hfree, hfit, -, hphys, hanc, hc0, hexteq⟩ := h
  have hceq : ∀ a, (st.layout a).child =
      { (r.v2.st.layout a).child with A_mod := (st.layout a).child.A_mod } :=
    fun a => (hphys a).2.2.2
  have hKt : ext.K_tax = KtaxF k := by
    rw [hexteq]; exact hr.v2.ext_stock.2.2.2.2
  refine ⟨hst, hext, hfree, hfit, ?_, ?_, hceq⟩
  · refine ⟨fun a => (hphys a).1, fun a => (hphys a).2.1, fun a => (hphys a).2.2.1,
      fun a => by rw [hceq a], fun a => by rw [hceq a]; exact ⟨rfl, rfl⟩, ⟨hanc, hc0⟩,
      fun i => ?_⟩
    have h1 := hext.bErr_le i
    rw [hKt, OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq, ← hr.v2.sv_eq] at h1
    have : Fm k / (200 * (k : ℝ)) * r.v2.full.sv i = Fm k * r.v2.full.sv i / (200 * k) := by ring
    linarith
  · intro a x y hxy
    rw [hceq a]
    exact hr.coarse a x y hxy

/-- **The complete hand-off of a failed packet test meets its guarantee**: within `(19/64)` of the
level budget, every outcome has the guarantee of the audit. Two facts that `PrelimV2Ready.Valid`
does not record enter as hypotheses: the zero-error refinement's `ZeroMErrHyp`, and that every
child reader is linked to its row (`hlink`, true by the construction of the children from the link
components). -/
theorem runMissHandOffComplete_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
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
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hreg : OracleDenseFineNeutral.RegimeR inp r)
    {pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground} {i : Fin k}
    {s : Fin r.v2.lay.S.numForeground} (hmiss : PkMiss.Valid V inp r pk i s)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (rch r.v2.st a i))
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (19 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runMissHandOffComplete rec blk inp r pk i s) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have h768 : (768 : ℝ) ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := one_le_A hinp
  unfold runMissHandOffComplete
  refine (SpecDep.of_spec (zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2 hz)).bind
    fun z m₀ ⟨hz0, hm₀⟩ => ?_
  have hm₀' : (m₀ : ℝ) ≤ 6 * k := by exact_mod_cast hm₀
  rcases z with out | ⟨st, ext⟩
  · refine .pure ⟨?_, hz0.1⟩
    push_cast; linarith
  have hZ := zOKF_of_post hr hz0
  have hloopI : ∀ a, LoopI K (st.layout a).child := fun a => by rw [hZ.child_eq a]; exact hcls a
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec hZ.st_valid
    (fun a => (hloopI a).1) (fun a => (hloopI a).2)).bind fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hr hZ.st_valid hZ.ext_valid hZ.same
    hZ.co 0 (fun _ => .pure (nilF inp)) hch).bind fun o m₂ ⟨hm₂, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast; linarith
  have hh : RunHyp C_w j₀ V inp blk r.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hZ.same, hZ.st_valid, hZ.ext_valid, hZ.free, hch,
      fun a => (ho a).1, fun a => (ho a).2.1,
      fun a => frag2_intactS hinp hdense hBmax hcontig hr hZ.st_valid hZ.same hZ.co hch a (ho a).1,
      fun a => (ho a).2.2, hZ.co, hBmax, hcontig⟩
  have hfh : FineHyp V inp r.v2 st := by
    refine ⟨hreg.1, fun i => Or.inr (hZ.fitB i), fun a i => ?_, ?_⟩
    · unfold rch
      rw [hZ.child_eq a]
      exact hlink a i
    · rcases hcharge with ⟨-, hpub⟩ | hsp
      · exact Or.inr (Or.inr hpub)
      · exact Or.inr (Or.inl hsp)
  refine (runProbeAndF5Fine_spec hCw hh hfh (missCbF_valid h768 hh hr hreg hmiss)).mono
    fun out m₃ ⟨hm₃, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end MissComplete

/-! ## Part 23: The neutral dense level modulo the passed packets

The neutral level runs the neutral stage with the strict test (`runDenseFineNeutralPay`, `31/64`).
A verified outcome is returned. A failed packet test goes to the complete hand-off of Part 22
(`19/64`). A passed packet test, and an outcome outside the neutral regime, go through the arm test,
the two layouts and the audit to a hand-off `H` (`readyStep`), which is the one input that stays
open: for passed packets it is the posted packet exit, and outside the neutral regime it is the
hand-off of the other regimes. The level meets `MasterPost` within the level budget
(`runNeutralLevelModPackets_spec`). -/

section LevelModPackets

open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid PayOutcome runDenseFineNeutralPay
  runDenseFineNeutralPay_spec)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete (readyStep afterReady ArmsClose armTest
  armTest_post armsClose_of_none leaves_pay_child ChildFactP ready_valid)
open LeanCubic.UpperBound.OracleDenseFineNeutralPosted (HandOffSpecB afterReady_specB)
open LeanCubic.UpperBound.OracleDenseCompCalExit (readyHandOff)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)

variable {n K k : ℕ}

/-- **The neutral dense level** with the complete hand-off of a failed packet test, and the hand-off
`H` of passed packets and of the other regimes. -/
noncomputable def runNeutralLevelModPackets {β : Type} [DecidableEq β]
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) →
      (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runDenseFineNeutralPay inp).bind fun o =>
    match o with
    | .done out => .pure out
    | .packets r pk => readyStep rec blk inp r (H (.packets r pk))
    | .miss r pk i s => runMissHandOffComplete rec blk inp r pk i s
    | .other r => readyStep rec blk inp r (H (.other r))

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- **The neutral dense level meets `MasterPost`** within the level budget, when the call satisfies
the class-size invariant and the charging route, the child runner meets `MasterPost` at level
`j + 1`, every failed packet test comes with the two facts of the refinement, and the hand-off `H`
of every passed packet test and every outcome outside the neutral regime whose arms pass meets
`HandOffSpecB (16/64)`. -/
theorem runNeutralLevelModPackets_spec (hCp : C_w_fine_prelim ≤ C_w) (hCf : C_w_f5_probe ≤ C_w)
    (hCw : 128 ^ 4 ≤ C_w) {β : Type} [DecidableEq β]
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
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hmissH : ∀ (r : FinePrelimReady n K k) (pk : OracleDenseFineNeutral.Packets k
        r.v2.lay.S.numForeground) (i : Fin k) (s : Fin r.v2.lay.S.numForeground),
      (PayOutcome.miss r pk i s).Valid C_w j₀ V inp blk →
      ZeroMErrHyp V inp r.v2 ∧
        ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (rch r.v2.st a i))
    (hH : ∀ o : PayOutcome n K k, o.Valid C_w j₀ V inp blk →
      (∀ (r : FinePrelimReady n K k) pk i s, o ≠ .miss r pk i s) → ∀ r, o.ready? = some r →
      ArmsClose r → ∀ steps, OracleDenseF1Complete.ChildrenOK C_w j₀ V inp blk r.v2.st steps →
        HandOffSpecB (16 / 64) C_w V inp blk (readyHandOff r 0 (H o steps)) steps) :
    SpecDep V (MasterPost C_w V inp blk) (runNeutralLevelModPackets H rec blk inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    OracleDenseLoop.C_w_le_levelWorkBudget hCw0 (OracleDenseLoop.le_K_of_cutoff hinp.K_cutoff)
      hdense
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hfit : (2 : ℝ) * 128 ^ 3 ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by nlinarith
  -- a passed packet test, or an outcome outside the neutral regime
  have hafter : ∀ (o : PayOutcome n K k), o.Valid C_w j₀ V inp blk → ChildFactP K o →
      (∀ (r : FinePrelimReady n K k) pk i s, o ≠ .miss r pk i s) →
      ∀ r, o.ready? = some r → ∀ m₁ : ℕ, (m₁ : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      SpecDep V (fun out q => MasterPost C_w V inp blk out (m₁ + q))
        (readyStep rec blk inp r (H o)) := by
    intro o ho hcf hnm r hro m₁ hm₁
    have hr := ready_valid ho hro
    unfold readyStep
    rcases hat : armTest inp r with _ | out
    · refine (afterReady_specB (b := 16 / 64) (by norm_num) hCf hCw rec hinp hdense blk hBb hb
        hcontig hrec hr (hcf r hro) (H o)
        (fun steps hch => hH o ho hnm r hro (armsClose_of_none hat) steps hch)).mono ?_
      rintro out q ⟨hq, h1, h2, h3⟩
      refine ⟨⟨?_, h1⟩, h2, h3⟩
      push_cast
      linarith
    · obtain ⟨h1, h2, h3⟩ := armTest_post (C_w := C_w) hinp hr blk hat
      refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
      simp only [add_zero]
      linarith
  unfold runNeutralLevelModPackets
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
  | packets r pk => exact hafter _ ho hcf (fun _ _ _ _ h => by cases h) r rfl m₁ hm₁
  | miss r pk i s =>
      obtain ⟨hr, hsite, hreg, hmiss⟩ := ho
      obtain ⟨hz, hlink⟩ := hmissH r pk i s ⟨hr, hsite, hreg, hmiss⟩
      refine (runMissHandOffComplete_spec hCf hinp hdense rec blk hBb hb hcontig hrec hr hreg hmiss
        hz (hcf r rfl) hlink hcharge).mono fun out q ⟨hq, h1, h2, h3⟩ => ⟨⟨?_, h1⟩, h2, h3⟩
      push_cast
      linarith
  | other r => exact hafter _ ho hcf (fun _ _ _ _ h => by cases h) r rfl m₁ hm₁

end LevelModPackets

end LeanCubic.UpperBound.OracleDenseFinePayExits
