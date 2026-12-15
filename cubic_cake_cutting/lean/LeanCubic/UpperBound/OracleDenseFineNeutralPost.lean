import LeanCubic.UpperBound.OracleDenseFineNeutralPass
import LeanCubic.UpperBound.OracleDenseFineRootTail

/-!
# Posting the packet thresholds, and the audit and the probe on the posted layouts

`OracleDenseFineNeutralPass` builds the branch of passed packets around two stages that it takes as
given (`PassStages`): posting the packet thresholds into the children's tables, and the stages after
the children. This module builds the posting stage and the first half of the stages after the
children, namely the lifts, the recut and the probe of Section F.5 on the posted layouts. The
restoration of Appendix G.3 on the awarded holdings stays a given stage (`PostRestore`).

## The idea

We want the children to run on the posted table `postT`, and the audit and the probe to compare the
call's scores with the children's tables on this table. The posted table differs from a layout's
physical table only through the pairs: the posted contributions `postC` replace the arms at their
sites. The arms sit at the same titles in both layouts, so this difference does not depend on the
layout, and we add it to the call's fixed scores (`postInp`). On this posted input, the physical
score of a layout's pieces and recut grants is exactly `postT` (`postInp_score`). So the records of
the preliminary stage, the lifts and the probe of `OracleDenseF5Probe` run unchanged on the posted
input, and their bounds are bounds on `postT`.

To pass from the posted table back to actual holdings, we award each front to its matched holder as
`OracleDenseFineNeutralPass` does, but we keep the packets of the pairs without a neutral back at the
depot, where their arms already sit (`awHoldNb`). Only the neutral packets that their holders leave
stay in the reserve with the remainder (`remSlotsNb`). Then the depot holds exactly what `postC`
posts there, so the awarded holdings follow `postT` itself. The matched holder receives at least her
posted value, and every row receives at most its posted value up to `k e_back c_i` at the backs
(`awNb_score_ge`, `awNb_score_le`). `UnfundedIn.Valid.probe` reads the same table, so one bound of
the probe serves both the unfunded exit and the awarded holdings.

## The protocol

1. *Posting* (`postStage`).
   * A row that values a face `Q_s` above `P_s` by more than `2 N^{-18000}` of the slot finds a
     discrepancy on one of the two faces, since the reference buyer values them equally
     (`faceDisc`). This test asks no query.
   * Each layout reads and cuts its record on the posted input (`postLayTree`), as the preliminary
     stage does, with the child's readings in the child's own readers.
   * The entry matching of the preliminary stage may now trail the posted cap. As in
     `OracleDenseSmallEPay.zeroMErrStage`, row `i` cuts the prefix of `W_a` worth this posted
     matched-entry error, the title that attains the posted cap loses its debit, and the matched
     title gets the prefix. If the child's reader values the prefix above `τ₀ / 2` of `W_a`, the
     prefix is a discrepancy, since row `i` values it at most the old compression error plus twice
     the posted shift.
2. *The audit and the probe* (`postAuditAndProbe`). We lift a discrepancy of either last child,
   recut both layouts, run the given restoration on each layout, and run the probe on the posted
   input.

## What the module proves

* *The awarded holdings* (Part 1). The awarded holdings, a held chart and the reserve partition the
  working slot (`awCoverNb`). The reserve has between `1` and `m + 1` slots, contains the remainder
  and is worth at least `c_i / 2` (`remSlotsNb_facts`). With the refunds of a held chart, the
  awarded shortfall exceeds the shortfall on `postT` by at most `2 k e_back` times the reserve
  (`awNb_short`).
* *The posted input* (Part 2). It is valid once its entrance keeps the tolerance (`postInp_valid`),
  and it reads the posted table (`postInp_score`, `postInp_effScore`).
* *The faces, the shift and the fit* (Part 3). A failed face test is a verified discrepancy
  (`faceDisc_sem`). Otherwise the posted shift is at most `k g σ_i(W) + c_i` with `g = 2 N^{-18000}`
  (`abs_postShift_le`). On a private title the shift is the same for every reader, so it moves only
  the title's parameter of the fit, and the fit of the posted input is no worse than the call's
  (`fitP_g_le`).
* *The posted records* (Part 4): `postLayTree_spec`, the child's table (`childA_crd`), and the
  parent table off the matched title with the fit error alone (`parent_table_off`).
* *Posting* (Part 5). The posted state and extension are valid (`pState_valid`). The state is a
  valid preliminary state of the call, with the pieces of the ready hand-off and the fit error alone
  as the compression error, and the extension is a valid audit extension of the posted input with a
  title free of debits in every row (`PostedExt.Valid`). `postStage_spec`: within `1/64` of the
  level budget for `C_w ≥ C_w_post`, the stage returns a verified discrepancy or the posted state.
  The posted children keep the loop invariant (`PostedExt.Valid.loopI`).
* *The covers* (Part 6). With the held chart parked at the depot, a stopped layout covers the
  working slot around `C_0`. With the held chart held, its pieces decompose the working slot outside
  the chart and `C_0` (`stopped_covers`).
* *The audit and the probe* (Part 7). `postAuditAndProbe_spec`: given the children's records and a
  restoration within `b` of the level budget, the stage returns, within `(2 b + 6/64)` of the budget,
  an outcome with the guarantee of the audit, or the data of the probe with
  `PostedProbeData.Valid`. These are the posted shortfall in the form of `UnfundedIn.Valid.probe`
  (`probe`), the awarded shortfall (`awarded`), the covers, the demands and their witnesses, and the
  failed restoration (`keepFails_bank`, `keepFails_rem`). `postAuditAndProbe_spec8` is the case
  `b = 1/64`, within `8/64`.

## Where this departs from the prompt

* *The posted table can be far from the physical one.* Nothing bounds a row's value of the face
  `P_s` (`OracleDenseFineNeutralPay`), so a front can post up to the value of `Q_s ⊔ I_s` above the
  row's physical score there. We test the faces first, and once they pass, the posted shift is
  small.
* *The posted entrance is a hypothesis* (`PostedEntrance`). The stages of `OracleDenseF5Probe` need a
  valid input, and the entrance shortfall of the posted input is the call's own up to the posted
  shift. The call's input records only the tolerance `τ₀`, with no room for the shift. An invariant
  that leaves this room in every entrance would give the hypothesis, but no module records one.
* *The children's entrance matchings are those of the preliminary stage* (`hzM`), as in
  `OracleDenseSmallEPay.ZeroMErrHyp.child_M`. `PrelimV2Ready.Valid` does not record this.
* *The title free of debits is the one that attains the posted cap*, not the matched title, which
  carries the prefix of the posted matched-entry error. `PostedExt.Valid.free` is what the probe
  needs.
* *The restoration on the awarded holdings is a given stage* (`PostRestore`). The probe needs only
  that the restoration failed on the posted table (`KeepFails` of the posted input), and we ask the
  stage for this.
* *The budget* is `(2 b + 6/64)`: `6/64` for the lifts, the recut and the probe, and `b` for each
  restoration.
* *The bank bound against the reserve* holds at twice the bank's coefficient (`keepFails_rem`),
  since the reserve `remSlotsNb` is worth at least half of `C_0`. The fields of
  `PostedProbeData.Valid` otherwise follow `MultiF5Hyp` of `OracleDenseFineNeutralRest`, which asks
  for this bound at the bank's coefficient itself, and for its witnesses in one retained component.

## What the module does not build

* The restoration of Appendix G.3 on the awarded holdings (`PostRestore`).
* The extended fragmentation invariant of the awarded holdings.
* The glue into `OracleDenseFineNeutralPass.runNeutralPacketsBranch`. `PassStages.post` forgets the
  posted extension, which the probe reads, so the branch must carry it along.
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralPost

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le qS ref_mval)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The awarded holdings with the packets of the pairs without a neutral back at the
depot -/

section AwardNb

open OracleDenseC2Prelim
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

variable (inp) in
/-- The packet of pair `s` sits at title `l`: at its front when its holder takes it, and at the
depot when the pair has no neutral back. -/
abbrev SiteNb (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) (l : Fin k) : Prop :=
  (Taken inp hk r pk M s ∧ frontR inp hk r s = l) ∨ (s ∉ nbR inp r ∧ depot₀ inp = l)

variable (inp) in
/-- The packet of pair `s` is placed: its holder takes it, or the pair has no neutral back. -/
abbrev PlacedNb (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) : Prop :=
  Taken inp hk r pk M s ∨ s ∉ nbR inp r

open Classical in
variable (inp) in
/-- The packets placed at title `l`. -/
noncomputable def pkNbAt (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) (l : Fin k) : List CakeSlot :=
  (Finset.univ.filter fun s => SiteNb inp hk r pk M s l).toList.map pk.I

open Classical in
variable (inp) in
/-- The neutral packets that their holders leave. -/
noncomputable def untakenNb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : List CakeSlot :=
  (Finset.univ.filter fun s => ¬ PlacedNb inp hk r pk M s).toList.map pk.I

variable (inp) in
/-- **The reserve of the awarded layout**: the neutral packets that their holders leave, and the
remainder. -/
noncomputable def remSlotsNb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : List CakeSlot :=
  untakenNb inp hk r pk M ++ [pk.rem]

variable (inp) in
/-- The fixed pieces of layout `X.dst` with the placed packets. -/
noncomputable def awBaseNb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (l : Fin k) : List CakeSlot :=
  calBase r X l ++ pkNbAt inp hk r pk M l

variable (inp) in
/-- **The awarded holdings**: the fixed pieces, the placed packets, and the arms with the pairs of
the taken packets flipped. -/
noncomputable def awHoldNb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k) :
    Fin k → List CakeSlot :=
  OracleLastStep2.ownedHold (awBaseNb inp hk r pk X M)
    (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
    (swapOwn r.v2.lay (flipE inp hk r pk M))

open Classical in
variable (inp) in
/-- **The awarded contribution of pair `s`** with its packet at the depot when the pair has no
neutral back. -/
noncomputable def awCNb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k)
    (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) : ℝ :=
  awC inp hk r pk M s a l + if s ∉ nbR inp r ∧ depot₀ inp = l then pk.vals a s else 0

/-! ### The site of a placed packet is unique -/

lemma siteNb_unique {hk : 1 ≤ k} {M : Fin k ≃ Fin k} {s : Fin r.v2.lay.S.numForeground}
    {l l' : Fin k} (h : SiteNb inp hk r pk M s l) (h' : SiteNb inp hk r pk M s l') : l = l' := by
  rcases h with ⟨⟨hs, -⟩, hl⟩ | ⟨hs, hl⟩ <;> rcases h' with ⟨⟨hs', -⟩, hl'⟩ | ⟨hs', hl'⟩
  · rw [← hl, ← hl']
  · exact absurd hs hs'
  · exact absurd hs' hs
  · rw [← hl, ← hl']

lemma placedNb_iff {hk : 1 ≤ k} {M : Fin k ≃ Fin k} (s : Fin r.v2.lay.S.numForeground) :
    PlacedNb inp hk r pk M s ↔ ∃ l, SiteNb inp hk r pk M s l := by
  constructor
  · rintro (h | h)
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  · rintro ⟨l, (⟨h, -⟩ | ⟨h, -⟩)⟩
    · exact Or.inl h
    · exact Or.inr h

lemma sls_pkNbAt (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (l : Fin k) :
    TK.slotListSet (pkNbAt inp hk r pk M l) =
      ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : SiteNb inp hk r pk M s l), (pk.I s).toSet := by
  classical
  ext z
  simp only [mem_sls, pkNbAt, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨T, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩
    exact ⟨pk.I s, ⟨s, hs, rfl⟩, hz⟩

lemma sls_untakenNb (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    TK.slotListSet (untakenNb inp hk r pk M) =
      ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : ¬ PlacedNb inp hk r pk M s), (pk.I s).toSet := by
  classical
  ext z
  simp only [mem_sls, untakenNb, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨T, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩
    exact ⟨pk.I s, ⟨s, hs, rfl⟩, hz⟩

/-- **The working slot outside the held slots and the reserve** is the working slot outside them
and `C_0`, and the placed packets. -/
lemma outside_remNb (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (M : Fin k ≃ Fin k) {H : Set ℝ} (hH : Disjoint H r.v2.lay.S.C0.toSet) :
    inp.W_slot.toSet \ (H ∪ TK.slotListSet (remSlotsNb inp hk r pk M)) =
      (inp.W_slot.toSet \ (H ∪ r.v2.lay.S.C0.toSet)) ∪
        ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : PlacedNb inp hk r pk M s), (pk.I s).toSet := by
  classical
  have hW : r.v2.lay.S.C0.toSet ⊆ inp.W_slot.toSet := C0_sub_W hr.v2
  unfold remSlotsNb
  rw [TK.slotListSet_append, TK.slotListSet_singleton, sls_untakenNb hk M]
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨hz, hnH, hnu, hnr⟩
    by_cases hc : z ∈ r.v2.lay.S.C0.toSet
    · right
      have hz' : z ∈ r.v2.lay.S.C0.toSet \ pk.rem.toSet := ⟨hc, hnr⟩
      rw [← iUnion_pk hpk] at hz'
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hz'
      refine ⟨s, ?_, hs⟩
      by_contra ht
      exact hnu s (not_or.mp ht) hs
    · exact Or.inl ⟨hz, hnH, hc⟩
  · rintro (⟨hz, hnH, hc⟩ | ⟨s, hs, hz⟩)
    · exact ⟨hz, hnH, fun s _ hzs => hc (pk_sub_C0 hpk s hzs), fun hzr => hc (rem_sub_C0 hpk hzr)⟩
    · have hzC := pk_sub_C0 hpk s hz
      refine ⟨hW hzC, fun hzH => Set.disjoint_left.mp hH hzH hzC, fun t ht hzt => ?_,
        fun hzr => Set.disjoint_left.mp (pk_rem_disj hpk s) hz hzr⟩
      have hne : s ≠ t := fun h => (not_or.mpr ht) (h ▸ hs)
      exact Set.disjoint_left.mp (pk_disj hpk hne) hz hzt

/-- **The decomposition of the working slot outside the held slots and the reserve** into the fixed
pieces with the placed packets, and the arms. -/
theorem awPiecesNb (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {X : CalExitIn n K k} {H : Set ℝ} (hH : Disjoint H r.v2.lay.S.C0.toSet)
    (hX : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ (H ∪ r.v2.lay.S.C0.toSet)) (calBase r X)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (M : Fin k ≃ Fin k) :
    OracleLastStep2.PiecesValid
      (inp.W_slot.toSet \ (H ∪ TK.slotListSet (remSlotsNb inp hk r pk M)))
      (awBaseNb inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
  classical
  rw [outside_remNb hr hpk hk M hH]
  refine piecesValid_add hX (fun l => pk_list_disj hpk _) (fun t₁ t₂ hne => ?_) (fun t => ?_) ?_ ?_
  · dsimp only
    rw [sls_pkNbAt hk M, sls_pkNbAt hk M, Set.disjoint_iUnion₂_left]
    intro s hs
    rw [Set.disjoint_iUnion₂_right]
    intro s' hs'
    refine pk_disj hpk fun h => hne ?_
    subst h
    exact siteNb_unique hs hs'
  · rw [sls_pkNbAt hk M]
    exact Set.iUnion₂_subset fun s hs =>
      Set.subset_iUnion₂ (s := fun s (_ : PlacedNb inp hk r pk M s) => (pk.I s).toSet) s
        ((placedNb_iff s).mpr ⟨t, hs⟩)
  · refine Set.disjoint_iUnion₂_right.mpr fun s _ => ?_
    exact Set.disjoint_sdiff_left.mono_right ((pk_sub_C0 hpk s).trans Set.subset_union_right)
  · ext z
    simp only [sls_pkNbAt hk M, Set.mem_iUnion]
    constructor
    · rintro ⟨t, s, hs, hz⟩
      exact ⟨s, (placedNb_iff s).mpr ⟨t, hs⟩, hz⟩
    · rintro ⟨s, hs, hz⟩
      obtain ⟨t, ht⟩ := (placedNb_iff s).mp hs
      exact ⟨t, s, ht, hz⟩

/-- The reserve is a list of disjoint slots inside `C_0`. -/
lemma remSlotsNb_pw (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    (remSlotsNb inp hk r pk M).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  classical
  unfold remSlotsNb untakenNb
  refine List.pairwise_append.mpr ⟨pk_list_disj hpk _, List.pairwise_singleton _ _,
    fun S hS T hT => ?_⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
  rw [List.mem_singleton.mp hT]
  exact pk_rem_disj hpk s

lemma remSlotsNb_sub (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    TK.slotListSet (remSlotsNb inp hk r pk M) ⊆ r.v2.lay.S.C0.toSet := by
  classical
  intro z hz
  obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
  unfold remSlotsNb untakenNb at hS
  rcases List.mem_append.mp hS with hS | hS
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
    exact pk_sub_C0 hpk s hzS
  · rw [List.mem_singleton.mp hS] at hzS
    exact rem_sub_C0 hpk hzS

/-- **The awarded holdings, the held slots `Hs` and the reserve partition the working slot**,
given the decomposition of the working slot outside `Hs` and `C_0`. -/
theorem awCoverNb (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {X : CalExitIn n K k} {Hs : List CakeSlot}
    (hHpw : Hs.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hHW : TK.slotListSet Hs ⊆ inp.W_slot.toSet)
    (hH : Disjoint (TK.slotListSet Hs) r.v2.lay.S.C0.toSet)
    (hX : OracleLastStep2.PiecesValid
      (inp.W_slot.toSet \ (TK.slotListSet Hs ∪ r.v2.lay.S.C0.toSet)) (calBase r X)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (M : Fin k ≃ Fin k) :
    SlotCover inp.W_slot (awHoldNb inp hk r pk X M) (Hs ++ remSlotsNb inp hk r pk M) := by
  have hP := awPiecesNb hr hpk hk hH hX M
  have hcov := OracleLastStep2.ownedHold_cover hP (swapOwn r.v2.lay (flipE inp hk r pk M))
  have hremC := remSlotsNb_sub hpk hk M
  have hsubW : TK.slotListSet (Hs ++ remSlotsNb inp hk r pk M) ⊆ inp.W_slot.toSet := by
    rw [TK.slotListSet_append]
    exact Set.union_subset hHW (hremC.trans (C0_sub_W hr.v2))
  have hpw : (Hs ++ remSlotsNb inp hk r pk M).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    refine List.pairwise_append.mpr ⟨hHpw, remSlotsNb_pw hpk hk M, fun S hS T hT => ?_⟩
    exact (hH.mono (mem_slotListSet hS) ((mem_slotListSet hT).trans hremC))
  refine ⟨OracleLastStep2.ownedHold_disj hP _, hpw, OracleLastStep2.ownedHold_cross hP _,
    fun t => ?_, ?_⟩
  · have hsub : TK.slotListSet (awHoldNb inp hk r pk X M t) ⊆
        inp.W_slot.toSet \ (TK.slotListSet Hs ∪ TK.slotListSet (remSlotsNb inp hk r pk M)) := by
      rw [← hcov]
      exact Set.subset_iUnion (fun t => TK.slotListSet (OracleLastStep2.ownedHold
        (awBaseNb inp hk r pk X M)
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
        (swapOwn r.v2.lay (flipE inp hk r pk M)) t)) t
    rw [TK.slotListSet_append]
    exact Set.disjoint_of_subset_left hsub Set.disjoint_sdiff_left
  · change (⋃ t, TK.slotListSet (OracleLastStep2.ownedHold (awBaseNb inp hk r pk X M)
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
        (swapOwn r.v2.lay (flipE inp hk r pk M)) t)) ∪
        TK.slotListSet (Hs ++ remSlotsNb inp hk r pk M) = inp.W_slot.toSet
    rw [hcov, TK.slotListSet_append]
    exact Set.sdiff_union_of_subset (by rw [← TK.slotListSet_append]; exact hsubW)

/-- **The reserve of the awarded layout**: at most `m + 1` slots, inside `C_0`, and every row
values it at least at the remainder, hence at least at half its reserve `c_a`. -/
theorem remSlotsNb_facts (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    1 ≤ (remSlotsNb inp hk r pk M).length ∧
      (remSlotsNb inp hk r pk M).length ≤ r.v2.lay.S.numForeground + 1 ∧
      TK.slotListSet (remSlotsNb inp hk r pk M) ⊆ r.v2.lay.S.C0.toSet ∧
      pk.rem ∈ remSlotsNb inp hk r pk M ∧
      ∀ a, inp.mval V a pk.rem.toSet ≤ listVal (V (inp.reader a)) (remSlotsNb inp hk r pk M) ∧
        cR r a ≤ 2 * listVal (V (inp.reader a)) (remSlotsNb inp hk r pk M) := by
  classical
  refine ⟨?_, ?_, remSlotsNb_sub hpk.toValid hk M, ?_, fun a => ?_⟩
  · unfold remSlotsNb; simp
  · unfold remSlotsNb untakenNb
    simp only [List.length_append, List.length_map, Finset.length_toList, List.length_singleton]
    have := Finset.card_le_univ (Finset.univ.filter fun s => ¬ PlacedNb inp hk r pk M s)
    rw [Fintype.card_fin] at this
    omega
  · unfold remSlotsNb; simp
  · have h1 : inp.mval V a pk.rem.toSet ≤
        listVal (V (inp.reader a)) (remSlotsNb inp hk r pk M) := by
      unfold remSlotsNb
      have e : listVal (V (inp.reader a)) (untakenNb inp hk r pk M ++ [pk.rem]) =
          listVal (V (inp.reader a)) (untakenNb inp hk r pk M) + inp.mval V a pk.rem.toSet := by
        simp [listVal, EnclosedLevelInput.mval]
      rw [e]
      have := listVal_nonneg (V (inp.reader a)) (untakenNb inp hk r pk M)
      linarith
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
    exact ⟨h1, by linarith⟩

/-! ### The awarded table follows the posted table `postT` -/

open Classical in
/-- The placed packets of title `l` are worth the packets whose site is `l`. -/
lemma mval_pkNbAt (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (a l : Fin k) :
    inp.mval V a (TK.slotListSet (pkNbAt inp hk r pk M l)) =
      ∑ s, if SiteNb inp hk r pk M s l then pk.vals a s else 0 := by
  classical
  have hd : OracleLastStep2.SlotsDisjoint (pkNbAt inp hk r pk M l) := pk_list_disj hpk _
  unfold EnclosedLevelInput.mval
  rw [TK.val_slotListSet_eq_sum _ _ hd]
  unfold pkNbAt
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · exact (hpk.vals a s).symm
  · rfl

open Classical in
lemma siteNb_split (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground)
    (x : ℝ) (l : Fin k) :
    (if SiteNb inp hk r pk M s l then x else 0) =
      (if Taken inp hk r pk M s ∧ frontR inp hk r s = l then x else 0) +
        (if s ∉ nbR inp r ∧ depot₀ inp = l then x else 0) := by
  classical
  by_cases h1 : Taken inp hk r pk M s ∧ frontR inp hk r s = l
  · have h2 : ¬ (s ∉ nbR inp r ∧ depot₀ inp = l) := fun h => h.1 h1.1.1
    rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : s ∉ nbR inp r ∧ depot₀ inp = l
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (fun h => h.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]

/-- **The awarded holdings are worth the fixed pieces plus the awarded contributions.** -/
theorem mval_awHoldNb (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) {X : CalExitIn n K k} {M : Fin k ≃ Fin k}
    {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBaseNb inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (a l : Fin k) :
    inp.mval V a (TK.slotListSet (awHoldNb inp hk r pk X M l)) =
      inp.mval V a (TK.slotListSet (calBase r X l)) + ∑ s, awCNb inp hk r pk M s a l := by
  classical
  have hd := hP.base_disj l
  unfold awBaseNb at hd
  unfold awHoldNb
  unfold EnclosedLevelInput.mval at *
  rw [OracleLastStep2.val_ownedHold hP]
  unfold awBaseNb
  rw [val_append_split _ hd]
  have htk := mval_pkNbAt (V := V) hpk hk M a l
  unfold EnclosedLevelInput.mval at htk
  rw [htk, add_assoc]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold awCNb
  rw [← awC_eq (pk := pk) hr hk hsite hreg M s a l, siteNb_split hk M s]
  have e : (∑ b : Fin 2, if swapOwn r.v2.lay (flipE inp hk r pk M) (s, b) = l then
      (V (inp.reader a)).val (TK.slotListSet [atom r.v2.lay.S (.arm (s, b).1 (s, b).2)]) else 0) =
      ∑ b : Fin 2, if swapOwn r.v2.lay (flipE inp hk r pk M) (s, b) = l then
        inp.mval V a (atom r.v2.lay.S (.arm s b)).toSet else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [TK.slotListSet_singleton]; rfl
    · rfl
  rw [e]
  ring

/-- The posted table of the fixed pieces of `X` is `postT` of its layout and pieces. -/
lemma postT_eq_calBase (hk : 1 ≤ k) (X : CalExitIn n K k) (a l : Fin k) :
    postT V inp hk r pk X.dst X.recut X.Xe a l =
      inp.A_mod a l + inp.mval V a (TK.slotListSet (calBase r X l)) +
        ∑ s, postC inp hk r pk s a l := rfl

/-- The awarded contribution of a pair with a neutral back is that of `OracleDenseFineNeutralPass`,
and that of a pair without one is its posted contribution. -/
lemma awCNb_eq (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    awCNb inp hk r pk M s a l =
      if s ∈ nbR inp r then awC inp hk r pk M s a l else postC inp hk r pk s a l := by
  classical
  unfold awCNb awC postC
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true, not_true_eq_false, false_and, ite_false, add_zero]
  · simp only [hs, ite_false, not_false_eq_true, true_and]
    split_ifs <;> ring

/-- Every row receives at most its posted value from a pair, up to `e_back c_a` at a back. -/
theorem awCNb_le_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    awCNb inp hk r pk M s a l ≤ postC inp hk r pk s a l + eBack k * cR r a := by
  classical
  have hc := cR_nonneg' hinp hr a
  have he := mul_nonneg (eBack_nonneg hk) hc
  rw [awCNb_eq hk M s a l]
  by_cases hs : s ∈ nbR inp r
  · rw [ite_eq_left hs]
    have h := aw_le_post (pk := pk) hinp hr hk M s hal
    have e : awPostC inp hk r pk s a l = postC inp hk r pk s a l := by
      unfold awPostC postC; simp only [hs, ite_true]
    linarith
  · rw [ite_eq_right hs]; linarith

/-- The matched holder receives at least her posted value from a pair. -/
theorem awCNb_ge_matched (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground)
    (h : Fin k) : postC inp hk r pk s h (M h) ≤ awCNb inp hk r pk M s h (M h) := by
  classical
  rw [awCNb_eq hk M s h (M h)]
  by_cases hs : s ∈ nbR inp r
  · rw [ite_eq_left hs]
    have h' := aw_ge_matched (inp := inp) (pk := pk) hk M s h
    have e : awPostC inp hk r pk s h (M h) = postC inp hk r pk s h (M h) := by
      unfold awPostC postC; simp only [hs, ite_true]
    linarith
  · rw [ite_eq_right hs]

/-- **Every row receives at most its posted value** `postT`, up to `k e_back c_a`. -/
theorem awNb_score_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) {X : CalExitIn n K k} {M : Fin k ≃ Fin k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBaseNb inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    inp.score V (awHoldNb inp hk r pk X M) a l ≤
      postT V inp hk r pk X.dst X.recut X.Xe a l + k * eBack k * cR r a := by
  have e1 : inp.score V (awHoldNb inp hk r pk X M) a l =
      inp.A_mod a l + inp.mval V a (TK.slotListSet (calBase r X l)) +
        ∑ s, awCNb inp hk r pk M s a l := by
    unfold EnclosedLevelInput.score
    rw [mval_awHoldNb hr hk hsite hreg hpk hP a l]; ring
  rw [e1, postT_eq_calBase]
  have hsum : ∑ s, awCNb inp hk r pk M s a l ≤
      ∑ s, (postC inp hk r pk s a l + eBack k * cR r a) :=
    Finset.sum_le_sum fun s _ => awCNb_le_post hinp hr hk M s hal
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have he : 0 ≤ eBack k * cR r a := mul_nonneg (eBack_nonneg hk) (cR_nonneg' hinp hr a)
  have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r a) ≤ k * eBack k * cR r a := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
  linarith

/-- **The matched holder receives at least her posted value** `postT`. -/
theorem awNb_score_ge (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) {X : CalExitIn n K k}
    {M : Fin k ≃ Fin k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBaseNb inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (h : Fin k) :
    postT V inp hk r pk X.dst X.recut X.Xe h (M h) ≤
      inp.score V (awHoldNb inp hk r pk X M) h (M h) := by
  have e1 : inp.score V (awHoldNb inp hk r pk X M) h (M h) =
      inp.A_mod h (M h) + inp.mval V h (TK.slotListSet (calBase r X (M h))) +
        ∑ s, awCNb inp hk r pk M s h (M h) := by
    unfold EnclosedLevelInput.score
    rw [mval_awHoldNb hr hk hsite hreg hpk hP h (M h)]; ring
  rw [e1, postT_eq_calBase]
  have hsum : ∑ s, postC inp hk r pk s h (M h) ≤ ∑ s, awCNb inp hk r pk M s h (M h) :=
    Finset.sum_le_sum fun s _ => awCNb_ge_matched hk M s h
  linarith

/-- **The awarded shortfall with a held chart**: on the awarded holdings with the refunds of a held
chart `E`, the matching's shortfall exceeds its shortfall on `postT` with the same refunds by at
most `2 k e_back` times the reserve `remSlotsNb`. -/
theorem awNb_short (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {X : CalExitIn n K k} {M : Fin k ≃ Fin k} {O : Set ℝ}
    (hP : OracleLastStep2.PiecesValid O (awBaseNb inp hk r pk X M)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (hM : inp.G.IsPerfectMatching M) (E : List (TK.WeightedSlot (Fin k))) (a : Fin k) :
    inp.G.rowShortfall
        (OracleDenseAuditF5.effScoreOf V inp (awHoldNb inp hk r pk X M) E) M a ≤
      inp.G.rowShortfall (fun a l => postT V inp hk r pk X.dst X.recut X.Xe a l +
          TK.wslotRefundVal (V (inp.reader a)) E l) M a +
        2 * (k * eBack k) * listVal (V (inp.reader a)) (remSlotsNb inp hk r pk M) := by
  have hrem := ((remSlotsNb_facts hinp hr hreg hpk hk M).2.2.2.2 a).2
  have hke : (0 : ℝ) ≤ k * eBack k := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
  have hc : (k : ℝ) * eBack k * cR r a ≤
      2 * (k * eBack k) * listVal (V (inp.reader a)) (remSlotsNb inp hk r pk M) := by nlinarith
  refine OracleDenseCompCalExit.rowShortfall_le_of hM fun l hl => ?_
  have h1 := awNb_score_le hinp hr hsite hreg hpk.toValid hk hP hl
  have h2 := awNb_score_ge hr hsite hreg hpk.toValid hk hP a
  have h3 := BipOpenGraph.sub_le_rowShortfall (fun a l => postT V inp hk r pk X.dst X.recut X.Xe a l +
    TK.wslotRefundVal (V (inp.reader a)) E l) M hl
  unfold OracleDenseAuditF5.effScoreOf
  linarith

end AwardNb

/-! ## Part 2: The posted input

The posted table differs from the physical table of a layout only through the pairs: the posted
contributions `postC` replace the arms that sit at their sites. The arms sit at the same titles in
both layouts, so this difference does not depend on the layout. We add it to the call's fixed
scores (`postInp`). On the posted input, the physical score of a layout's pieces and its recut
grants is the posted table `postT` (`postInp_score`). So every stage that compares the call's
scores with the children's tables runs unchanged on the posted input, and its bounds are bounds
on the posted table. -/

section PostInp

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- Row `i`'s reading of the arm `(s, b)`: `P_s` for the arm `pArm s`, and `Q_s` otherwise. -/
noncomputable def armRd (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground)
    (b : Fin 2) : ℝ :=
  if b = pArm r.v2.lay.S r.v2.fgRead s then vPR r i s else vQR r i s

/-- Row `i`'s reading of the arms at title `l`. -/
noncomputable def armsRd (r : FinePrelimReady n K k) (i l : Fin k) : ℝ :=
  ∑ s, ∑ b : Fin 2, if r.v2.lay.site s b = l then armRd r i s b else 0

variable (inp) in
/-- **The posted shift** of row `i` at title `l`: the posted contributions of the pairs minus the
arms at `l`. -/
noncomputable def postShift (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (i l : Fin k) : ℝ :=
  ∑ s, postC inp hk r pk s i l - armsRd r i l

variable (inp) in
/-- **The posted input**: the call with the posted shift added to its fixed scores. -/
noncomputable def postInp (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : EnclosedLevelInput n K k :=
  { inp with
    A_mod := fun i l => inp.A_mod i l + postShift inp hk r pk i l
    c0_bound := fun i => inp.c0_bound i + 2 * ∑ l, |postShift inp hk r pk i l| }

@[simp] lemma postInp_reader (hk : 1 ≤ k) (i : Fin k) :
    (postInp inp hk r pk).reader i = inp.reader i := rfl

@[simp] lemma postInp_mval (hk : 1 ≤ k) (i : Fin k) (S : Set ℝ) :
    (postInp inp hk r pk).mval V i S = inp.mval V i S := rfl

lemma postInp_A (hk : 1 ≤ k) (i l : Fin k) :
    (postInp inp hk r pk).A_mod i l = inp.A_mod i l + postShift inp hk r pk i l := rfl

variable (inp) in
/-- **The posted entrance**: the call's entrance matching keeps its tolerance on the posted
table. -/
def PostedEntrance (V : Fin n → CakeValuation) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : Prop :=
  ∀ a, inp.G.rowShortfall (postInp inp hk r pk).A_mod inp.M₀ a ≤
    tau_0_tol TK.T_trial k * inp.mval V a inp.W_slot.toSet

/-- **The posted input is valid** once its entrance keeps the tolerance. -/
theorem postInp_valid (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    (hent : PostedEntrance inp V hk r pk) : (postInp inp hk r pk).Valid j₀ V := by
  refine ⟨hinp.K_cutoff, hinp.K_lt, hinp.k_le, hinp.j₀_pos, hinp.j₀_le, hinp.j_le, hinp.dense,
    hinp.elementary, hinp.matching, hinp.rep_cls, hinp.ref_rep, hinp.vW_pos, hinp.vW_eq,
    hinp.mval_pos, fun a => ?_, fun a b hab => ?_, hent, hinp.root_identity, hinp.depot_private,
    hinp.audience⟩
  · have := hinp.c0_nonneg a
    have : 0 ≤ ∑ l, |postShift inp hk r pk a l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    show 0 ≤ inp.c0_bound a + 2 * ∑ l, |postShift inp hk r pk a l|
    linarith
  · show inp.A_mod a (inp.M₀ a) + postShift inp hk r pk a (inp.M₀ a) -
      (inp.A_mod a b + postShift inp hk r pk a b) ≤
        inp.c0_bound a + 2 * ∑ l, |postShift inp hk r pk a l|
    have h1 := hinp.c0_deficit a b hab
    have h2 : |postShift inp hk r pk a (inp.M₀ a)| ≤ ∑ l, |postShift inp hk r pk a l| :=
      Finset.single_le_sum (f := fun l => |postShift inp hk r pk a l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h3 : |postShift inp hk r pk a b| ≤ ∑ l, |postShift inp hk r pk a l| :=
      Finset.single_le_sum (f := fun l => |postShift inp hk r pk a l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h4 := le_abs_self (postShift inp hk r pk a (inp.M₀ a))
    have h5 := neg_abs_le (postShift inp hk r pk a b)
    linarith

/-- A preliminary state of the call is a preliminary state of the posted input. -/
theorem st_valid_postInp (hk : 1 ≤ k) {st : DensePrelimState n K k} (h : st.Valid j₀ V inp) :
    st.Valid j₀ V (postInp inp hk r pk) :=
  ⟨h.dense_level, h.child_j, h.child_frame, h.child_valid, h.child_reps, h.cover,
    h.slots_disjoint, h.other_whole, h.shell_placed, h.anchor_whole, h.bErr_nonneg,
    h.reserve_le_c0⟩

/-- A verified discrepancy of the posted input is a verified discrepancy of the call. -/
theorem auditPost_disc_of_post (hk : 1 ≤ k) {C_w : ℝ} {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {D : CakeSlot} {i₁ i₂ : Fin k}
    (h : OracleDenseF1Complete.AuditPost C_w V (postInp inp hk r pk) blk (.discrepancy D i₁ i₂)) :
    OracleDenseF1Complete.AuditPost C_w V inp blk (.discrepancy D i₁ i₂) :=
  ⟨h.1, h.2.1, fun acct kind h' => by cases h'⟩

/-! ### The posted input reads the posted table -/

lemma armRd_eq (hr : r.Valid j₀ V inp) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) (b : Fin 2) :
    armRd r i s b = inp.mval V i (atom r.v2.lay.S (.arm s b)).toSet := by
  unfold armRd
  split_ifs with hb
  · rw [hb, atom_pArm, vPR_eq hr]
  · rw [atom_qArm s hb, vQR_eq hr]

/-- The arms at title `l` are worth `armsRd`. -/
lemma listVal_arms (hr : r.Valid j₀ V inp) (i l : Fin k) :
    (((armsAt r.v2.lay l).map (atom r.v2.lay.S)).map fun S => (V (inp.reader i)).val S.toSet).sum =
      armsRd r i l := by
  classical
  have hp0 := arms_perm r.v2.lay (fun _ => false) l
  have hfl : armsAt (flipLay r.v2.lay fun _ => false) l = armsAt r.v2.lay l := by
    unfold armsAt armSite armSiteOf flipLay
    congr 1
  rw [hfl] at hp0
  have hp := hp0.map (fun x => (V (inp.reader i)).val (atom r.v2.lay.S x).toSet)
  have e0 : ((fun S : CakeSlot => (V (inp.reader i)).val S.toSet) ∘ atom r.v2.lay.S) =
      fun x => (V (inp.reader i)).val (atom r.v2.lay.S x).toSet := rfl
  rw [List.map_map, e0, ← hp.sum_eq, List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  unfold armsRd
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [swapOwn, Bool.false_eq_true, ite_false, Function.comp_apply]
  split_ifs
  · rw [armRd_eq hr]; rfl
  · rfl

/-- **The pieces of a title are worth its pieces without the arms plus the arms.** -/
lemma mval_placedL (hr : r.Valid j₀ V inp) (a : Fin 2) (cg : List CakeSlot) {l : Fin k}
    (hd : OracleLastStep2.SlotsDisjoint (placedL r.v2.lay a l ++ cg)) (i : Fin k) :
    inp.mval V i (TK.slotListSet (placedL r.v2.lay a l ++ cg)) =
      inp.mval V i (TK.slotListSet (placedNoArms r.v2.lay a l ++ cg)) + armsRd r i l := by
  classical
  have hperm : (placedL r.v2.lay a l ++ cg).Perm
      ((placedNoArms r.v2.lay a l ++ cg) ++ (armsAt r.v2.lay l).map (atom r.v2.lay.S)) := by
    refine ((placedL_perm r.v2.lay a l).append_right cg).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  have hd' : OracleLastStep2.SlotsDisjoint
      ((placedNoArms r.v2.lay a l ++ cg) ++ (armsAt r.v2.lay l).map (atom r.v2.lay.S)) :=
    hperm.pairwise hd (fun h => h.symm)
  unfold EnclosedLevelInput.mval
  rw [OracleDenseAuditG3.slotListSet_perm hperm, val_append_split _ hd',
    TK.val_slotListSet_eq_sum _ _ (List.pairwise_append.mp hd').2.1, listVal_arms hr]

/-- **On the posted input, a layout's pieces and its recut grants are worth the posted table.** -/
theorem postInp_score (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (a : Fin 2)
    (cg : Fin k → List CakeSlot) {l : Fin k}
    (hd : OracleLastStep2.SlotsDisjoint (placedL r.v2.lay a l ++ cg l)) (i : Fin k) :
    (postInp inp hk r pk).score V (fun l => placedL r.v2.lay a l ++ cg l) i l =
      postT V inp hk r pk a cg (fun _ => []) i l := by
  unfold EnclosedLevelInput.score postT
  rw [postInp_A, postInp_mval, mval_placedL hr a (cg l) hd i, List.append_nil]
  unfold postShift
  ring

/-- **The posted effective score of the intact grants** of a state with the pieces of `r`. -/
theorem postInp_effScore (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) {st : DensePrelimState n K k}
    (hsame : OracleDenseF5ProbeBridge.SamePhys r.v2 st) (a : Fin 2) (cg : Fin k → List CakeSlot)
    (hpw : ∀ l, OracleLastStep2.SlotsDisjoint ((st.layout a).placed l ++ cg l))
    (E : List (TK.WeightedSlot (Fin k))) (i l : Fin k) :
    OracleDenseAuditF5.effScoreOf V (postInp inp hk r pk)
        (OracleDenseF1Transfer.intactGrants st a cg) E i l =
      postT V inp hk r pk a cg (fun _ => []) i l + TK.wslotRefundVal (V (inp.reader i)) E l := by
  have hpl : ∀ l, (st.layout a).placed l = placedL r.v2.lay a l := fun l => by
    rw [hsame.placed a, hr.v2.placed_eq a l]
  have hd : OracleLastStep2.SlotsDisjoint (placedL r.v2.lay a l ++ cg l) := by
    rw [← hpl l]; exact hpw l
  have e : OracleDenseF1Transfer.intactGrants st a cg = fun l => placedL r.v2.lay a l ++ cg l := by
    funext l; unfold OracleDenseF1Transfer.intactGrants; rw [hpl l]
  unfold OracleDenseAuditF5.effScoreOf
  rw [e, postInp_score hr hk a cg hd i]
  rfl

end PostInp

/-! ## Part 3: The faces, the posted shift and the fit of the posted input

A row that values the face `Q_s` far above `P_s`, relative to the reference buyer who values them
equally, finds a free discrepancy on one of the two faces (`face_disc`). Otherwise the posted shift
of every title is at most `k g` of the slot plus the packets, which are worth at most `c_i`
(`abs_postShift_le`). The posted shift is a function of the row's reader and the title, so on a
private title it is the same for every reader and moves only the title's parameter of the fit.
So the fit of the posted input is no worse than that of the call (`fitP_g_le`). -/

section Faces

open OracleDenseC2Prelim
open OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- The gap of the face test, `2 N^{-c_disc}`. -/
noncomputable def faceGap (k : ℕ) : ℝ := 2 * ypow k 18000

lemma faceGap_nonneg (k : ℕ) : 0 ≤ faceGap k := by
  unfold faceGap ypow
  have : (0 : ℝ) ≤ (1000 * (k : ℝ))⁻¹ := by positivity
  positivity

/-- **The face test** passes: no row values `Q_s` more than `faceGap` of the slot above `P_s`. -/
def FacesOK (r : FinePrelimReady n K k) : Prop :=
  ∀ i s, vQR r i s - vPR r i s ≤ faceGap k * r.v2.full.sv i

/-- The normalized excess of a face over the reference buyer, from the readings. -/
noncomputable def faceDev (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (i : Fin k) (vi vref : ℝ) : ℝ :=
  vi / r.v2.full.sv i - vref / r.v2.full.sv inp.r_ref

open Classical in
/-- **The face discrepancy** of a row that fails the face test on pair `s`: the face with the larger
normalized excess over the reference buyer. -/
noncomputable def faceDisc (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) : EnclosedLevelOutcome k :=
  if |faceDev inp r i (vPR r i s) (vPR r inp.r_ref s)| ≤
      |faceDev inp r i (vQR r i s) (vQR r inp.r_ref s)|
  then .discrepancy (faceQ r s) i inp.r_ref
  else .discrepancy (faceP r s) i inp.r_ref

lemma faceP_sub (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) :
    (faceP r s).toSet ⊆ inp.W_slot.toSet := by
  rw [← atom_pArm]
  exact atom_sub hr.v2.stock_valid _

lemma faceQ_sub (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) :
    (faceQ r s).toSet ⊆ inp.W_slot.toSet := by
  have hb : (pArm r.v2.lay.S r.v2.fgRead s).rev ≠ pArm r.v2.lay.S r.v2.fgRead s := rev_ne _
  rw [← atom_qArm s hb]
  exact atom_sub hr.v2.stock_valid _

/-- The reference buyer values the two faces equally. -/
lemma vPR_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) :
    vPR r inp.r_ref s = vQR r inp.r_ref s := by
  have h := fg_ref hinp hr s
  unfold vPR vQR
  split_ifs <;> simp [h]

/-- **A failed face test is a verified discrepancy.** -/
theorem faceDisc_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {i : Fin k}
    {s : Fin r.v2.lay.S.numForeground} (hbad : faceGap k * r.v2.full.sv i < vQR r i s - vPR r i s) :
    (faceDisc inp r i s).Sem C_w V inp := by
  have hsv := hr.v2.sv_eq
  have hwi := hinp.mval_pos i
  have hwr := hinp.mval_pos inp.r_ref
  set wi := inp.mval V i inp.W_slot.toSet
  set wr := inp.mval V inp.r_ref inp.W_slot.toSet
  have hP : ∀ j, vPR r j s = inp.mval V j (faceP r s).toSet := fun j => vPR_eq hr j s
  have hQ : ∀ j, vQR r j s = inp.mval V j (faceQ r s).toSet := fun j => vQR_eq hr j s
  have href := vPR_ref hinp hr s
  set dP := faceDev inp r i (vPR r i s) (vPR r inp.r_ref s) with hdP
  set dQ := faceDev inp r i (vQR r i s) (vQR r inp.r_ref s) with hdQ
  have hdiff : dQ - dP = (vQR r i s - vPR r i s) / wi := by
    rw [hdP, hdQ]; unfold faceDev; rw [hsv i, href]; ring
  have hbig : faceGap k < dQ - dP := by
    rw [hdiff, lt_div_iff₀ hwi]; rw [hsv i] at hbad; linarith
  have hsum : faceGap k < |dP| + |dQ| := by
    have h1 := le_abs_self dQ
    have h2 := neg_abs_le dP
    linarith
  have hD : ∀ S : CakeSlot, S.toSet ⊆ inp.W_slot.toSet →
      ∀ d : ℝ, d = inp.mval V i S.toSet / wi - inp.mval V inp.r_ref S.toSet / wr →
      ypow k 18000 ≤ |d| →
      (EnclosedLevelOutcome.discrepancy S i inp.r_ref : EnclosedLevelOutcome k).Sem C_w V inp := by
    intro S hS d hd hge
    refine ⟨hS, ?_⟩
    rw [OracleDenseAuditF5.disc_eq, ← hd]
    exact hge
  unfold faceDisc
  split_ifs with hle
  · refine hD (faceQ r s) (faceQ_sub hr s) dQ ?_ ?_
    · rw [hdQ]; unfold faceDev; rw [hsv i, hsv inp.r_ref, hQ i, hQ inp.r_ref]
    · unfold faceGap at hsum; linarith
  · refine hD (faceP r s) (faceP_sub hr s) dP ?_ ?_
    · rw [hdP]; unfold faceDev; rw [hsv i, hsv inp.r_ref, hP i, hP inp.r_ref]
    · unfold faceGap at hsum; push Not at hle; linarith

/-! ### The posted shift -/

open Classical in
/-- **The posted shift of one pair**: the posted front value minus `P_s` at its front and the posted
back value minus `Q_s` at its back for a neutral pair, and the packet at the depot otherwise. -/
noncomputable def shiftC (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    ℝ :=
  if s ∈ nbR inp r then
    (if frontR inp hk r s = l then postFront (vPR r a s) (vQR r a s) (pk.vals a s) - vPR r a s
      else 0) +
    (if backR inp r s = l then postBack (vPR r a s) (vQR r a s) - vQR r a s else 0)
  else if depot₀ inp = l then pk.vals a s else 0

/-- The posted shift is the sum of the shifts of the pairs. -/
lemma postShift_eq (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (a l : Fin k) :
    postShift inp hk r pk a l = ∑ s, shiftC (inp := inp) hk r pk s a l := by
  classical
  unfold postShift armsRd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  set p := pArm r.v2.lay.S r.v2.fgRead s with hp
  rw [sum_fin2 p]
  have hP : armRd r a s p = vPR r a s := by unfold armRd; rw [ite_eq_left rfl]
  have hQ : armRd r a s p.rev = vQR r a s := by unfold armRd; rw [ite_eq_right (rev_ne p)]
  rw [hP, hQ]
  unfold shiftC postC
  by_cases hs : s ∈ nbR inp r
  · have hsP : r.v2.lay.site s p = frontR inp hk r s := site_P hk hsite hreg hs
    have hsQ := site_Q hk hsite hreg hs (rev_ne p)
    simp only [hs, ite_true, hsP, hsQ]
    split_ifs <;> ring
  · have h0 := site_park hk hsite hreg hs p
    have h1 := site_park hk hsite hreg hs p.rev
    simp only [hs, ite_false, h0, h1]
    split_ifs <;> ring

/-- **The shift of a pair** is at most the excess of `Q_s` over `P_s` plus the packet. -/
lemma abs_shiftC_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hpk : PkCut.Valid V inp r pk) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    |shiftC (inp := inp) hk r pk s a l| ≤ max 0 (vQR r a s - vPR r a s) + pk.vals a s := by
  classical
  have hv := vals_nonneg hpk a s
  have hm := le_max_left 0 (vQR r a s - vPR r a s)
  have hm' := le_max_right 0 (vQR r a s - vPR r a s)
  unfold shiftC
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true]
    have hne := frontR_ne_backR hinp hr hk s
    have hF : 0 ≤ postFront (vPR r a s) (vQR r a s) (pk.vals a s) - vPR r a s ∧
        postFront (vPR r a s) (vQR r a s) (pk.vals a s) - vPR r a s ≤
          max 0 (vQR r a s - vPR r a s) + pk.vals a s := by
      unfold postFront
      constructor
      · linarith [le_max_left (vPR r a s) (vQR r a s + pk.vals a s)]
      · rcases le_total (vPR r a s) (vQR r a s + pk.vals a s) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
    have hB : postBack (vPR r a s) (vQR r a s) - vQR r a s ≤ 0 ∧
        -(max 0 (vQR r a s - vPR r a s)) ≤ postBack (vPR r a s) (vQR r a s) - vQR r a s := by
      unfold postBack
      constructor
      · linarith [min_le_right (vPR r a s) (vQR r a s)]
      · rcases le_total (vPR r a s) (vQR r a s) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
    by_cases hf : frontR inp hk r s = l
    · have hb : ¬ backR inp r s = l := fun hb => hne (hf.trans hb.symm)
      rw [ite_eq_left hf, ite_eq_right hb, add_zero, abs_of_nonneg hF.1]
      exact hF.2
    · rw [ite_eq_right hf, zero_add]
      split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_zero]; linarith
  · simp only [hs, ite_false]
    split_ifs
    · rw [abs_of_nonneg hv]; linarith
    · rw [abs_zero]; linarith

/-- The packets are worth at most the reserve. -/
lemma sum_vals_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk)
    (a : Fin k) : ∑ s, pk.vals a s ≤ cR r a := by
  classical
  have hd : OracleLastStep2.SlotsDisjoint ((Finset.univ : Finset (Fin r.v2.lay.S.numForeground)).toList.map pk.I) :=
    pk_list_disj hpk _
  have h1 : ∑ s, pk.vals a s = inp.mval V a (TK.slotListSet
      ((Finset.univ : Finset (Fin r.v2.lay.S.numForeground)).toList.map pk.I)) := by
    unfold EnclosedLevelInput.mval
    rw [TK.val_slotListSet_eq_sum _ _ hd, List.map_map, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun s _ => hpk.vals a s
  have h2 : TK.slotListSet ((Finset.univ : Finset (Fin r.v2.lay.S.numForeground)).toList.map pk.I) ⊆
      r.v2.lay.S.C0.toSet := by
    intro z hz
    obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
    exact pk_sub_C0 hpk s hzS
  rw [h1, cR_eq hinp hr]
  exact (V _).val_mono h2

/-- **The posted shift is small once the faces pass**: at most `k g` of the slot plus the
reserve. -/
theorem abs_postShift_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (a l : Fin k) :
    |postShift inp hk r pk a l| ≤ k * faceGap k * r.v2.full.sv a + cR r a := by
  rw [postShift_eq hk hsite hreg a l]
  have hsv : 0 ≤ r.v2.full.sv a := by rw [hr.v2.sv_eq]; exact (hinp.mval_pos a).le
  have hg := faceGap_nonneg k
  have h1 : |∑ s, shiftC (inp := inp) hk r pk s a l| ≤
      ∑ s, (faceGap k * r.v2.full.sv a + pk.vals a s) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (abs_shiftC_le hinp hr hk hpk s a l).trans ?_
    have := hF a s
    have : max 0 (vQR r a s - vPR r a s) ≤ faceGap k * r.v2.full.sv a :=
      max_le (mul_nonneg hg hsv) this
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have h2 : (r.v2.lay.S.numForeground : ℝ) * (faceGap k * r.v2.full.sv a) ≤
      k * faceGap k * r.v2.full.sv a := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm (mul_nonneg hg hsv)
  have h3 := sum_vals_le hinp hr hpk a
  linarith

/-- **The posted shift depends on the row only through its reader.** -/
lemma postShift_cls (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    {a a' : Fin k} (h : inp.cls a = inp.cls a') (l : Fin k) :
    postShift inp hk r pk a l = postShift inp hk r pk a' l := by
  have hrd := OracleDenseStockPrelim.reader_eq_of_cls (inp := inp) h
  have hP : vPR r a = vPR r a' := funext fun s => by
    rw [vPR_eq hr, vPR_eq hr]; unfold EnclosedLevelInput.mval; rw [hrd]
  have hQ : vQR r a = vQR r a' := funext fun s => by
    rw [vQR_eq hr, vQR_eq hr]; unfold EnclosedLevelInput.mval; rw [hrd]
  have hI : pk.vals a = pk.vals a' := funext fun s => by
    rw [hpk.vals, hpk.vals]; unfold EnclosedLevelInput.mval; rw [hrd]
  rw [postShift_eq hk hsite hreg, postShift_eq hk hsite hreg]
  unfold shiftC
  rw [hP, hQ, hI]

end Faces

/-! ### The fit of the posted input -/

section FitP

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The fit of the posted input is no worse than the call's.** On a heavy private incidence the
posted shift is that of the title's matched reader, so shifting the title parameters of the
call's fit by it fits the posted table with the same error. -/
theorem fitP_g_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (c : Fin inp.numCls) :
    (fitC (postInp inp hk r pk) r.v2.full.sv c).g ≤ (fitC inp r.v2.full.sv c).g := by
  classical
  set F := fitC inp r.v2.full.sv c
  set FP := fitC (postInp inp hk r pk) r.v2.full.sv c
  set κ : Fin k → ℝ := fun l =>
    postShift inp hk r pk (titleRow inp l) l / r.v2.full.sv (titleRow inp l) with hκ
  have hmin := FP.is_min F.S F.S_subset F.S_weight_le F.u (fun l => F.p l + κ l)
  refine hmin.trans (le_of_eq ?_)
  show fitMaxError (inp.G.heavyPrivateEdges (clsSet inp c) (dLev inp) \ F.S)
      (normTable (postInp inp hk r pk) r.v2.full.sv) F.u (fun l => F.p l + κ l) =
    fitMaxError (inp.G.heavyPrivateEdges (clsSet inp c) (dLev inp) \ F.S)
      (normTable inp r.v2.full.sv) F.u F.p
  unfold fitMaxError
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun e he => ?_
    obtain ⟨heE, -⟩ := Finset.mem_sdiff.mp he
    rw [BipOpenGraph.mem_heavyPrivateEdges] at heE
    obtain ⟨-, hH, hpriv, -⟩ := heE
    have hc : inp.cls (titleRow inp e.2) = inp.cls e.1 := by
      have h1 := hpriv (BipOpenGraph.mem_readers.mpr (titleRow_edge hinp e.2))
      have h2 := hH
      simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.trans h2.symm
    have hsh := postShift_cls hr hk hsite hreg hpk hc e.2
    have hsv : r.v2.full.sv (titleRow inp e.2) = r.v2.full.sv e.1 := by
      rw [hr.v2.sv_eq, hr.v2.sv_eq]
      unfold EnclosedLevelInput.mval
      rw [reader_eq_of_cls hc]
    have hpos : 0 < r.v2.full.sv e.1 := by rw [hr.v2.sv_eq]; exact hinp.mval_pos _
    congr 1
    show (inp.A_mod e.1 e.2 + postShift inp hk r pk e.1 e.2) / r.v2.full.sv e.1 - F.u e.1 -
        (F.p e.2 + κ e.2) = inp.A_mod e.1 e.2 / r.v2.full.sv e.1 - F.u e.1 - F.p e.2
    rw [hκ]
    dsimp only
    rw [hsh, hsv]
    field_simp
    ring
  · rfl

lemma fitP_b_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (c : Fin inp.numCls) :
    (fitC (postInp inp hk r pk) r.v2.full.sv c).b ≤ (fitC inp r.v2.full.sv c).b := by
  unfold OptimalPrivateFit.b
  linarith [fitP_g_le hinp hr hk hsite hreg hpk c]

end FitP

/-! ## Part 4: The posted layout records

Posting reads and cuts each layout as the preliminary stage does (`OracleDenseStockPrelim`), but on
the posted input, so its caps, deficits and debit intervals follow the posted table. The child's
readings are taken in the child's own readers (`postLayTree`), whose classes are coarser than the
call's. So the record satisfies `LayRec.Valid` once its child readings are replaced by those of the
preliminary stage's readers (`fakeR`), which the debit intervals do not read, and the child's table
is minus the child readers' value of the debit intervals (`childA_crd`). -/

section PostLay

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ}

/-- **The posted layout record**: `OracleDenseStockPrelim.layoutTree` with the child's readings in
the readers `crd`. -/
noncomputable def postLayTree (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
    (W : CakeSlot) (placedOf : Fin k → List CakeSlot) (crd : Fin k → Fin n) :
    RWTree n (LayRec k) :=
  (readGrid inp.reader placedOf (auditPairs inp)).bind fun PV =>
  (readRows inp.reader (fun _ => W)).bind fun wA =>
  (cutGrid inp.reader W
      (fun i => slotRem (wA i) (LayRec.α inp sv (preRec PV wA W) i)) (List.finRange k)).bind
    fun Pr =>
  (cutGrid (fun l => inp.reader (titleRow inp l)) W
      (fun l => slotRem (wA (titleRow inp l)) (LayRec.β inp sv (preRec PV wA W) l))
      (List.finRange k)).bind fun Ps =>
  (cutGrid (fun p => inp.reader p.1) W (LayRec.tEx inp (preRec PV wA W))
      (exactList inp sv M)).bind fun Pe =>
  (readRows crd (fun _ => W)).bind fun cW =>
  (readRows crd Pr).bind fun cPr =>
  (readKeys (fun l => crd (titleRow inp l)) Ps (List.finRange k)).bind fun cPs =>
  (readKeys (fun p => crd p.1) Pe (exactList inp sv M)).map fun cPe =>
  ⟨PV, wA, Pr, Ps, Pe, cW, cPr, cPs, cPe⟩

/-- The child readings of a record, in the readers `crd`. -/
structure CrdOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (M : Fin k ≃ Fin k) (W : CakeSlot) (crd : Fin k → Fin n) (R : LayRec k) : Prop where
  cW_eq : ∀ i, R.cW i = (V (crd i)).val W.toSet
  cPr_eq : ∀ i, R.cPr i = (V (crd i)).val (R.Pr i).toSet
  cPs_eq : ∀ l, R.cPs l = (V (crd (titleRow inp l))).val (R.Ps l).toSet
  cPe_eq : ∀ p ∈ exactList inp sv M, R.cPe p = (V (crd p.1)).val (R.Pe p).toSet

/-- The record with the child readings of the preliminary stage's readers. -/
noncomputable def fakeR (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (W : CakeSlot)
    (R : LayRec k) : LayRec k :=
  { R with
    cW := fun i => (V (cRd inp i)).val W.toSet
    cPr := fun i => (V (cRd inp i)).val (R.Pr i).toSet
    cPs := fun l => (V (cRd inp (titleRow inp l))).val (R.Ps l).toSet
    cPe := fun p => (V (cRd inp p.1)).val (R.Pe p).toSet }

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

@[simp] lemma debits_fakeR (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) (W : CakeSlot) (R : LayRec k)
    (i l : Fin k) :
    LayRec.debits inp sv M W (fakeR V inp W R) i l = LayRec.debits inp sv M W R i l := rfl

@[simp] lemma cap_fakeR (W : CakeSlot) (R : LayRec k) (i : Fin k) :
    LayRec.cap inp (fakeR V inp W R) i = LayRec.cap inp R i := rfl

@[simp] lemma sc_fakeR (W : CakeSlot) (R : LayRec k) (i l : Fin k) :
    LayRec.sc inp (fakeR V inp W R) i l = LayRec.sc inp R i l := rfl

@[simp] lemma mErr_fakeR (M : Fin k ≃ Fin k) (W : CakeSlot) (R : LayRec k) (i : Fin k) :
    LayRec.mErr inp M (fakeR V inp W R) i = LayRec.mErr inp M R i := rfl

/-- **The posted layout record is exact.** -/
theorem postLayTree_spec (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
    (W : CakeSlot) (placedOf : Fin k → List CakeSlot) (crd : Fin k → Fin n)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) :
    RWTree.Spec V (fun R => LayRec.Valid inp V sv M W placedOf (fakeR V inp W R) ∧
        CrdOK V inp sv M W crd R)
      (layoutBudget inp sv M placedOf) (postLayTree inp sv M W placedOf crd) := by
  unfold postLayTree layoutBudget
  refine (readGrid_spec V inp.reader placedOf (auditPairs inp)).bind fun PV hPV => ?_
  refine (readRows_spec V inp.reader (fun _ => W)).bind fun wA hwA => ?_
  have hwpos : ∀ i, 0 < wA i := fun i => by rw [hwA i]; exact hW i
  have hPrS := cutGrid_spec V inp.reader W
    (fun i => slotRem (wA i) (LayRec.α inp sv (preRec PV wA W) i)) (List.finRange k) fun i _ =>
      ⟨slotRem_nonneg (hwpos i) _, by rw [← hwA i]; exact (slotRem_lt (hwpos i) _).le⟩
  rw [List.length_finRange] at hPrS
  refine hPrS.bind fun Pr ⟨hPr, hPrv⟩ => ?_
  have hPsS := cutGrid_spec V (fun l => inp.reader (titleRow inp l)) W
    (fun l => slotRem (wA (titleRow inp l)) (LayRec.β inp sv (preRec PV wA W) l))
    (List.finRange k) fun l _ =>
      ⟨slotRem_nonneg (hwpos _) _, by rw [← hwA _]; exact (slotRem_lt (hwpos _) _).le⟩
  rw [List.length_finRange] at hPsS
  refine hPsS.bind fun Ps ⟨hPs, hPsv⟩ => ?_
  have hPeS := cutGrid_spec V (fun p => inp.reader p.1) W (LayRec.tEx inp (preRec PV wA W))
    (exactList inp sv M) fun p hp => by
      have hp' := (mem_exactList inp).mp hp
      have hb := LayRec.tEx_bounds inp (preRec PV wA W) hp'.1 (hwpos p.1)
      exact ⟨hb.1, by rw [← hwA p.1]; exact hb.2.1.le⟩
  refine hPeS.bind fun Pe ⟨hPe, hPev⟩ => ?_
  refine (readRows_spec V crd (fun _ => W)).bind fun cW hcW => ?_
  refine (readRows_spec V crd Pr).bind fun cPr hcPr => ?_
  have hcPsS := readKeys_spec V (fun l => crd (titleRow inp l)) Ps (List.finRange k)
  rw [List.length_finRange] at hcPsS
  refine hcPsS.bind fun cPs hcPs => ?_
  refine (readKeys_spec V (fun p => crd p.1) Pe (exactList inp sv M)).map
    fun cPe hcPe => ?_
  refine ⟨?_, ⟨hcW, hcPr, fun l => hcPs l (List.mem_finRange l), hcPe⟩⟩
  exact
    { PV_eq := fun l r' hr' => hPV (r', l) ((mem_auditPairs inp).mpr hr')
      wA_eq := hwA
      Pr_pre := hPr
      Pr_val := fun i => hPrv i (List.mem_finRange i)
      Ps_pre := hPs
      Ps_val := fun l => hPsv l (List.mem_finRange l)
      Pe_pre := hPe
      Pe_val := hPev
      cW_eq := fun _ => rfl
      cPr_eq := fun _ => rfl
      cPs_eq := fun _ => rfl
      cPe_eq := fun _ _ => rfl }

/-- **The child's table of a posted record** is minus the child readers' value of its debit
intervals, when the child readers are constant on the call's classes. -/
theorem childA_crd (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ} {M : Fin k ≃ Fin k} {W : CakeSlot}
    {placedOf : Fin k → List CakeSlot} {crd : Fin k → Fin n} {R : LayRec k}
    (hR : LayRec.Valid inp V sv M W placedOf (fakeR V inp W R)) (hC : CrdOK V inp sv M W crd R)
    (hco : ∀ x y, inp.cls x = inp.cls y → crd x = crd y)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    LayRec.childA inp sv M R i l = -listVal (V (crd i)) (LayRec.debits inp sv M W R i l) := by
  classical
  unfold LayRec.childA LayRec.debits
  split_ifs with h1 h2 h3 h4
  · simp
  · simp
  · rw [listVal_replicate, hC.cW_eq]; push_cast; ring
  · have h3' : 0 < LayRec.dFit inp sv (fakeR V inp W R) i l := lt_of_not_ge h3
    have h4' : LayRec.dFit inp sv (fakeR V inp W R) i l < 4 * (fakeR V inp W R).wA i :=
      lt_of_not_ge h4
    have e : listVal (V (crd i)) (wsp W (R.Pr i) (R.Ps l)
        (slotQuot (R.wA i) (LayRec.α inp sv R i)) (slotQuot (R.wA i) (LayRec.β inp sv R l))) =
        (((slotQuot (R.wA i) (LayRec.α inp sv R i) - slotQuot (R.wA i) (LayRec.β inp sv R l) :
          ℤ) : ℝ)) * (V (crd i)).val W.toSet + (V (crd i)).val (R.Pr i).toSet -
          (V (crd i)).val (R.Ps l).toSet :=
      LayRec.listVal_fitted hinp hR hW h2 h3' h4' (V (crd i))
    rw [e, hC.cW_eq, hC.cPr_eq, hC.cPs_eq, hco _ _ (cls_titleRow_of_fitted hinp h2)]
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨?_, ?_, h2⟩
      · by_contra hn; exact h1 (Or.inl hn)
      · intro hn; exact h1 (Or.inr hn)
    rw [listVal_exactPieces, hC.cW_eq, hC.cPe_eq _ hex]

/-- **The parent table off the matched title**, with the fit error alone. -/
theorem parent_table_off (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ} {M : Fin k ≃ Fin k}
    {W : CakeSlot} {placedOf : Fin k → List CakeSlot} {R : LayRec k}
    (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {i : Fin k} {b : ℝ}
    (hb1 : (fitC inp sv (inp.cls i)).b * sv i ≤ b) (hb0 : 0 ≤ b)
    {l : Fin k} (hil : (i, l) ∈ inp.G.edges) (hlM : l ≠ M i) :
    LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) ≤
        LayRec.cap inp R i ∧
      (listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) <
          4 * (V (inp.reader i)).val W.toSet →
        LayRec.cap inp R i - b ≤
          LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l)) := by
  classical
  -- the matched-entry error only enters at the matched title
  have h := LayRec.parent_table (b := max b (LayRec.mErr inp M R i)) hinp hR hW hsv
    (hb1.trans (le_max_left _ _)) (le_max_right _ _) (hb0.trans (le_max_left _ _)) hil
  refine ⟨h.1, fun hlt => ?_⟩
  have hle := LayRec.sc_le_cap inp R hil
  have hw := LayRec.wA_pos hR hW i
  rw [← hR.wA_eq] at hlt
  unfold LayRec.debits at hlt ⊢
  split_ifs at hlt ⊢ with h1 h2 h3 h4
  · rcases h1 with h1 | h1
    · exact absurd hil h1
    · exact absurd h1 hlM
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_bounds hinp R hsv h2
    simp only [listVal_nil, add_zero]
    linarith
  · rw [listVal_replicate, hR.wA_eq] at hlt; push_cast at hlt; linarith
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_bounds hinp R hsv h2
    rw [LayRec.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
    linarith
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨hil, ?_, h2⟩
      intro hn; exact h1 (Or.inr hn)
    obtain ⟨-, -, hsum, -⟩ := LayRec.tEx_bounds inp R hil hw
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum] at hlt ⊢
    have hD : LayRec.sc inp R i l + LayRec.dEx inp R i l = LayRec.cap inp R i := by
      unfold LayRec.dEx; ring
    have : min (LayRec.dEx inp R i l) (4 * R.wA i) = LayRec.dEx inp R i l := by
      rcases le_total (LayRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith

end PostLay

/-! ## Part 5: Posting into the children

Each layout reads and cuts its posted record (`postLayTree` on the posted input). The matched title
of row `i` may now trail the posted cap. As in `OracleDenseSmallEPay.zeroMErrStage`, row `i` cuts
the prefix of `W_a` worth this matched-entry error, the title that attains the posted cap loses
its debit, and the matched title gets the prefix (`pDebits`, `pChildA`). The child's matched entry
is minus its reader's value of the prefix, which its entrance tolerance absorbs unless the child's
reader values the prefix above `τ₀ / 2` of `W_a`. Then the prefix separates row `i` from the child's
representative, since row `i` values it at most the old compression error plus twice the posted
shift (`pMT_le`), a free discrepancy. So the compression error of the posted state is the fit
error alone. -/

section PostState

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def ypow_add' ypow_anti
  ypow_succ_le ypow_le_one readSlotIn readSlotIn_spec prefix_val)

variable {n K k : ℕ}

/-- The working slot of layout `a`. -/
def wSl (r : FinePrelimReady n K k) (a : Fin 2) : CakeSlot := (r.v2.st.layout a).child.W_slot

/-- The child's reader of row `i` in layout `a`. -/
def crdR (r : FinePrelimReady n K k) (a : Fin 2) (i : Fin k) : Fin n :=
  (r.v2.st.layout a).child.reader i

variable (inp : EnclosedLevelInput n K k)

/-- The posted matched-entry error of row `i` in layout `a`: its posted cap minus its posted score
at the entry matching. -/
noncomputable def pMT (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k) (a : Fin 2) (i : Fin k) :
    ℝ :=
  LayRec.mErr (postInp inp hk r pk) r.v2.full.M (Rp a) i

/-- A title of row `i` that attains the posted cap in layout `a`. -/
noncomputable def pLMax (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k) (a : Fin 2) (i : Fin k) :
    Fin k :=
  open Classical in
  if h : ∃ l, (i, l) ∈ inp.G.edges ∧
      LayRec.sc (postInp inp hk r pk) (Rp a) i l = LayRec.cap (postInp inp hk r pk) (Rp a) i
  then h.choose else r.v2.full.M i

/-- The readings of row `i` in layout `a`: the mark of the prefix of `W_a` worth the posted
matched-entry error in row `i`, and the child reader's values of this prefix and of `W_a`. -/
noncomputable def pRead (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k) (a : Fin 2) (i : Fin k) :
    RWTree n (ℝ × ℝ × ℝ) :=
  (RWTree.askCut (inp.reader i) (wSl r a).leftEnd (pMT inp hk r pk Rp a i)).bind fun x =>
    (readSlotIn (crdR r a i) ((wSl r a).prefixAt x)).bind fun cPe =>
      (readSlotIn (crdR r a i) (wSl r a)).map fun cW => (x, cPe, cW)

/-- **The posted debits.** -/
noncomputable def pDebits (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) (a : Fin 2) (i l : Fin k) : List CakeSlot :=
  open Classical in
  if l = pLMax inp hk r pk Rp a i then []
  else if l = r.v2.full.M i then [(wSl r a).prefixAt (rd a i).1]
  else LayRec.debits (postInp inp hk r pk) r.v2.full.sv r.v2.full.M (wSl r a) (Rp a) i l

/-- **The posted child table.** -/
noncomputable def pChildA (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) (a : Fin 2) (i l : Fin k) : ℝ :=
  open Classical in
  if l = pLMax inp hk r pk Rp a i then 0
  else if l = r.v2.full.M i then -(rd a i).2.1
  else LayRec.childA (postInp inp hk r pk) r.v2.full.sv r.v2.full.M (Rp a) i l

/-- **The posted state**: the children of the ready hand-off with the posted tables, and the fit
error alone as the compression error. Every physical field is that of the ready hand-off. -/
noncomputable def pState (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) : DensePrelimState n K k where
  layout := fun a =>
    { r.v2.st.layout a with
      child := { (r.v2.st.layout a).child with
        A_mod := pChildA inp hk r pk Rp rd a
        c0_bound := fun i => 5 * (rd a i).2.2 } }
  anchorHost := r.v2.st.anchorHost
  bErr := fun i => (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  c0 := r.v2.st.c0

/-- **The posted audit extension**: the posted debits and caps, the physical readings of the placed
pieces, and the entry matching of the preliminary stage. -/
noncomputable def pExt (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) : DenseAuditExtData n K k :=
  { r.v2.ext with
    debits := pDebits inp hk r pk Rp rd
    commonCap := fun a i => LayRec.cap (postInp inp hk r pk) (Rp a) i
    placedVal := fun a i l => (Rp a).PV (rep inp i) l
    entryMatching := fun _ => r.v2.full.M }

/-- What one reading records. -/
def PReadOK (V : Fin n → CakeValuation) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k) (a : Fin 2) (i : Fin k)
    (o : ℝ × ℝ × ℝ) : Prop :=
  (wSl r a).leftEnd ≤ o.1 ∧ o.1 ≤ 1 ∧
    (V (inp.reader i)).val (Set.Icc (wSl r a).leftEnd o.1) = pMT inp hk r pk Rp a i ∧
    o.2.1 = (V (crdR r a i)).val ((wSl r a).prefixAt o.1).toSet ∧
    o.2.2 = (V (crdR r a i)).val (wSl r a).toSet

/-- What the posted records satisfy. -/
def RecsOK (V : Fin n → CakeValuation) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Rp : Fin 2 → LayRec k) : Prop :=
  ∀ a, LayRec.Valid (postInp inp hk r pk) V r.v2.full.sv r.v2.full.M (wSl r a)
      (r.v2.st.layout a).placed (fakeR V (postInp inp hk r pk) (wSl r a) (Rp a)) ∧
    CrdOK V (postInp inp hk r pk) r.v2.full.sv r.v2.full.M (wSl r a) (crdR r a) (Rp a)

/-! ### The posted matched-entry error is small -/

variable {inp} {V : Fin n → CakeValuation} {j₀ : ℕ} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {Rp : Fin 2 → LayRec k}

/-- The bound `B_i = k g σ_i(W) + c_i` of the posted shift. -/
noncomputable def shB (r : FinePrelimReady n K k) (i : Fin k) : ℝ :=
  k * faceGap k * r.v2.full.sv i + cR r i

/-- On an edge, the posted score of a record is the physical score plus the posted shift. -/
lemma sc_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) {a : Fin 2}
    (hR : RecsOK inp V hk r pk Rp) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    LayRec.sc (postInp inp hk r pk) (Rp a) i l =
      OracleDenseSmallEPay.zsc inp r.v2 a i l + postShift inp hk r pk i l := by
  have hPV : (Rp a).PV (rep inp i) l =
      listVal (V (inp.reader (rep inp i))) ((r.v2.st.layout a).placed l) :=
    (hR a).1.PV_eq l (rep inp i) (rep_mem_readerReps inp hil)
  rw [reader_rep hinp i] at hPV
  have hpl := hr.v2.ext_valid.placedVal_eq a i l hil
  show inp.A_mod i l + postShift inp hk r pk i l + (Rp a).PV (rep inp i) l =
    inp.A_mod i l + r.v2.ext.placedVal a i l + postShift inp hk r pk i l
  rw [hPV, hpl]
  unfold EnclosedLevelInput.mval
  rw [OracleDenseAuditG3.val_slotListSet_of_pw _ ((hr.v2.st_valid.cover a).grants_pw l)]
  unfold listVal
  ring

/-- **The posted matched-entry error** is nonnegative and at most the old compression error plus
twice the shift bound. -/
lemma pMT_bounds (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hR : RecsOK inp V hk r pk Rp) (a : Fin 2) (i : Fin k) :
    0 ≤ pMT inp hk r pk Rp a i ∧ pMT inp hk r pk Rp a i ≤ r.v2.st.bErr i + 2 * shB r i := by
  have hM := OracleDenseSmallEPay.full_M_edge hr.v2 i
  have hB : ∀ l, |postShift inp hk r pk i l| ≤ shB r i := fun l =>
    abs_postShift_le hinp hr hk hsite hreg hpk hF i l
  refine ⟨?_, ?_⟩
  · unfold pMT LayRec.mErr
    linarith [LayRec.sc_le_cap (postInp inp hk r pk) (Rp a) hM]
  · obtain ⟨-, hmt, -⟩ := OracleDenseSmallEPay.mTarget_bounds hinp hr.v2 a i
    unfold OracleDenseSmallEPay.mTarget at hmt
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨r.v2.full.M i, inp.G.mem_neighbors.mpr hM⟩
    have hcap : LayRec.cap (postInp inp hk r pk) (Rp a) i ≤
        r.v2.ext.commonCap a i + shB r i := by
      refine BipOpenGraph.openRowMax_le_of_forall hne fun l hl => ?_
      rw [sc_post hinp hr hk hR hl]
      have h1 := OracleDenseSmallEPay.zsc_le_cap hr.v2 a hl
      have h2 := le_abs_self (postShift inp hk r pk i l)
      linarith [hB l]
    have hsM := sc_post hinp hr hk hR hM (a := a)
    have h3 := neg_abs_le (postShift inp hk r pk i (r.v2.full.M i))
    have h4 := hB (r.v2.full.M i)
    unfold pMT LayRec.mErr
    rw [hsM]
    linarith

/-- The posted cap is attained. -/
lemma pLMax_spec (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (a : Fin 2)
    (i : Fin k) :
    (i, pLMax inp hk r pk Rp a i) ∈ inp.G.edges ∧
      LayRec.sc (postInp inp hk r pk) (Rp a) i (pLMax inp hk r pk Rp a i) =
        LayRec.cap (postInp inp hk r pk) (Rp a) i := by
  classical
  have hex : ∃ l, (i, l) ∈ inp.G.edges ∧
      LayRec.sc (postInp inp hk r pk) (Rp a) i l = LayRec.cap (postInp inp hk r pk) (Rp a) i := by
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨r.v2.full.M i, inp.G.mem_neighbors.mpr (OracleDenseSmallEPay.full_M_edge hr.v2 i)⟩
    obtain ⟨l, hl, hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun l => LayRec.sc (postInp inp hk r pk) (Rp a) i l)
    refine ⟨l, inp.G.mem_neighbors.mp hl, ?_⟩
    unfold LayRec.cap BipOpenGraph.openRowMax
    split
    · exact hmax.symm
    · exact absurd hne ‹_›
  unfold pLMax
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-! ### The constants of the posted refinement -/

/-- The posted shift and the old compression error, in units of the slot. -/
lemma shB_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    shB r i ≤ (k * faceGap k + ypow k 7000) * inp.mval V i inp.W_slot.toSet := by
  have hsv := hr.v2.sv_eq i
  have hc : cR r i ≤ ypow k 7000 * inp.mval V i inp.W_slot.toSet := by
    unfold cR cRow
    rw [hsv]
    have h1 := hr.v2.reserve_small i
    have h2 : τR k = ypow k 7000 := by unfold τR; rw [yp_def, ypow_def]
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_right h1 (hinp.mval_pos i).le
  unfold shB
  rw [hsv]
  nlinarith

/-- **The row's share of the posted prefix is tiny**: at most `F / (200 k K_tax) + 2 (k g + N^{-7000})`
of the slot. -/
lemma pMT_share (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hR : RecsOK inp V hk r pk Rp) (a : Fin 2) (i : Fin k) :
    pMT inp hk r pk Rp a i ≤
      (OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
        2 * (k * faceGap k + ypow k 7000)) * inp.mval V i inp.W_slot.toSet := by
  have hb := (pMT_bounds hinp hr hk hsite hreg hpk hF hR a i).2
  have hs := shB_le hinp hr i
  have hK := hr.v2.bErr_strict i
  have hKpos : 0 < OracleDenseF1Transfer.KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb' : r.v2.st.bErr i ≤ OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) *
      inp.mval V i inp.W_slot.toSet := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : r.v2.st.bErr i * (200 * k * OracleDenseF1Transfer.KtaxF k) =
        (OracleDenseF1Transfer.KtaxF k * r.v2.st.bErr i) * (200 * k) := by ring
    rw [this]
    have h2 := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ 200 * k)
    have e : OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) * (200 * k) =
        OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet := by field_simp
    rw [e] at h2
    linarith
  nlinarith

/-- The constant of the share: below `F / 4`. -/
lemma share_const_le (hk : 1 ≤ k) :
    OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
      2 * (k * faceGap k + ypow k 7000) ≤ OracleDenseAuditF5.Fm k / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKF : OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) =
      ypow k 1248 / (200 * k) := by
    unfold OracleDenseF1Transfer.KtaxF OracleDenseAuditF5.Fm
    rw [ypow_add' k (show 3 + 1245 = 1248 by norm_num)]
    have := ypow_pos hk 1245
    field_simp
  rw [hKF]
  unfold faceGap OracleDenseAuditF5.Fm
  have h1 : ypow k 1248 / (200 * k) ≤ ypow k 1248 := by
    rw [div_le_iff₀ (by positivity)]
    have := (ypow_pos hk 1248).le
    nlinarith
  have hky : (k : ℝ) * ypow k 18000 ≤ ypow k 17999 := by
    have e : ypow k 18000 = ypow k 17999 * ypow k 1 := ypow_add' k (by norm_num)
    have e1 : ypow k 1 = (N_prec k)⁻¹ := by rw [← ypow_def, pow_one]
    rw [e, e1]
    unfold N_prec
    have : (0 : ℝ) < 1000 * k := by positivity
    rw [show (k : ℝ) * (ypow k 17999 * (1000 * (k : ℝ))⁻¹) = ypow k 17999 / 1000 by
      field_simp]
    have := (ypow_pos hk 17999).le
    linarith
  have h2 : ypow k 1248 ≤ ypow k 3 / 1000 :=
    (ypow_anti hk (by norm_num : 4 ≤ 1248)).trans (ypow_succ_le hk 3)
  have h3 : ypow k 17999 ≤ ypow k 3 / 1000 :=
    (ypow_anti hk (by norm_num : 4 ≤ 17999)).trans (ypow_succ_le hk 3)
  have h4 : ypow k 7000 ≤ ypow k 3 / 1000 :=
    (ypow_anti hk (by norm_num : 4 ≤ 7000)).trans (ypow_succ_le hk 3)
  have h5 := (ypow_pos hk 3).le
  nlinarith

/-- **The gap of the refinement's discrepancy**: `τ₀ F / 4` minus the row's share is at least
`N^{-18000}`. -/
lemma pdisc_gap (hk : 1 ≤ k) :
    ypow k 18000 ≤ ypow k 35 * (OracleDenseAuditF5.Fm k / 2) / 2 -
      (OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
        2 * (k * faceGap k + ypow k 7000)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKF : OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) =
      ypow k 1248 / (200 * k) := by
    unfold OracleDenseF1Transfer.KtaxF OracleDenseAuditF5.Fm
    rw [ypow_add' k (show 3 + 1245 = 1248 by norm_num)]
    have := ypow_pos hk 1245
    field_simp
  have e2 : ypow k 35 * (OracleDenseAuditF5.Fm k / 2) / 2 = ypow k 38 / 4 := by
    unfold OracleDenseAuditF5.Fm; rw [ypow_add' k (show 35 + 3 = 38 by norm_num)]; ring
  rw [hKF, e2]
  unfold faceGap
  have h1 : ypow k 1248 / (200 * k) ≤ ypow k 1248 := by
    rw [div_le_iff₀ (by positivity)]
    have := (ypow_pos hk 1248).le
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hky : (k : ℝ) * ypow k 18000 ≤ ypow k 17999 := by
    have e : ypow k 18000 = ypow k 17999 * ypow k 1 := ypow_add' k (by norm_num)
    have e1 : ypow k 1 = (N_prec k)⁻¹ := by rw [← ypow_def, pow_one]
    rw [e, e1]
    unfold N_prec
    have : (0 : ℝ) < 1000 * k := by positivity
    rw [show (k : ℝ) * (ypow k 17999 * (1000 * (k : ℝ))⁻¹) = ypow k 17999 / 1000 by
      field_simp]
    have := (ypow_pos hk 17999).le
    linarith
  have h2 : ypow k 1248 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 1248)).trans (ypow_succ_le hk 38)
  have h3 : ypow k 17999 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 17999)).trans (ypow_succ_le hk 38)
  have h4 : ypow k 7000 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 7000)).trans (ypow_succ_le hk 38)
  have h6 : ypow k 18000 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 18000)).trans (ypow_succ_le hk 38)
  have h5 := (ypow_pos hk 38).le
  have h7 := (ypow_pos hk 18000).le
  nlinarith

end PostState

/-! ### The posted state and extension are valid -/

section PostValid

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid
  entryAccount plainSlot)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def ypow_add' ypow_anti
  ypow_succ_le ypow_le_one prefix_val)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground} {Rp : Fin 2 → LayRec k}
  {rd : Fin 2 → Fin k → ℝ × ℝ × ℝ}

/-- The child's working slot is worth at least `F / 2` of the call's slot. -/
lemma wSl_share (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    OracleDenseAuditF5.Fm k / 2 * inp.mval V i inp.W_slot.toSet ≤
      inp.mval V i (wSl r a).toSet := by
  have h := hr.v2.ext_valid.slot_share a i
  have hFs : F_slot k = OracleDenseAuditF5.Fm k := by
    rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
  rw [hFs] at h
  exact h

lemma wSl_pos (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    0 < (V (inp.reader i)).val (wSl r a).toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have h := wSl_share hr a i
  have h2 := hinp.mval_pos i
  have h3 := OracleDenseAuditF5.Fm_pos hk
  unfold EnclosedLevelInput.mval at h h2
  nlinarith

/-- The posted matched-entry error is at most the child's working slot in row `i`. -/
lemma pMT_le_W (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hR : RecsOK inp V hk r pk Rp) (a : Fin 2) (i : Fin k) :
    pMT inp hk r pk Rp a i ≤ (V (inp.reader i)).val (wSl r a).toSet := by
  have h1 := pMT_share hinp hr hk hsite hreg hpk hF hR a i
  have h2 := share_const_le hk
  have h3 := wSl_share hr a i
  have hw := (hinp.mval_pos i).le
  have hF0 := (OracleDenseAuditF5.Fm_pos hk).le
  have h4 : (OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
      2 * (k * faceGap k + ypow k 7000)) * inp.mval V i inp.W_slot.toSet ≤
      OracleDenseAuditF5.Fm k / 4 * inp.mval V i inp.W_slot.toSet :=
    mul_le_mul_of_nonneg_right h2 hw
  unfold EnclosedLevelInput.mval at *
  nlinarith

/-- The prefix of a reading is worth the posted matched-entry error in row `i`. -/
lemma ppe_val (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hR : RecsOK inp V hk r pk Rp) {a : Fin 2} {i : Fin k}
    {o : ℝ × ℝ × ℝ} (ho : PReadOK inp V hk r pk Rp a i o) :
    inp.mval V i ((wSl r a).prefixAt o.1).toSet = pMT inp hk r pk Rp a i :=
  prefix_val (V (inp.reader i)) (wSl r a) ho.1 ho.2.2.1
    (pMT_le_W hinp hr hk hsite hreg hpk hF hR a i)

/-- The child's readers are constant on the call's classes. -/
lemma crdR_cls (hr : r.Valid j₀ V inp) (a : Fin 2) {x y : Fin k} (h : inp.cls x = inp.cls y) :
    crdR r a x = crdR r a y :=
  hr.coarse a x y (OracleDenseStockPrelim.reader_eq_of_cls h)

/-- The posted debits are at most five sub-slots of `W_a`. -/
lemma pDebits_facts (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hR : RecsOK inp V hk r pk Rp) (a : Fin 2) (i l : Fin k) :
    (pDebits inp hk r pk Rp rd a i l).length ≤ 5 ∧
      ∀ S ∈ pDebits inp hk r pk Rp rd a i l, S.toSet ⊆ (wSl r a).toSet := by
  classical
  have hW : ∀ i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
    fun i => wSl_pos hinp hr a i
  unfold pDebits
  split_ifs
  · simp
  · refine ⟨by simp, fun S hS => ?_⟩
    rw [List.mem_singleton.mp hS]; exact CakeSlot.prefixAt_subset _ _
  · exact LayRec.debits_facts (hR a).1 hW i l

/-- **The posted child table** is minus the child readers' value of the posted debits. -/
lemma pChildA_eq (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hP : (postInp inp hk r pk).Valid j₀ V)
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i)) (a : Fin 2)
    (i l : Fin k) :
    pChildA inp hk r pk Rp rd a i l =
      -listVal (V (crdR r a i)) (pDebits inp hk r pk Rp rd a i l) := by
  classical
  have hW : ∀ i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
    fun i => wSl_pos hinp hr a i
  unfold pChildA pDebits
  split_ifs
  · simp
  · rw [OracleDenseSmallEPay.listVal_single, (hrd a i).2.2.2.1]
  · have hco : ∀ x y, (postInp inp hk r pk).cls x = (postInp inp hk r pk).cls y →
        crdR r a x = crdR r a y := fun x y h => crdR_cls hr a h
    exact childA_crd hP (hR a).1 (hR a).2 hco hW i l

/-- The posted child table is at most `0` on the edges. -/
lemma pChildA_le (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hP : (postInp inp hk r pk).Valid j₀ V)
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i)) (a : Fin 2)
    (i l : Fin k) : pChildA inp hk r pk Rp rd a i l ≤ 0 := by
  rw [pChildA_eq hk hinp hr hP hR hrd a i l]
  have := OracleDenseSmallEPay.listVal_nonneg' (V (crdR r a i)) (pDebits inp hk r pk Rp rd a i l)
  linarith

/-- **The posted children are valid**, with the entrance matching of the preliminary stage. -/
theorem pChild_valid (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hP : (postInp inp hk r pk).Valid j₀ V)
    (hzM : ∀ a, (r.v2.st.layout a).child.M₀ = r.v2.full.M)
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i))
    (hsmall : ∀ a i, (rd a i).2.1 ≤ tau_0_tol TK.T_trial k / 2 * (rd a i).2.2) (a : Fin 2) :
    ((pState inp hk r pk Rp rd).layout a).child.Valid j₀ V := by
  classical
  have hcv := hr.v2.st_valid.child_valid a
  have hG : (r.v2.st.layout a).child.G = inp.G := (hr.v2.st_valid.child_frame a).2.2.2
  have hM : (r.v2.st.layout a).child.M₀ = r.v2.full.M := hzM a
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol N_prec
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  have hcW : ∀ i, (rd a i).2.2 = (V (crdR r a i)).val (wSl r a).toSet := fun i => (hrd a i).2.2.2.2
  have hcW0 : ∀ i, 0 ≤ (rd a i).2.2 := fun i => by rw [hcW i]; exact (V _).val_nonneg _
  have hle := pChildA_le hk hinp hr hP hR hrd a
  refine
    { hcv with
      c0_nonneg := fun i => ?_
      c0_deficit := fun i b hb => ?_
      entrance_shortfall := fun i => ?_ }
  · show 0 ≤ 5 * (rd a i).2.2
    linarith [hcW0 i]
  · show pChildA inp hk r pk Rp rd a i ((r.v2.st.layout a).child.M₀ i) -
        pChildA inp hk r pk Rp rd a i b ≤ 5 * (rd a i).2.2
    have h1 := hle i ((r.v2.st.layout a).child.M₀ i)
    rw [pChildA_eq hk hinp hr hP hR hrd a i b]
    have hf := pDebits_facts (rd := rd) hk hinp hr hR a i b
    have h2 := listVal_le_length_mul (V (crdR r a i)) _ hf.2
    rw [← hcW i] at h2
    have h3 : ((pDebits inp hk r pk Rp rd a i b).length : ℝ) ≤ 5 := by exact_mod_cast hf.1
    have h4 := hcW0 i
    nlinarith
  · show ((r.v2.st.layout a).child.G).rowShortfall (pChildA inp hk r pk Rp rd a)
        ((r.v2.st.layout a).child.M₀) i ≤
          tau_0_tol TK.T_trial k * (V (crdR r a i)).val (wSl r a).toSet
    rw [hG, hM, BipOpenGraph.rowShortfall_eq_openRowMax_sub _ _
      (OracleDenseSmallEPay.full_M_edge hr.v2 i)]
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨r.v2.full.M i, inp.G.mem_neighbors.mpr (OracleDenseSmallEPay.full_M_edge hr.v2 i)⟩
    have hmax : inp.G.openRowMax (pChildA inp hk r pk Rp rd a) i ≤ 0 :=
      BipOpenGraph.openRowMax_le_of_forall hne fun l _ => hle i l
    have hM' : -pChildA inp hk r pk Rp rd a i (r.v2.full.M i) ≤ (rd a i).2.1 := by
      unfold pChildA
      split_ifs with h1 h2
      · rw [neg_zero]; rw [(hrd a i).2.2.2.1]; exact (V _).val_nonneg _
      · linarith
      · exact absurd rfl h2
    have h5 := hsmall a i
    have h6 : tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 ≤ tau_0_tol TK.T_trial k * (rd a i).2.2 := by
      have := mul_nonneg hτ (hcW0 i); linarith
    rw [← hcW i]
    linarith

end PostValid

section PostValid2

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid
  entryAccount plainSlot)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def ypow_add' ypow_anti
  ypow_succ_le ypow_le_one prefix_val)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground} {Rp : Fin 2 → LayRec k}
  {rd : Fin 2 → Fin k → ℝ × ℝ × ℝ}

/-- The constant of the share fits an eighth of the division allowance on `F / 2` of the slot. -/
lemma share_const_le_tol (hk : 1 ≤ k) :
    OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
      2 * (k * faceGap k + ypow k 7000) ≤ ypow k 22 * (OracleDenseAuditF5.Fm k / 2) / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKF : OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) =
      ypow k 1248 / (200 * k) := by
    unfold OracleDenseF1Transfer.KtaxF OracleDenseAuditF5.Fm
    rw [ypow_add' k (show 3 + 1245 = 1248 by norm_num)]
    have := ypow_pos hk 1245
    field_simp
  have e2 : ypow k 22 * (OracleDenseAuditF5.Fm k / 2) / 4 = ypow k 25 / 8 := by
    unfold OracleDenseAuditF5.Fm; rw [ypow_add' k (show 22 + 3 = 25 by norm_num)]; ring
  rw [hKF, e2]
  unfold faceGap
  have h1 : ypow k 1248 / (200 * k) ≤ ypow k 1248 := by
    rw [div_le_iff₀ (by positivity)]
    have := (ypow_pos hk 1248).le
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hky : (k : ℝ) * ypow k 18000 ≤ ypow k 17999 := by
    have e : ypow k 18000 = ypow k 17999 * ypow k 1 := ypow_add' k (by norm_num)
    have e1 : ypow k 1 = (N_prec k)⁻¹ := by rw [← ypow_def, pow_one]
    rw [e, e1]
    unfold N_prec
    have : (0 : ℝ) < 1000 * k := by positivity
    rw [show (k : ℝ) * (ypow k 17999 * (1000 * (k : ℝ))⁻¹) = ypow k 17999 / 1000 by
      field_simp]
    have := (ypow_pos hk 17999).le
    linarith
  have h2 : ypow k 1248 ≤ ypow k 25 / 1000 :=
    (ypow_anti hk (by norm_num : 26 ≤ 1248)).trans (ypow_succ_le hk 25)
  have h3 : ypow k 17999 ≤ ypow k 25 / 1000 :=
    (ypow_anti hk (by norm_num : 26 ≤ 17999)).trans (ypow_succ_le hk 25)
  have h4 : ypow k 7000 ≤ ypow k 25 / 1000 :=
    (ypow_anti hk (by norm_num : 26 ≤ 7000)).trans (ypow_succ_le hk 25)
  have h5 := (ypow_pos hk 25).le
  nlinarith

/-- On an edge, the posted score of the placed pieces is the posted score of the record. -/
lemma score_post_placed (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hR : RecsOK inp V hk r pk Rp) {a : Fin 2} {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    (postInp inp hk r pk).score V (r.v2.st.layout a).placed i l =
      LayRec.sc (postInp inp hk r pk) (Rp a) i l := by
  have hPV : (Rp a).PV (rep inp i) l =
      listVal (V (inp.reader (rep inp i))) ((r.v2.st.layout a).placed l) :=
    (hR a).1.PV_eq l (rep inp i) (rep_mem_readerReps inp hil)
  rw [reader_rep hinp i] at hPV
  show (postInp inp hk r pk).A_mod i l + inp.mval V i (TK.slotListSet ((r.v2.st.layout a).placed l)) =
    (postInp inp hk r pk).A_mod i l + (Rp a).PV (rep inp i) l
  rw [hPV]
  unfold EnclosedLevelInput.mval
  rw [OracleDenseAuditG3.val_slotListSet_of_pw _ ((hr.v2.st_valid.cover a).grants_pw l)]
  rfl

/-- **The entry account of a posted layout** has a posted shortfall of at most a quarter of the
division allowance. -/
lemma pEntry_short (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hR : RecsOK inp V hk r pk Rp) (a : Fin 2) (i : Fin k) :
    inp.G.rowShortfall ((postInp inp hk r pk).score V (r.v2.st.layout a).placed) r.v2.full.M i ≤
      a_tol TK.A_trial k inp.j / k / 4 * inp.mval V i (wSl r a).toSet := by
  have hM := OracleDenseSmallEPay.full_M_edge hr.v2 i
  have hX := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rw [ypow_def] at hX
  have hsh := pMT_share hinp hr hk hsite hreg hpk hF hR a i
  have hc := share_const_le_tol hk
  have hW := wSl_share hr a i
  have hw := (hinp.mval_pos i).le
  have hF0 := (OracleDenseAuditF5.Fm_pos hk).le
  have hy := (ypow_pos hk 22).le
  have hpos : 0 ≤ pMT inp hk r pk Rp a i := (pMT_bounds hinp hr hk hsite hreg hpk hF hR a i).1
  refine OracleDenseAuditG3.rowShortfall_le_of_forall ?_ fun l hl => ?_
  · have : 0 ≤ a_tol TK.A_trial k inp.j / k := le_trans hy hX
    have := (V (inp.reader i)).val_nonneg (wSl r a).toSet
    unfold EnclosedLevelInput.mval
    positivity
  · rw [score_post_placed hinp hr hk hR hl, score_post_placed hinp hr hk hR hM]
    have h1 := LayRec.sc_le_cap (postInp inp hk r pk) (Rp a) hl
    have h2 : LayRec.cap (postInp inp hk r pk) (Rp a) i -
        LayRec.sc (postInp inp hk r pk) (Rp a) i (r.v2.full.M i) = pMT inp hk r pk Rp a i := rfl
    -- `pMT ≤ C σ(W) ≤ N^{-22} (F/2) σ(W) / 4 ≤ (a_tol / k) σ(W_a) / 4`
    have h3 : (OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
        2 * (k * faceGap k + ypow k 7000)) * inp.mval V i inp.W_slot.toSet ≤
        ypow k 22 * (OracleDenseAuditF5.Fm k / 2) / 4 * inp.mval V i inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right hc hw
    have h4 : ypow k 22 * (OracleDenseAuditF5.Fm k / 2 * inp.mval V i inp.W_slot.toSet) ≤
        a_tol TK.A_trial k inp.j / k * inp.mval V i (wSl r a).toSet :=
      mul_le_mul hX hW (by positivity) (le_trans hy hX)
    nlinarith

/-- **The posted state and extension are valid.** -/
theorem pState_valid (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hP : (postInp inp hk r pk).Valid j₀ V)
    (hzM : ∀ a, (r.v2.st.layout a).child.M₀ = r.v2.full.M)
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i))
    (hsmall : ∀ a i, (rd a i).2.1 ≤ tau_0_tol TK.T_trial k / 2 * (rd a i).2.2) :
    (pState inp hk r pk Rp rd).Valid j₀ V inp ∧
      DenseAuditExtValid j₀ V (postInp inp hk r pk) (pState inp hk r pk Rp rd)
        (pExt inp hk r pk Rp rd) := by
  classical
  have hst := hr.v2.st_valid
  have hext := hr.v2.ext_valid
  have hfit0 : ∀ i, 0 ≤ (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i :=
    fun i => mul_nonneg (OptimalPrivateFit.b_nonneg _)
      (by rw [hr.v2.sv_eq i]; exact (hinp.mval_pos i).le)
  have hW : ∀ a i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
    fun a i => wSl_pos hinp hr a i
  constructor
  · exact
      { dense_level := hst.dense_level
        child_j := hst.child_j
        child_frame := hst.child_frame
        child_valid := pChild_valid hk hinp hr hP hzM hR hrd hsmall
        child_reps := hst.child_reps
        cover := hst.cover
        slots_disjoint := hst.slots_disjoint
        other_whole := hst.other_whole
        shell_placed := hst.shell_placed
        anchor_whole := hst.anchor_whole
        bErr_nonneg := hfit0
        reserve_le_c0 := hst.reserve_le_c0 }
  · -- the facts of the debits
    have hple : ∀ a i l, (i, l) ∈ inp.G.edges →
        LayRec.sc (postInp inp hk r pk) (Rp a) i l ≤
          LayRec.cap (postInp inp hk r pk) (Rp a) i -
            listVal (V (inp.reader i)) (pDebits inp hk r pk Rp rd a i l) := by
      intro a i l hl
      have hle := LayRec.sc_le_cap (postInp inp hk r pk) (Rp a) hl
      unfold pDebits
      split_ifs with h1 h2
      · simp only [OracleDenseStockPrelim.listVal_nil, sub_zero]; exact hle
      · subst h2
        rw [OracleDenseSmallEPay.listVal_single]
        have := ppe_val hinp hr hk hsite hreg hpk hF hR (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold pMT LayRec.mErr; linarith
      · have hb1 : (fitC (postInp inp hk r pk) r.v2.full.sv ((postInp inp hk r pk).cls i)).b *
            r.v2.full.sv i ≤ (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i :=
          mul_le_mul_of_nonneg_right (fitP_b_le hinp hr hk hsite hreg hpk (inp.cls i))
            (by rw [hr.v2.sv_eq i]; exact (hinp.mval_pos i).le)
        have := (parent_table_off hP (hR a).1 (hW a) hr.v2.sv_eq hb1 (hfit0 i) hl h2).1
        simp only [debits_fakeR, cap_fakeR, sc_fakeR, postInp_reader] at this
        linarith
    have hpge : ∀ a i l, (i, l) ∈ inp.G.edges →
        listVal (V (inp.reader i)) (pDebits inp hk r pk Rp rd a i l) <
          4 * inp.mval V i (wSl r a).toSet →
        LayRec.cap (postInp inp hk r pk) (Rp a) i -
            listVal (V (inp.reader i)) (pDebits inp hk r pk Rp rd a i l) -
            (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i ≤
          LayRec.sc (postInp inp hk r pk) (Rp a) i l := by
      intro a i l hl hlt
      have hb := hfit0 i
      unfold pDebits at hlt ⊢
      split_ifs with h1 h2 <;> split_ifs at hlt
      · subst h1
        simp only [OracleDenseStockPrelim.listVal_nil, sub_zero]
        have := (pLMax_spec (pk := pk) (Rp := Rp) hr hk a i).2
        linarith
      · subst h2
        rw [OracleDenseSmallEPay.listVal_single]
        have := ppe_val hinp hr hk hsite hreg hpk hF hR (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold pMT LayRec.mErr; linarith
      · have hb1 : (fitC (postInp inp hk r pk) r.v2.full.sv ((postInp inp hk r pk).cls i)).b *
            r.v2.full.sv i ≤ (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i :=
          mul_le_mul_of_nonneg_right (fitP_b_le hinp hr hk hsite hreg hpk (inp.cls i))
            (by rw [hr.v2.sv_eq i]; exact (hinp.mval_pos i).le)
        have := (parent_table_off hP (hR a).1 (hW a) hr.v2.sv_eq hb1 (hfit0 i) hl h2).2
        simp only [debits_fakeR, cap_fakeR, sc_fakeR, postInp_reader] at this
        unfold EnclosedLevelInput.mval at hlt
        linarith [this hlt]
    have hble : ∀ i, r.v2.ext.K_tax *
        ((fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i) ≤
        F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet := by
      intro i
      have hKt : r.v2.ext.K_tax = OracleDenseF1Transfer.KtaxF k := hr.v2.ext_stock.2.2.2.2
      have hfit := hr.v2.fit (inp.cls i)
      have hδ : OracleDensePrelimV2.δcapV k =
          OracleDenseAuditF5.Fm k * ypow k 1245 / (400 * k) := by
        unfold OracleDensePrelimV2.δcapV
        rw [← OracleDensePrelimV2.AF5_Fm_eq, ← OracleDensePrelimV2.ypow_eq_yp]
      rw [hδ] at hfit
      have hsv : r.v2.full.sv i = inp.mval V i inp.W_slot.toSet := hr.v2.sv_eq i
      have hFs : F_slot k = OracleDenseAuditF5.Fm k := by
        rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
      rw [hKt, hsv, hFs]
      have hw := (hinp.mval_pos i).le
      have hK : OracleDenseF1Transfer.KtaxF k * ypow k 1245 = 1 := by
        unfold OracleDenseF1Transfer.KtaxF; exact inv_mul_cancel₀ (ypow_pos hk 1245).ne'
      have hKpos : 0 ≤ OracleDenseF1Transfer.KtaxF k := le_trans zero_le_one (KtaxF_ge_one hk)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hF0 := (OracleDenseAuditF5.Fm_pos hk).le
      calc OracleDenseF1Transfer.KtaxF k * ((fitC inp r.v2.full.sv (inp.cls i)).b *
            inp.mval V i inp.W_slot.toSet)
          ≤ OracleDenseF1Transfer.KtaxF k * (OracleDenseAuditF5.Fm k * ypow k 1245 / (400 * k) *
              inp.mval V i inp.W_slot.toSet) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfit hw) hKpos
        _ = (OracleDenseF1Transfer.KtaxF k * ypow k 1245) * (OracleDenseAuditF5.Fm k / (400 * k)) *
              inp.mval V i inp.W_slot.toSet := by ring
        _ = OracleDenseAuditF5.Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet := by
            rw [hK, one_mul]
        _ ≤ OracleDenseAuditF5.Fm k / (200 * k) * inp.mval V i inp.W_slot.toSet := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            exact div_le_div_of_nonneg_left hF0 (by positivity) (by linarith)
    have hzE : ∀ a, ∀ e ∈ (entryAccount (postInp inp hk r pk) (pState inp hk r pk Rp rd)
        (pExt inp hk r pk Rp rd) a).E, e.refund = fun _ => 0 := by
      intro a e he
      simp only [entryAccount, List.mem_map] at he
      obtain ⟨S, -, rfl⟩ := he
      rfl
    have hEV : ∀ a i, inp.mval V i (wSl r a).toSet ≤
        (entryAccount (postInp inp hk r pk) (pState inp hk r pk Rp rd)
          (pExt inp hk r pk Rp rd) a).effVal V (postInp inp hk r pk) i := by
      intro a i
      have hpw := (hst.cover a).rest_pw
      have hid : (TK.WeightedSlot.slot ∘ (plainSlot (k := k)) : CakeSlot → CakeSlot) = id := rfl
      rw [OracleDensePrelimFull.effVal_eq_of_zero (hzE a) (by
        simp only [entryAccount, List.map_map, hid, List.map_id]
        exact hpw)]
      refine (V _).val_mono ?_
      intro z hz
      show z ∈ TK.slotListSet (((((pState inp hk r pk Rp rd).layout a).child.W_slot ::
        ((pState inp hk r pk Rp rd).layout a).reserve).map plainSlot).map TK.WeightedSlot.slot)
      rw [List.map_map, hid, List.map_id, TK.slotListSet_cons]
      exact Or.inl hz
    have hshort : ∀ a i, inp.G.rowShortfall ((entryAccount (postInp inp hk r pk)
        (pState inp hk r pk Rp rd) (pExt inp hk r pk Rp rd) a).effScore V (postInp inp hk r pk))
        r.v2.full.M i ≤ a_tol TK.A_trial k inp.j / k / 4 * (entryAccount (postInp inp hk r pk)
          (pState inp hk r pk Rp rd) (pExt inp hk r pk Rp rd) a).effVal V (postInp inp hk r pk) i := by
      intro a i
      rw [OracleDensePrelimFull.effScore_of_zero (hzE a)]
      refine (pEntry_short hinp hr hk hsite hreg hpk hF hR a i).trans ?_
      have hX := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      have h0 : 0 ≤ a_tol TK.A_trial k inp.j / k / 4 := by
        have : 0 ≤ (N_prec k)⁻¹ ^ 22 := by unfold N_prec; positivity
        linarith
      exact mul_le_mul_of_nonneg_left (hEV a i) h0
    exact
      { entry_account := fun a =>
          { cover := (hext.entry_account a).cover
            refund_nonneg := (hext.entry_account a).refund_nonneg
            residual_floor := (hext.entry_account a).residual_floor
            stat_mem := (hext.entry_account a).stat_mem
            refund_titles := (hext.entry_account a).refund_titles
            G_div_sub := fun e he => he
            matching := by
              have h := (hext.entry_account a).matching
              have e : (entryAccount inp r.v2.st r.v2.ext a).M_acct = r.v2.full.M :=
                hr.v2.entry_matching a
              rw [e] at h
              exact h
            guarded := fun i b hb hb' => absurd hb hb'
            shortfall := fun i => by
              have h := hshort a i
              have hev := le_trans ((V (inp.reader i)).val_nonneg _) (hEV a i)
              have hX := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
              have h0 : 0 ≤ (N_prec k)⁻¹ ^ 22 := by unfold N_prec; positivity
              have hA : 0 ≤ a_tol TK.A_trial k inp.j / k := le_trans h0 hX
              refine h.trans ?_
              generalize (entryAccount (postInp inp hk r pk) (pState inp hk r pk Rp rd)
                (pExt inp hk r pk Rp rd) a).effVal V (postInp inp hk r pk) i = x at hev ⊢
              show a_tol TK.A_trial k inp.j / k / 4 * x ≤ a_tol TK.A_trial k inp.j / k * x
              nlinarith }
        entry_shortfall := fun a i => hshort a i
        debits_len := fun a i l => (pDebits_facts hk hinp hr hR a i l).1
        debits_sub := fun a i l => (pDebits_facts hk hinp hr hR a i l).2
        child_table := fun a i l _ => pChildA_eq hk hinp hr hP hR hrd a i l
        parent_table_le := fun a i l hl => hple a i l hl
        parent_table_ge := fun a i l hl hlt => hpge a i l hl hlt
        K_tax_ge_one := hext.K_tax_ge_one
        bErr_le := hble
        placedVal_eq := fun a i l hl => by
          have hPV : (Rp a).PV (rep inp i) l =
              listVal (V (inp.reader (rep inp i))) ((r.v2.st.layout a).placed l) :=
            (hR a).1.PV_eq l (rep inp i) (rep_mem_readerReps inp hl)
          rw [reader_rep hinp i] at hPV
          show (Rp a).PV (rep inp i) l = inp.mval V i (TK.slotListSet ((r.v2.st.layout a).placed l))
          rw [hPV]
          unfold EnclosedLevelInput.mval
          rw [OracleDenseAuditG3.val_slotListSet_of_pw _ ((hst.cover a).grants_pw l)]
          rfl
        slot_share := hext.slot_share
        shell_le_cap := hext.shell_le_cap
        anchor_placed := hext.anchor_placed
        anchor_value := hext.anchor_value
        faces_sub := hext.faces_sub
        packets_sub := hext.packets_sub
        calib_sub := hext.calib_sub }

end PostValid2

/-! ### The posting stage -/

section PostStage

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def readSlotIn readSlotIn_spec)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse)

variable {n K k : ℕ}

/-- **The posted extension**: the posted layout records and the audit extension of the posted
input. -/
structure PostedExt (n K k : ℕ) where
  lays : Fin 2 → LayRec k
  ext : DenseAuditExtData n K k

/-- **What the posting stage guarantees** about the posted state `st` and its extension: the faces
pass, the posted input is valid, `st` is a valid preliminary state of the call whose children carry
the posted tables, and `extP.ext` is a valid audit extension of the posted input. The compression
error is the call's fit error alone, every row has a debit-free title in both layouts, and `st`
places the same pieces as the ready hand-off. -/
structure PostedExt.Valid (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (extP : PostedExt n K k) : Prop where
  faces : FacesOK r
  inp_valid : (postInp inp hk r pk).Valid j₀ V
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V (postInp inp hk r pk) st extP.ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ extP.ext.debits a i x₀ = []
  bErr_eq : ∀ i, st.bErr i = (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  same : SamePhys r.v2 st
  coarse : Coarse inp st
  child_eq : ∀ a, (st.layout a).child =
    { (r.v2.st.layout a).child with
      A_mod := (st.layout a).child.A_mod
      c0_bound := (st.layout a).child.c0_bound }
  matching : ∀ a, (st.layout a).child.M₀ = r.v2.full.M

/-- The children of a posted state keep the loop invariant of the ready hand-off's children, since
the invariant does not read the tables. -/
lemma PostedExt.Valid.loopI {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
    {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (h : extP.Valid j₀ V inp hk r pk st) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (a : Fin 2) : LoopI K (st.layout a).child := by
  rw [h.child_eq a]
  exact hcls a

variable (inp : EnclosedLevelInput n K k)

open Classical in
/-- **The posting stage** (Section F.4). The face test at no query, the posted records of both
layouts, the readings of the matched-entry prefixes, and the check of the children's readers. -/
noncomputable def postStage (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) :
    RWTree n (EnclosedLevelOutcome k ⊕ (DensePrelimState n K k × PostedExt n K k)) :=
  if hk : 1 ≤ k then
    if hf : ∃ i s, faceGap k * r.v2.full.sv i < vQR r i s - vPR r i s then
      .pure (.inl (faceDisc inp r hf.choose hf.choose_spec.choose))
    else
      (runFin 2 fun a => postLayTree (postInp inp hk r pk) r.v2.full.sv r.v2.full.M (wSl r a)
          (r.v2.st.layout a).placed (crdR r a)).bind fun Rp =>
      (runFin 2 fun a => runFin k fun i => pRead inp hk r pk Rp a i).map fun rd =>
        if h : ∃ a i, tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 < (rd a i).2.1 then
          .inl (.discrepancy ((wSl r h.choose).prefixAt (rd h.choose h.choose_spec.choose).1)
            h.choose_spec.choose (OracleDenseSmallEPay.zRep r.v2 h.choose h.choose_spec.choose))
        else .inr (pState inp hk r pk Rp rd, ⟨Rp, pExt inp hk r pk Rp rd⟩)
  else .pure (.inl (.discrepancy inp.W_slot inp.r_ref inp.r_ref))

variable {inp} {V : Fin n → CakeValuation} {j₀ : ℕ} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground}

/-- **The readings of the matched-entry prefixes** are exact, within `6 k` queries. -/
theorem pReads_spec (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) {Rp : Fin 2 → LayRec k} (hR : RecsOK inp V hk r pk Rp) :
    RWTree.Spec V (fun rd => ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i)) (6 * k)
      (runFin 2 fun a => runFin k fun i => pRead inp hk r pk Rp a i) := by
  have hinner : ∀ a i, RWTree.Spec V (PReadOK inp V hk r pk Rp a i) 3 (pRead inp hk r pk Rp a i) := by
    intro a i
    obtain ⟨h0, -⟩ := pMT_bounds hinp hr hk hsite hreg hpk hF hR a i
    set W := wSl r a
    have hWleft : 0 ≤ W.leftEnd := W.hLeft
    have hWl1 : W.leftEnd ≤ 1 := W.hLe.trans W.hRight
    have htle := pMT_le_W hinp hr hk hsite hreg hpk hF hR a i
    have htle1 : pMT inp hk r pk Rp a i ≤ (V (inp.reader i)).val (Set.Icc W.leftEnd 1) := by
      refine htle.trans ((V (inp.reader i)).val_mono fun x hx => ⟨hx.1.le, hx.2.trans W.hRight⟩)
    have h3 : RWTree.Spec V (PReadOK inp V hk r pk Rp a i) (1 + (1 + 1))
        (pRead inp hk r pk Rp a i) := by
      unfold pRead
      refine (RWTree.Spec.askCut (inp.reader i) hWleft hWl1 h0 htle1).bind fun x hx => ?_
      refine (readSlotIn_spec V _ _).bind fun cPe hcPe => ?_
      refine (readSlotIn_spec V _ _).map fun cW hcW => ?_
      exact ⟨hx.1, hx.2.1, hx.2.2, hcPe, hcW⟩
    exact h3.mono_budget (by norm_num)
  have hrow : ∀ a, RWTree.Spec V (fun v => ∀ i, PReadOK inp V hk r pk Rp a i (v i)) (3 * k)
      (runFin k fun i => pRead inp hk r pk Rp a i) := by
    intro a
    have := spec_runFin (V := V) k (fun i o => PReadOK inp V hk r pk Rp a i o) (fun _ => 3) _
      (hinner a)
    simpa [mul_comm] using this
  have h2 := spec_runFin (V := V) 2
    (fun a (v : Fin k → ℝ × ℝ × ℝ) => ∀ i, PReadOK inp V hk r pk Rp a i (v i)) (fun _ => 3 * k)
    _ hrow
  refine h2.mono_budget ?_
  simp
  omega

/-- **A prefix that the child's reader values above `τ₀ / 2` of `W_a` is a discrepancy** between
row `i` and the child's representative of `i`. -/
theorem pDisc_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) {Rp : Fin 2 → LayRec k} (hR : RecsOK inp V hk r pk Rp) {a : Fin 2} {i : Fin k}
    {o : ℝ × ℝ × ℝ} (ho : PReadOK inp V hk r pk Rp a i o)
    (hlt : tau_0_tol TK.T_trial k / 2 * o.2.2 < o.2.1) :
    (EnclosedLevelOutcome.discrepancy ((wSl r a).prefixAt o.1) i
      (OracleDenseSmallEPay.zRep r.v2 a i) : EnclosedLevelOutcome k).Sem C_w V inp := by
  set D := (wSl r a).prefixAt o.1 with hD_def
  set i₂ := OracleDenseSmallEPay.zRep r.v2 a i with hi₂_def
  refine ⟨?_, ?_⟩
  · have h1 : D.toSet ⊆ (wSl r a).toSet := CakeSlot.prefixAt_subset _ _
    have h2 := (hr.v2.st_valid.cover a).rest_subset
    rw [TK.slotListSet_cons] at h2
    exact h1.trans (Set.subset_union_left.trans h2)
  · rw [OracleDenseAuditF5.disc_eq]
    have hDi : inp.mval V i D.toSet = pMT inp hk r pk Rp a i :=
      ppe_val hinp hr hk hsite hreg hpk hF hR ho
    have hrd : inp.reader i₂ = crdR r a i := OracleDenseSmallEPay.zRep_reader hr.v2 a i
    have hDi₂ : inp.mval V i₂ D.toSet = o.2.1 := by
      unfold EnclosedLevelInput.mval; rw [hrd]; exact ho.2.2.2.1.symm
    have hWi₂ : o.2.2 = inp.mval V i₂ (wSl r a).toSet := by
      unfold EnclosedLevelInput.mval; rw [hrd]; exact ho.2.2.2.2
    have hss := wSl_share hr a i₂
    have hsh := pMT_share hinp hr hk hsite hreg hpk hF hR a i
    have hwi := hinp.mval_pos i
    have hwi₂ := hinp.mval_pos i₂
    have hF0 := (OracleDenseAuditF5.Fm_pos hk).le
    rw [OracleDenseSmallEPay.tau_eq] at hlt
    have hτ0 := (ypow_pos hk 35).le
    set C := OracleDenseAuditF5.Fm k / (200 * k * OracleDenseF1Transfer.KtaxF k) +
      2 * (k * faceGap k + ypow k 7000) with hC
    have hsi : inp.mval V i D.toSet / inp.mval V i inp.W_slot.toSet ≤ C := by
      rw [hDi, div_le_iff₀ hwi]; exact hsh
    have hsi₂ : ypow k 35 * (OracleDenseAuditF5.Fm k / 2) / 2 ≤
        inp.mval V i₂ D.toSet / inp.mval V i₂ inp.W_slot.toSet := by
      rw [le_div_iff₀ hwi₂, hDi₂]
      have h3 : ypow k 35 / 2 * (OracleDenseAuditF5.Fm k / 2 * inp.mval V i₂ inp.W_slot.toSet) ≤
          ypow k 35 / 2 * o.2.2 := by
        rw [hWi₂]; exact mul_le_mul_of_nonneg_left hss (by positivity)
      nlinarith
    have hgap := pdisc_gap hk
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [← hC] at hgap
    linarith

/-- The pieces of a layout cost few readings: `4` per title and reader class, the arms at their
titles, and the depot's further pieces. -/
lemma sum_reps_placed_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2) :
    ∑ t, (readerReps inp t).card * ((r.v2.st.layout a).placed t).length ≤
      7 * k + 5 * inp.activeEdges.card + 2 * (k * mS inp) := by
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have h1 := sum_readerReps_le (inp := inp)
  have h3 := k_mul_card_depot₀ (inp := inp) hk1
  have hsm := OracleDensePrelimV2.mS_small hinp
  have hdl := hr.v2.depT_len
  have hPm := hr.v2.P_m
  have hPml := hr.v2.P_m_le
  have hmS : r.v2.P.m = mS inp := by
    unfold mS; rw [← hPm]; omega
  have hnf : r.v2.lay.S.numForeground ≤ mS inp := (nf_le_m hr.v2.stock_valid).trans (le_of_eq hmS)
  have hrk : ∀ t, (readerReps inp t).card ≤ k := fun t => by
    have := Finset.card_le_univ (readerReps inp t); simpa using this
  have hd : r.v2.lay.d = depot₀ inp := hr.v2.lay_d
  have e : ∀ t, ((r.v2.st.layout a).placed t).length =
      4 + nArmOf r.v2.lay.site (depot₀ inp) t +
        (if t = depot₀ inp then 6 + r.v2.lay.depT.length else 0) := by
    intro t
    rw [hr.v2.placed_eq a t]
    unfold OracleDensePrelimV2.placedL
    rw [List.length_map, OracleDensePrelimV2.length_placedT, hd]
  simp only [e, mul_add, Finset.sum_add_distrib]
  have hA : ∑ t, (readerReps inp t).card * nArmOf r.v2.lay.site (depot₀ inp) t ≤
      k * (2 * r.v2.lay.S.numForeground) := by
    calc ∑ t, (readerReps inp t).card * nArmOf r.v2.lay.site (depot₀ inp) t
        ≤ ∑ t, k * nArmOf r.v2.lay.site (depot₀ inp) t := Finset.sum_le_sum fun t _ =>
          Nat.mul_le_mul_right _ (hrk t)
      _ = k * (2 * r.v2.lay.S.numForeground) := by rw [← Finset.mul_sum, sum_nArmOf]
  have hD : ∑ t, (readerReps inp t).card *
      (if t = depot₀ inp then 6 + r.v2.lay.depT.length else 0) ≤
      2 * k + inp.activeEdges.card := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc (readerReps inp (depot₀ inp)).card * (6 + r.v2.lay.depT.length)
        ≤ (readerReps inp (depot₀ inp)).card * k := Nat.mul_le_mul_left _ (by omega)
      _ = k * (readerReps inp (depot₀ inp)).card := by ring
      _ ≤ 2 * k + inp.activeEdges.card := h3
  have h4 : ∑ t, (readerReps inp t).card * 4 = 4 * ∑ t, (readerReps inp t).card := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have hkm : k * (2 * r.v2.lay.S.numForeground) ≤ 2 * (k * mS inp) := by
    have := Nat.mul_le_mul_left k hnf; nlinarith
  omega

/-- The constant of the posting budget. -/
noncomputable def C_w_post : ℝ := 60000000000

/-- **The queries of the posting stage** fit `1/64` of the level budget for `C_w ≥ C_w_post`. -/
lemma post_cost_le {C_w : ℝ} (hCw : C_w_post ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) {q : ℕ}
    (hq : q ≤ (∑ a : Fin 2, layoutBudget (postInp inp hk r pk) r.v2.full.sv r.v2.full.M
      (r.v2.st.layout a).placed) + 6 * k) :
    (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 : (1 : ℝ) ≤ A := OracleDenseF1Complete.one_le_A hinp
  have hkA : (k : ℝ) ≤ A := OracleDenseF1Complete.k_le_A hinp
  have hact : (inp.activeEdges.card : ℝ) ≤ 601 * A := OracleDenseF1Complete.active_le_A hinp
  have hkm : ((k * mS inp : ℕ) : ℝ) ≤ 2 * A := k_mul_mS_le hinp hdense
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hkd : ((k * dLev inp : ℕ) : ℝ) ≤ A := by
    have h1 := kd_le (inp := inp) hinp.k_le
    have h2 := budgetA_succ_le K (inp.j - 1)
    rw [Nat.sub_add_cancel hj1] at h2
    linarith
  have hlay : ∀ a, layoutBudget (postInp inp hk r pk) r.v2.full.sv r.v2.full.M
      (r.v2.st.layout a).placed ≤
      15 * k + 7 * inp.activeEdges.card + 2 * (k * mS inp) + 2 * (k * dLev inp) := by
    intro a
    unfold layoutBudget
    have h0 := sum_reps_placed_post hinp hr a
    have hs := sum_auditPairs (postInp inp hk r pk)
      (fun l => ((r.v2.st.layout a).placed l).length)
    have hex := exactList_length_le (postInp inp hk r pk) r.v2.full.sv r.v2.full.M
    have e1 : (postInp inp hk r pk).activeEdges = inp.activeEdges := rfl
    have e2 : dLev (postInp inp hk r pk) = dLev inp := rfl
    rw [e1, e2] at hex
    have e3 : ∑ l, (readerReps (postInp inp hk r pk) l).card * ((r.v2.st.layout a).placed l).length =
        ∑ l, (readerReps inp l).card * ((r.v2.st.layout a).placed l).length := rfl
    rw [e3] at hs
    omega
  have hq' : q ≤ 2 * (15 * k + 7 * inp.activeEdges.card + 2 * (k * mS inp) +
      2 * (k * dLev inp)) + 6 * k := by
    rw [Fin.sum_univ_two] at hq
    have := hlay 0; have := hlay 1
    omega
  have hqR : (q : ℝ) ≤ 36 * (k : ℝ) + 14 * (inp.activeEdges.card : ℝ) +
      4 * ((k * mS inp : ℕ) : ℝ) + 4 * ((k * dLev inp : ℕ) : ℝ) := by
    have : (q : ℝ) ≤ ((2 * (15 * k + 7 * inp.activeEdges.card + 2 * (k * mS inp) +
        2 * (k * dLev inp)) + 6 * k : ℕ) : ℝ) := by exact_mod_cast hq'
    push_cast at this ⊢
    linarith
  have hbud : 8466 * A ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    rw [levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    unfold C_w_post at hCw
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  nlinarith

/-- What the posting stage returns: a verified outcome with the guarantee of the audit, or a
posted state and extension with `PostedExt.Valid`. -/
def PostStagePost (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) :
    EnclosedLevelOutcome k ⊕ (DensePrelimState n K k × PostedExt n K k) → Prop
  | .inl out => AuditPost C_w V inp blk out
  | .inr (st, extP) => ∀ hk : 1 ≤ k, extP.Valid j₀ V inp hk r pk st

/-- **The posting stage** (`postStage_spec`). Within `1/64` of the level budget for
`C_w ≥ C_w_post`, it returns a verified discrepancy (a face, or a prefix that a child's reader
overvalues), or a posted state and extension with `PostedExt.Valid`. -/
theorem postStage_spec {C_w : ℝ} (hCw : C_w_post ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hent : ∀ hk : 1 ≤ k, PostedEntrance inp V hk r pk)
    (hzM : ∀ a, (r.v2.st.layout a).child.M₀ = r.v2.full.M) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      PostStagePost C_w j₀ V inp blk r pk o) (postStage inp r pk) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hL0 : 0 ≤ levelWorkBudget C_w K inp.j :=
    levelWorkBudget_nonneg (le_trans (by unfold C_w_post; norm_num) hCw) K inp.j
  unfold postStage
  rw [dite_eq_left hk]
  split_ifs with hf
  · -- a failed face test
    refine .pure ⟨by simp only [CharP.cast_eq_zero]; linarith, ?_⟩
    have hsem := faceDisc_sem (C_w := C_w) hinp hr hf.choose_spec.choose_spec
    refine ⟨hsem, ?_, fun acct kind h => ?_⟩
    · unfold faceDisc
      split_ifs
      · exact OracleDenseBlockPrelim.denseOutFrag2_discrepancy _ _ _ _ _ _ _ _
      · exact OracleDenseBlockPrelim.denseOutFrag2_discrepancy _ _ _ _ _ _ _ _
    · unfold faceDisc at h
      split_ifs at h
  · have hF : FacesOK r := fun i s => by
      push Not at hf
      exact hf i s
    have hP := postInp_valid hinp hk (hent hk)
    have hW : ∀ a i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
      fun a i => wSl_pos hinp hr a i
    have hRS := spec_runFin (V := V) 2
      (fun a R => LayRec.Valid (postInp inp hk r pk) V r.v2.full.sv r.v2.full.M (wSl r a)
          (r.v2.st.layout a).placed (fakeR V (postInp inp hk r pk) (wSl r a) R) ∧
        CrdOK V (postInp inp hk r pk) r.v2.full.sv r.v2.full.M (wSl r a) (crdR r a) R)
      (fun a => layoutBudget (postInp inp hk r pk) r.v2.full.sv r.v2.full.M
        (r.v2.st.layout a).placed)
      _ (fun a => postLayTree_spec V r.v2.full.sv r.v2.full.M (wSl r a)
        (r.v2.st.layout a).placed (crdR r a) (hW a))
    refine (SpecDep.of_spec hRS).bind fun Rp m₁ ⟨hR, hm₁⟩ => ?_
    refine (SpecDep.of_spec (pReads_spec hinp hr hk hsite hreg hpk.toValid hF hR)).map
      fun rd m₂ ⟨hrd, hm₂⟩ => ⟨?_, ?_⟩
    · have := post_cost_le (pk := pk) hCw hinp hdense hr hk (q := m₁ + m₂) (by omega)
      push_cast at this ⊢
      linarith
    · split_ifs with h
      · set a := h.choose
        set i := h.choose_spec.choose
        have hlt : tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 < (rd a i).2.1 :=
          h.choose_spec.choose_spec
        exact ⟨pDisc_sem hinp hr hk hsite hreg hpk.toValid hF hR (hrd a i) hlt,
          OracleDenseBlockPrelim.denseOutFrag2_discrepancy _ _ _ _ _ _ _ _,
          fun acct kind h => by cases h⟩
      · push Not at h
        intro hk'
        obtain ⟨hst, hext⟩ := pState_valid hk hinp hr hsite hreg hpk.toValid hF hP hzM hR hrd h
        refine ⟨hF, hP, hst, hext, fun a i => ⟨pLMax inp hk r pk Rp a i,
          (pLMax_spec (pk := pk) (Rp := Rp) hr hk a i).1, ?_⟩, fun i => rfl, ?_, ?_,
          fun a => rfl, fun a => hzM a⟩
        · show pDebits inp hk r pk Rp rd a i (pLMax inp hk r pk Rp a i) = []
          unfold pDebits; simp
        · refine ⟨fun a => rfl, fun a => rfl, fun a => rfl, fun a => rfl,
            fun a => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun i => ?_⟩
          have h1 := hext.bErr_le i
          have hKt : (pExt inp hk r pk Rp rd).K_tax = OracleDenseF1Transfer.KtaxF k :=
            hr.v2.ext_stock.2.2.2.2
          rw [hKt] at h1
          have h1 : OracleDenseF1Transfer.KtaxF k * (pState inp hk r pk Rp rd).bErr i ≤
              F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet := h1
          have hFs : F_slot k = OracleDenseAuditF5.Fm k := by
            rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
          rw [hFs, ← hr.v2.sv_eq] at h1
          show _ ≤ _
          calc OracleDenseF1Transfer.KtaxF k * (pState inp hk r pk Rp rd).bErr i
              ≤ OracleDenseAuditF5.Fm k / (200 * k) * r.v2.full.sv i := h1
            _ = OracleDenseAuditF5.Fm k * r.v2.full.sv i / (200 * k) := by ring
        · intro a x y hxy
          exact hr.coarse a x y hxy

end PostStage

/-! ## Part 6: The covers of a stopped posted layout

After the children stop, the last child's held chart `E` and the reserve `C_0` are what the recut
grants of layout `a` leave of the working slot. We move `E` to the depot to get the cover around
`C_0` that the unfunded exit needs (`C0CoverP` with the further pieces `parkE`), and we take the
pieces of `E` out of the fixed pieces to get the decomposition of the working slot outside `E` and
`C_0`, which gives the cover of the awarded holdings with `E` held (`awCoverNb`). -/

section Covers

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- **Moving held slots to one title** keeps a cover. -/
theorem slotCover_moveTo {W : CakeSlot} {g : Fin k → List CakeSlot} {A B : List CakeSlot}
    (l₀ : Fin k) (h : SlotCover W g (A ++ B)) :
    SlotCover W (fun l => g l ++ if l = l₀ then A else []) B := by
  classical
  have hAB := h.rest_pw
  obtain ⟨hA, hB, hAB'⟩ := List.pairwise_append.mp hAB
  have hgA : ∀ l, Disjoint (TK.slotListSet (g l)) (TK.slotListSet A) := fun l =>
    (h.grants_rest_disj l).mono_right (by rw [TK.slotListSet_append]; exact Set.subset_union_left)
  have hgB : ∀ l, Disjoint (TK.slotListSet (g l)) (TK.slotListSet B) := fun l =>
    (h.grants_rest_disj l).mono_right (by rw [TK.slotListSet_append]; exact Set.subset_union_right)
  have hABd : Disjoint (TK.slotListSet A) (TK.slotListSet B) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨S, hS, hzS⟩ := mem_sls.mp hzA
    obtain ⟨T, hT, hzT⟩ := mem_sls.mp hzB
    exact Set.disjoint_left.mp (hAB' S hS T hT) hzS hzT
  have hset : ∀ l, TK.slotListSet (g l ++ if l = l₀ then A else []) =
      TK.slotListSet (g l) ∪ (if l = l₀ then TK.slotListSet A else ∅) := by
    intro l
    rw [TK.slotListSet_append]
    split_ifs <;> simp
  refine ⟨fun l => ?_, hB, fun l₁ l₂ hne => ?_, fun l => ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨h.grants_pw l, ?_, fun S hS T hT => ?_⟩
    · split_ifs
      · exact hA
      · exact List.Pairwise.nil
    · split_ifs at hT
      · exact (hgA l).mono (mem_slotListSet hS) (mem_slotListSet hT)
      · cases hT
  · dsimp only
    rw [hset, hset]
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨h.grants_disj hne, ?_⟩,
      Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · split_ifs
      · exact hgA l₁
      · exact Set.disjoint_empty _
    · split_ifs
      · exact (hgA l₂).symm
      · exact Set.empty_disjoint _
    · split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
  · rw [hset]
    refine Set.disjoint_union_left.mpr ⟨hgB l, ?_⟩
    split_ifs
    · exact hABd
    · exact Set.empty_disjoint _
  · have hc := h.cover
    rw [TK.slotListSet_append] at hc
    rw [← hc]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, hset]
    constructor
    · rintro (⟨l, hl | hl⟩ | hz)
      · exact Or.inl ⟨l, hl⟩
      · split_ifs at hl
        · exact Or.inr (Or.inl hl)
        · exact absurd hl (Set.notMem_empty z)
      · exact Or.inr (Or.inr hz)
    · rintro (⟨l, hl⟩ | hz | hz)
      · exact Or.inl ⟨l, Or.inl hl⟩
      · exact Or.inl ⟨l₀, Or.inr (by rw [ite_eq_left rfl]; exact hz)⟩
      · exact Or.inr hz

/-- **Taking further pieces out of the fixed pieces** keeps a decomposition of the rest. -/
theorem piecesValid_remove {ι : Type} {O : Set ℝ} {base base' extra : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hP : OracleLastStep2.PiecesValid O base piece)
    (hb : ∀ t, base t = base' t ++ extra t) :
    OracleLastStep2.PiecesValid (O \ ⋃ t, TK.slotListSet (extra t)) base' piece := by
  have hsub : ∀ t, TK.slotListSet (base' t) ⊆ TK.slotListSet (base t) := fun t => by
    rw [hb t, TK.slotListSet_append]; exact Set.subset_union_left
  have hsubE : ∀ t, TK.slotListSet (extra t) ⊆ TK.slotListSet (base t) := fun t => by
    rw [hb t, TK.slotListSet_append]; exact Set.subset_union_right
  have hown : ∀ t, Disjoint (TK.slotListSet (base' t)) (TK.slotListSet (extra t)) := fun t => by
    have h := hP.base_disj t
    rw [hb t] at h
    obtain ⟨-, -, hx⟩ := List.pairwise_append.mp h
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
    obtain ⟨T, hT, hzT⟩ := mem_sls.mp hz'
    exact Set.disjoint_left.mp (hx S hS T hT) hzS hzT
  have hbO : ∀ t, TK.slotListSet (base t) ⊆ O := fun t => by
    rw [← hP.cover]
    exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun t => TK.slotListSet (base t)) t) _
  refine ⟨fun t => ?_, fun t₁ t₂ hne => (hP.base_cross hne).mono (hsub t₁) (hsub t₂),
    hP.piece_disj, hP.piece_cross, fun t i => (hP.base_piece t i).mono_left (hsub t), ?_⟩
  · have h := hP.base_disj t
    rw [hb t] at h
    exact (List.pairwise_append.mp h).1
  · ext z
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, not_exists]
    constructor
    · rintro (⟨t, hz⟩ | ⟨i, hz⟩)
      · refine ⟨hbO t (hsub t hz), fun t' hz' => ?_⟩
        by_cases ht : t = t'
        · subst ht; exact Set.disjoint_left.mp (hown t) hz hz'
        · exact Set.disjoint_left.mp (hP.base_cross ht) (hsub t hz) (hsubE t' hz')
      · have hzO : z ∈ O := by
          rw [← hP.cover]
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, hz⟩)
        refine ⟨hzO, fun t' hz' => ?_⟩
        exact Set.disjoint_left.mp (hP.base_piece t' i) (hsubE t' hz') hz
    · rintro ⟨hzO, hnE⟩
      rw [← hP.cover] at hzO
      rcases hzO with hzb | hzp
      · obtain ⟨t, hz⟩ := Set.mem_iUnion.mp hzb
        rw [hb t, TK.slotListSet_append] at hz
        rcases hz with hz | hz
        · exact Or.inl ⟨t, hz⟩
        · exact absurd hz (hnE t)
      · obtain ⟨i, hz⟩ := Set.mem_iUnion.mp hzp
        exact Or.inr ⟨i, hz⟩

end Covers

section StoppedCovers

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid outRest)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (layReserve)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

variable (inp) in
/-- **The data of a stopped layout `a`**: its recut grants and further pieces `Xe`, with an empty
account and no threshold. -/
def layX (a : Fin 2) (cg Xe : Fin k → List CakeSlot) : CalExitIn n K k :=
  ⟨a, cg, Xe, ⟨fun _ => [], [], inp.G, inp.M₀⟩, 0⟩

/-- **The covers of a stopped layout.** With the last child's held chart `E` parked at the depot,
the layout's pieces and the recut grants cover the working slot around `C_0`; with `E` held, they
decompose the working slot outside `E` and `C_0`. -/
theorem stopped_covers (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) {st : DensePrelimState n K k}
    (hsame : OracleDenseF5ProbeBridge.SamePhys r.v2 st) (a : Fin 2) {cg : Fin k → List CakeSlot}
    {E : List (TK.WeightedSlot (Fin k))}
    (hcov : SlotCover inp.W_slot (intactGrants st a cg)
      (E.map TK.WeightedSlot.slot ++ (layReserve st a).toList)) :
    SlotCover inp.W_slot (fun l => placedL r.v2.lay a l ++
        (cg l ++ OracleDenseFineNeutralPass.parkE inp (fun _ => []) E l)) [r.v2.lay.S.C0] ∧
      OracleLastStep2.PiecesValid
        (inp.W_slot.toSet \ (TK.slotListSet (E.map TK.WeightedSlot.slot) ∪ r.v2.lay.S.C0.toSet))
        (calBase r (layX inp a cg (fun _ => [])))
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) ∧
      (E.map TK.WeightedSlot.slot).Pairwise (fun S T => Disjoint S.toSet T.toSet) ∧
      TK.slotListSet (E.map TK.WeightedSlot.slot) ⊆ inp.W_slot.toSet ∧
      Disjoint (TK.slotListSet (E.map TK.WeightedSlot.slot)) r.v2.lay.S.C0.toSet := by
  classical
  have hres : layReserve st a = some r.v2.lay.S.C0 := by
    rw [hsame.layRes a]; exact OracleDenseFineNeutralPosted.layReserve_fine hr hreg.1 a
  rw [hres] at hcov
  have hcov' : SlotCover inp.W_slot (fun l => placedL r.v2.lay a l ++ cg l)
      (E.map TK.WeightedSlot.slot ++ [r.v2.lay.S.C0]) := by
    have e : intactGrants st a cg = fun l => placedL r.v2.lay a l ++ cg l := by
      funext l; unfold intactGrants; rw [hsame.placed a, hr.v2.placed_eq a l]
    rw [e] at hcov
    exact hcov
  have hpark := slotCover_moveTo (depot₀ inp) hcov'
  have epk : (fun l => (placedL r.v2.lay a l ++ cg l) ++
      if l = depot₀ inp then E.map TK.WeightedSlot.slot else []) =
      fun l => placedL r.v2.lay a l ++
        (cg l ++ OracleDenseFineNeutralPass.parkE inp (fun _ => []) E l) := by
    funext l
    unfold OracleDenseFineNeutralPass.parkE
    by_cases hl : l = depot₀ inp
    · subst hl; simp
    · rw [ite_eq_right hl, ite_eq_right (Ne.symm hl)]; simp
  rw [epk] at hpark
  -- the pieces around `C_0` with `E` parked, and then without `E`
  have hP0 : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet)
      (calBase r (layX inp a cg (OracleDenseFineNeutralPass.parkE inp (fun _ => []) E)))
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
    have hcovX : SlotCover inp.W_slot
        (c0Acct inp r (layX inp a cg (OracleDenseFineNeutralPass.parkE inp (fun _ => []) E))).grants
        ((c0Acct inp r (layX inp a cg
          (OracleDenseFineNeutralPass.parkE inp (fun _ => []) E))).E.map TK.WeightedSlot.slot) := by
      show SlotCover inp.W_slot _ [r.v2.lay.S.C0]
      exact hpark
    exact calPieces_of_acct (X := ⟨a, cg, OracleDenseFineNeutralPass.parkE inp (fun _ => []) E,
      c0Acct inp r (layX inp a cg (OracleDenseFineNeutralPass.parkE inp (fun _ => []) E)), 0⟩)
      hcovX (OracleDenseG3Restore.wslotSet_plain _) rfl
  have hrm := piecesValid_remove (extra := fun l => if depot₀ inp = l then
      E.map TK.WeightedSlot.slot else []) hP0 (fun l => by
    show placedNoArms r.v2.lay a l ++ (cg l ++ ([] ++ _)) =
      (placedNoArms r.v2.lay a l ++ (cg l ++ [])) ++ _
    simp)
  have hU : (⋃ l, TK.slotListSet (if depot₀ inp = l then E.map TK.WeightedSlot.slot else [])) =
      TK.slotListSet (E.map TK.WeightedSlot.slot) := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hz⟩
      split_ifs at hz
      · exact hz
      · simp at hz
    · intro hz
      exact ⟨depot₀ inp, by rw [ite_eq_left rfl]; exact hz⟩
  rw [hU] at hrm
  have hset : (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) \
      TK.slotListSet (E.map TK.WeightedSlot.slot) =
      inp.W_slot.toSet \ (TK.slotListSet (E.map TK.WeightedSlot.slot) ∪ r.v2.lay.S.C0.toSet) := by
    ext z; simp only [Set.mem_sdiff, Set.mem_union]; tauto
  rw [hset] at hrm
  have hpw := hcov'.rest_pw
  obtain ⟨hE, -, hEC⟩ := List.pairwise_append.mp hpw
  have hsub := hcov'.rest_subset
  rw [TK.slotListSet_append] at hsub
  refine ⟨hpark, hrm, hE, fun z hz => hsub (Or.inl hz), ?_⟩
  rw [Set.disjoint_left]
  intro z hz hzC
  obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
  exact Set.disjoint_left.mp (hEC S hS r.v2.lay.S.C0 (List.mem_singleton_self _)) hzS hzC

end StoppedCovers

/-! ## Part 7: The audit and the probe on the posted layouts

After the children of both posted layouts stop, we lift a discrepancy of a last child, recut both
layouts, and run the restoration of Appendix G.3 on the awarded holdings, which this module takes
as a given stage (`PostRestore`). If no stage returns an outcome, the probe of Section F.5 runs on
the posted input (`OracleDenseF5Probe.runF5RecutProbe`). Its demands and witnesses read the
children's posted debits, and its shortfall bound is a bound on the posted table `postT`
(`postInp_effScore`). By `awNb_short` it bounds the awarded holdings with the held chart as well. -/

section AuditProbe

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def HeldOK effScoreOf optSet)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol BankOK firstDisc
  checkDisc)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift KeepFails RecutOK ChildrenOK
  recutLayout)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (liftRecordDiscrepancy layReserve)
open LeanCubic.UpperBound.OracleDenseF5Probe (runF5RecutProbe SignedRecutWit C_probe xiTol
  ProbeHyp C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch recHeld_of recMatch_of)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

/-! ### The posted input runs the call's stages -/

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- A layout record of the call is a layout record of the posted input. -/
lemma layoutRecord_post (hk : 1 ≤ k) {c : EnclosedLevelInput n K k} {steps : List (ChildStep n K k)}
    (h : LayoutRecord.Valid C_w j₀ V inp c steps) :
    LayoutRecord.Valid C_w j₀ V (postInp inp hk r pk) c steps :=
  ⟨h.head, h.chained, h.valid, h.length_le, h.stopped⟩

/-- **A lifted discrepancy has the guarantee of the audit**, and a failed lift is a tiny tail, on a
state whose extension belongs to the posted input. -/
theorem liftP_post (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (hP : (postInp inp hk r pk).Valid j₀ V)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V (postInp inp hk r pk) st ext) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    SpecDep V (fun o q => (q : ℝ) ≤ 3 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧ (o = none → NoLift V inp steps))
      (liftRecordDiscrepancy inp steps) := by
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hnone : RWTree.Spec V (fun o => o = none → NoLift V inp steps) (3 * k)
      (liftRecordDiscrepancy inp steps) := by
    by_cases h : NoLift V inp steps
    · refine (OracleDenseG3F5Bridge.liftRecordDiscrepancy_spec (C_w := C_w) hinp hst a
        hrec).mono_post ?_
      intro _ _ _
      exact h
    · unfold NoLift at h
      push Not at h
      obtain ⟨t, ht, D, i₁, i₂, hout, hnot⟩ := h
      rcases OracleDenseF1Transfer.liftRecordDiscrepancy_or_tinyTail hP (st_valid_postInp hk hst)
          hext a (layoutRecord_post hk hrec) ht hout with hs | htt
      · have hs' : RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp steps) := hs
        exact hs'.mono_post fun o ho hnone => by rw [hnone] at ho; cases ho
      · exact absurd htt.2 (hnot htt.1)
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (OracleDenseNarrowPay.spec_and_leaves
    (OracleDenseG3F5Bridge.liftRecordDiscrepancy_spec hinp hst a hrec)
      (OracleDenseF1Complete.leaves_liftRecordDiscrepancy inp steps)) hnone)).mono
    fun o q ⟨⟨⟨hsem, hsh⟩, hnl⟩, hq⟩ => ⟨?_, fun out hout => ?_, hnl⟩
  · have : (q : ℝ) ≤ 3 * k := by exact_mod_cast hq
    linarith
  · obtain ⟨hg, hE⟩ := hsh out hout
    refine ⟨hsem out hout, OracleDenseF1Complete.outFrag2_of_nil K inp.j inp.G inp.reader blk hg,
      fun acct kind h => ?_⟩
    rw [hE acct kind h]
    exact le_trans (by norm_num) (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)

/-- The returned outcomes of the candidates' checks are discrepancies. -/
lemma leaves_firstDisc (inp : EnclosedLevelInput n K k) :
    ∀ cs : List (CakeSlot × Fin k × Fin k), Leaves (fun o => ∀ out, o = some out →
      ∃ D i₁ i₂, out = EnclosedLevelOutcome.discrepancy D i₁ i₂) (firstDisc inp cs)
  | [] => .pure fun out h => by cases h
  | c :: cs => by
      unfold firstDisc
      have hc : Leaves (fun o => ∀ out, o = some out →
          ∃ D i₁ i₂, out = EnclosedLevelOutcome.discrepancy D i₁ i₂)
          (checkDisc inp c.1 c.2.1 c.2.2) := by
        unfold checkDisc
        refine (Leaves.triv _).bind fun fD _ => (Leaves.triv _).map fun fW _ => ?_
        intro out hout
        split_ifs at hout
        exact ⟨c.1, c.2.1, c.2.2, (Option.some.inj hout).symm⟩
      refine hc.bind fun o ho => ?_
      cases o with
      | some out => exact .pure fun out' h => ho out' h
      | none => exact leaves_firstDisc inp cs

/-- **The probe returns only discrepancies.** -/
lemma leaves_probe (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spare : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    Leaves (fun o => ∀ out, o = Sum.inl out → ∃ D i₁ i₂, out = EnclosedLevelOutcome.discrepancy D i₁ i₂)
      (runF5RecutProbe inp st ext spare steps recut) := by
  unfold runF5RecutProbe
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (leaves_firstDisc inp _).map fun o ho => ?_
  intro out hout
  cases o with
  | none => cases hout
  | some out' =>
      have e : out' = out := by simpa using hout
      subst e
      exact ho _ rfl

/-! ### The restoration, as a given stage -/

/-- **The restoration on the awarded holdings** (Appendix G.3), which this module takes as given:
for layout `a` with its records and recut grants, a verified outcome or nothing. -/
structure PostRestore (n K k : ℕ) where
  run : Fin 2 → List (ChildStep n K k) → (Fin k → List CakeSlot) →
    RWTree n (Option (EnclosedLevelOutcome k))

/-- **What we ask of the restoration**: within `b` of the level budget, an outcome with the guarantee
of the audit, or nothing, and then the kept outcome of the layout fails the checks of the
restoration on the posted table (`KeepFails` of the posted input), which the probe needs. -/
def PostRestore.Valid (b C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (R : PostRestore n K k) : Prop :=
  ∀ a steps recut, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps →
    RecutOK V st blk a steps recut → NoLift V inp steps →
    SpecDep V (fun o q => (q : ℝ) ≤ b * levelWorkBudget C_w K inp.j ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
      (o = none → KeepFails V (postInp inp hk r pk) st a steps recut)) (R.run a steps recut)

/-! ### The data and the guarantee of the probe on the posted layouts -/

/-- **The data of the probe on the posted layouts**: the recut grants of both layouts, the rows'
signed transfer demands and their witnesses. -/
structure PostedProbeData (n K k : ℕ) where
  recut : Fin 2 → Fin k → List CakeSlot
  D_tr : Fin k → ℝ
  wit : Fin k → Option (SignedRecutWit k)

/-- **What the audit and the probe guarantee on the posted layouts.**
* The recut grants, failed lifts and failed restorations of both layouts, and the last child's
  account (`recut_ok`, `last`).
* The covers: the layout's pieces and recut grants around `C_0` with the held chart parked at the
  depot (`cover`), and the awarded holdings with the held chart and the reserve `remSlotsNb`
  (`cover_nb`).
* The demands and witnesses of the probe (`D_nonneg`, `D_fit`, `wit_spec`).
* The posted shortfall of the stopped matching with the held chart's refunds (`probe`), and the
  shortfall of the awarded holdings (`awarded`), which exceeds it by the packet error.
* A failed restoration cannot meet the bank bound with small demands (`keepFails_bank`), and nor can
  the held chart with the reserve `remSlotsNb` at twice the bank's coefficient
  (`keepFails_rem`). -/
structure PostedProbeData.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (pd : PostedProbeData n K k) : Prop where
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (pd.recut a) ∧ NoLift V inp (steps a) ∧
    KeepFails V (postInp inp hk r pk) st a (steps a) (pd.recut a)
  last : ∀ a, ∃ t, (steps a).getLast? = some t ∧ HeldOK K inp.j (lastHeld t) ∧
    inp.G.IsPerfectMatching (lastMatch t)
  cover : ∀ a, OracleDenseFineNeutralPass.C0CoverP C_w j₀ V inp blk r
    (layX inp a (pd.recut a) (OracleDenseFineNeutralPass.parkE inp (fun _ => []) (recHeld (steps a))))
  cover_nb : ∀ a, SlotCover inp.W_slot
    (awHoldNb inp hk r pk (layX inp a (pd.recut a) (fun _ => [])) (recMatch inp.M₀ (steps a)))
    ((recHeld (steps a)).map TK.WeightedSlot.slot ++
      remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
  D_nonneg : ∀ i, 0 ≤ pd.D_tr i
  D_fit : ∀ i, OracleDenseF1Transfer.KtaxF k * pd.D_tr i ≤
    OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < pd.D_tr i → ∃ w, pd.wit i = some w ∧ w.r_other = rch st w.lay i ∧
    inp.reader w.r_other ≠ inp.reader i ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost r.v2 w.lay).toSet ∧
    Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    pd.D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  probe : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (fun a' l => postT V inp hk r pk a (pd.recut a) (fun _ => []) a' l +
      TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + pd.D_tr i
  awarded : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp
        (awHoldNb inp hk r pk (layX inp a (pd.recut a) (fun _ => [])) (recMatch inp.M₀ (steps a)))
        (lastHeld t)) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + pd.D_tr i +
      2 * (k * eBack k) * listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
  keepFails_bank : ∀ a t, (steps a).getLast? = some t → BankOK V inp st a t →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + pd.D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False
  keepFails_rem : ∀ a t, (steps a).getLast? = some t →
    (∀ i, 2 * ypow k 2000 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
      listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) ≤
        TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + pd.D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

end AuditProbe

section AuditProbeRun

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def HeldOK effScoreOf optSet)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol BankOK)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift KeepFails RecutOK ChildrenOK
  recutLayout recutLayout_spec recutLayout_cost_le)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (liftRecordDiscrepancy layReserve)
open LeanCubic.UpperBound.OracleDenseF5Probe (runF5RecutProbe runF5RecutProbe_spec SignedRecutWit
  C_probe xiTol ProbeHyp C_w_f5_probe RecutProbeRes)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch recHeld_of recMatch_of)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)

variable {n K k : ℕ}

variable (inp : EnclosedLevelInput n K k) in
/-- **The audit and the probe on the posted layouts.** Lift a discrepancy of the last child of
either layout, recut both layouts, restore each layout on its awarded holdings (the given stage
`R`), and run the probe of Section F.5 on the posted input. -/
noncomputable def postAuditAndProbe (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (extP : PostedExt n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (steps : Fin 2 → List (ChildStep n K k)) (R : PostRestore n K k) :
    RWTree n (EnclosedLevelOutcome k ⊕ PostedProbeData n K k) :=
  if hk : 1 ≤ k then
    (liftRecordDiscrepancy inp (steps 0)).bind fun o₀ =>
      match o₀ with
      | some out => .pure (.inl out)
      | none => (liftRecordDiscrepancy inp (steps 1)).bind fun o₁ =>
        match o₁ with
        | some out => .pure (.inl out)
        | none => (runFin 2 fun a => recutLayout st blk a (steps a)).bind fun recut =>
          (R.run 0 (steps 0) (recut 0)).bind fun r₀ =>
            match r₀ with
            | some out => .pure (.inl out)
            | none => (R.run 1 (steps 1) (recut 1)).bind fun r₁ =>
              match r₁ with
              | some out => .pure (.inl out)
              | none =>
                (runF5RecutProbe (postInp inp hk r pk) st extP.ext (spareHost r.v2) steps
                    recut).map fun o =>
                  match o with
                  | .inl out => .inl out
                  | .inr res => .inr ⟨recut, res.D_tr, res.wit⟩
  else .pure (.inl (.discrepancy inp.W_slot inp.r_ref inp.r_ref))

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The guarantee of the probe's result on the posted layouts.** -/
theorem postedProbe_valid (hCw0 : 0 ≤ C_w) (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hE : extP.Valid j₀ V inp hk r pk st) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) {recut : Fin 2 → Fin k → List CakeSlot}
    (hok : ∀ a, RecutOK V st blk a (steps a) (recut a)) (hnl : ∀ a, NoLift V inp (steps a))
    (hkf : ∀ a, KeepFails V (postInp inp hk r pk) st a (steps a) (recut a))
    {res : RecutProbeRes k}
    (hres : res.Valid V (postInp inp hk r pk) st extP.ext (spareHost r.v2) steps recut) :
    PostedProbeData.Valid C_w j₀ V inp blk hk r pk st steps ⟨recut, res.D_tr, res.wit⟩ := by
  classical
  have hP := hE.inp_valid
  have hstP := st_valid_postInp (r := r) (pk := pk) hk hE.st_valid
  have hres1 : ∀ a, (st.layout a).reserve.length ≤ 1 := fun a => hE.same.reserve_le hr.v2 a
  -- the last child's account on the recut grants, for each layout
  have hlast : ∀ a, ∃ t, (steps a).getLast? = some t ∧
      SlotCover inp.W_slot (intactGrants st a (recut a))
        ((lastHeld t).map TK.WeightedSlot.slot ++ (layReserve st a).toList) ∧
      HeldOK K inp.j (lastHeld t) ∧ inp.G.IsPerfectMatching (lastMatch t) := by
    intro a
    obtain ⟨s, rest, hsteps, -⟩ := (hch.record a).head
    obtain ⟨t, ht⟩ : ∃ t, (steps a).getLast? = some t := by
      rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      exact ⟨_, rfl⟩
    have h := OracleDenseF5Recut.last_child_facts hCw0 hP hstP hE.ext_valid a (hres1 a)
      (layoutRecord_post hk (hch.record a)) ht ((hok a).1 t ht)
    exact ⟨t, ht, h⟩
  -- the covers of the awarded holdings
  have hcovs : ∀ a t, (steps a).getLast? = some t →
      SlotCover inp.W_slot (fun l => placedL r.v2.lay a l ++
        ((recut a) l ++ OracleDenseFineNeutralPass.parkE inp (fun _ => []) (lastHeld t) l))
        [r.v2.lay.S.C0] ∧
      OracleLastStep2.PiecesValid
        (inp.W_slot.toSet \
          (TK.slotListSet ((lastHeld t).map TK.WeightedSlot.slot) ∪ r.v2.lay.S.C0.toSet))
        (calBase r (layX inp a (recut a) (fun _ => [])))
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) ∧
      ((lastHeld t).map TK.WeightedSlot.slot).Pairwise (fun S T => Disjoint S.toSet T.toSet) ∧
      TK.slotListSet ((lastHeld t).map TK.WeightedSlot.slot) ⊆ inp.W_slot.toSet ∧
      Disjoint (TK.slotListSet ((lastHeld t).map TK.WeightedSlot.slot)) r.v2.lay.S.C0.toSet := by
    intro a t ht
    obtain ⟨t', ht', hcv, -, -⟩ := hlast a
    rw [ht] at ht'
    cases ht'
    exact stopped_covers hr hreg hE.same a hcv
  have hawc : ∀ a t, (steps a).getLast? = some t →
      SlotCover inp.W_slot (awHoldNb inp hk r pk (layX inp a (recut a) (fun _ => []))
        (recMatch inp.M₀ (steps a)))
        ((lastHeld t).map TK.WeightedSlot.slot ++ remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a))) ∧
      ∃ O, OracleLastStep2.PiecesValid O (awBaseNb inp hk r pk (layX inp a (recut a) (fun _ => []))
        (recMatch inp.M₀ (steps a)))
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
    intro a t ht
    obtain ⟨-, hX, hpw, hW, hH⟩ := hcovs a t ht
    exact ⟨awCoverNb hr hpk.toValid hk hpw hW hH hX _, _, awPiecesNb hr hpk.toValid hk hH hX _⟩
  refine
    { recut_ok := fun a => ⟨hok a, hnl a, hkf a⟩
      last := fun a => by
        obtain ⟨t, ht, -, hH, hM⟩ := hlast a
        exact ⟨t, ht, hH, hM⟩
      cover := fun a => ?_
      cover_nb := fun a => ?_
      D_nonneg := hres.D_nonneg
      D_fit := hres.D_fit
      wit_spec := hres.wit_spec
      probe := fun a t ht i => ?_
      awarded := fun a t ht i => ?_
      keepFails_bank := fun a t ht hb hpos hsm => hres.no_sig_keepFails a t ht hb hpos hsm
      keepFails_rem := fun a t ht hb hpos hsm => ?_ }
  · -- the cover around `C_0` with the held chart at the depot
    obtain ⟨t, ht, -, -, -⟩ := hlast a
    have hcv := (hcovs a t ht).1
    refine ⟨⟨(st.layout a).child, OracleDenseFineRootTail.recutCtxS hE.st_valid hE.coarse hch a
      (hok a)⟩, ?_⟩
    rw [recHeld_of ht]
    exact hcv
  · obtain ⟨t, ht, -, -, -⟩ := hlast a
    rw [recHeld_of ht]
    exact (hawc a t ht).1
  · -- the posted shortfall
    have hb := hres.short_bound a t ht i
    have hpw : ∀ l, OracleLastStep2.SlotsDisjoint ((st.layout a).placed l ++ recut a l) := by
      obtain ⟨t', ht', hcv, -, -⟩ := hlast a
      exact fun l => hcv.grants_pw l
    have e : effScoreOf V (postInp inp hk r pk) (intactGrants st a (recut a)) (lastHeld t) =
        fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
          TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l := by
      funext a' l
      exact postInp_effScore hr hk hE.same a (recut a) hpw (lastHeld t) a' l
    rw [e] at hb
    exact hb
  · -- the awarded shortfall
    obtain ⟨t', ht', -, -, hM⟩ := hlast a
    rw [ht] at ht'
    cases ht'
    have hMt : recMatch inp.M₀ (steps a) = lastMatch t := recMatch_of ht
    have hpost : inp.G.rowShortfall (fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
        TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
        (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
          st.bErr i + res.D_tr i := by
      have hb := hres.short_bound a t ht i
      have hpw : ∀ l, OracleLastStep2.SlotsDisjoint ((st.layout a).placed l ++ recut a l) := by
        obtain ⟨t'', ht'', hcv, -, -⟩ := hlast a
        exact fun l => hcv.grants_pw l
      have e : effScoreOf V (postInp inp hk r pk) (intactGrants st a (recut a)) (lastHeld t) =
          fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
            TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l := by
        funext a' l
        exact postInp_effScore hr hk hE.same a (recut a) hpw (lastHeld t) a' l
      rw [e] at hb
      exact hb
    obtain ⟨O, hPO⟩ := (hawc a t ht).2
    have hshort := awNb_short hinp hr hsite hreg hpk hk hPO
      (show inp.G.IsPerfectMatching (recMatch inp.M₀ (steps a)) by rw [hMt]; exact hM)
      (lastHeld t) i
    rw [hMt] at hshort ⊢
    have e2 : (layX inp a (recut a) (fun _ => [])).dst = a := rfl
    have e3 : (layX inp a (recut a) (fun _ => [])).recut = recut a := rfl
    have e4 : (layX inp a (recut a) (fun _ => [])).Xe = fun _ => [] := rfl
    rw [e2, e3, e4] at hshort
    show _ ≤ _
    linarith
  · -- the reserve of the awarded holdings at twice the bank's coefficient
    obtain ⟨t', ht', -, -, hM⟩ := hlast a
    rw [ht] at ht'
    cases ht'
    refine hres.no_sig_keepFails a t ht (fun i => ?_) hpos hsm
    have h := hb i
    have hlr : layReserve st a = some r.v2.lay.S.C0 := by
      rw [hE.same.layRes a]; exact OracleDenseFineNeutralPosted.layReserve_fine hr hreg.1 a
    have hC : (postInp inp hk r pk).mval V i (optSet (layReserve st a)) = cR r i := by
      rw [hlr]
      unfold optSet
      rw [Option.toList_some, TK.slotListSet_singleton, postInp_mval, cR_eq hinp hr]
    have hc2 := ((remSlotsNb_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps a))).2.2.2.2 i).2
    have hy := (ypow_pos hk 2000).le
    have hE0 : 0 ≤ inp.mval V i (TK.wslotSet (lastHeld t)) := (V _).val_nonneg _
    have hL0 := OracleDenseFineNeutralPass.listVal_nonneg (V (inp.reader i))
      (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
    show ypow k 2000 * ((postInp inp hk r pk).mval V i (TK.wslotSet (lastHeld t)) +
      (postInp inp hk r pk).mval V i (optSet (layReserve st a))) ≤ _
    rw [hC, postInp_mval, postInp_reader]
    have h1 : ypow k 2000 * cR r i ≤ ypow k 2000 *
        (2 * listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) :=
      mul_le_mul_of_nonneg_left hc2 hy
    have h2 := mul_nonneg hy hE0
    linarith

/-- **The audit and the probe on the posted layouts** (`postAuditAndProbe_spec`). Given the
children's records of both posted layouts and a restoration within `b` of the level budget, the
stage returns, within `(2 b + 6/64)` of the level budget for `C_w ≥ C_w_f5_probe`, an outcome
with the guarantee of the audit, or the data of the probe with `PostedProbeData.Valid`. -/
theorem postAuditAndProbe_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hext : ∀ hk : 1 ≤ k, extP.Valid j₀ V inp hk r pk st)
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    {b : ℝ} (hb : 0 ≤ b) {R : PostRestore n K k}
    (hR : ∀ hk : 1 ≤ k, R.Valid b C_w j₀ V inp blk hk r pk st) :
    SpecDep V (fun o q => (q : ℝ) ≤ (2 * b + 6 / 64) * levelWorkBudget C_w K inp.j ∧
      match o with
      | .inl out => AuditPost C_w V inp blk out
      | .inr pd => ∀ hk : 1 ≤ k, pd.Valid C_w j₀ V inp blk hk r pk st steps)
      (postAuditAndProbe inp r pk st extP blk steps R) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hE := hext hk
  have hP := hE.inp_valid
  have hst := hE.st_valid
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 : (1 : ℝ) ≤ A := OracleDenseF1Complete.one_le_A hinp
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  set L := levelWorkBudget C_w K inp.j with hLdef
  have hbudA : 36 * A ≤ (1 / 64 : ℝ) * L := by
    rw [hLdef, levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    unfold C_w_f5_probe at hCw
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  have hbL : 0 ≤ b * L := mul_nonneg hb hL0
  unfold postAuditAndProbe
  rw [dite_eq_left hk]
  refine (liftP_post hinp hk hP hst hE.ext_valid blk 0 (hch.record 0)).bind
    fun o₀ q₀ ⟨hq₀, hs₀, hn₀⟩ => ?_
  cases o₀ with
  | some out =>
      refine .pure ⟨?_, hs₀ out rfl⟩
      push_cast
      linarith
  | none =>
  refine (liftP_post hinp hk hP hst hE.ext_valid blk 1 (hch.record 1)).bind
    fun o₁ q₁ ⟨hq₁, hs₁, hn₁⟩ => ?_
  cases o₁ with
  | some out =>
      refine .pure ⟨?_, hs₁ out rfl⟩
      push_cast
      linarith
  | none =>
  have hnl : ∀ a, NoLift V inp (steps a) := fun a => by
    fin_cases a
    · exact hn₀ rfl
    · exact hn₁ rfl
  have hrecut : SpecDep V (fun recut q => (q : ℝ) ≤ 30 * A ∧
      ∀ a, RecutOK V st blk a (steps a) (recut a))
      (runFin 2 fun a => recutLayout st blk a (steps a)) := by
    have hs := spec_runFin (V := V) 2 (fun a r' => RecutOK V st blk a (steps a) r')
      (fun a => recutCost (st.layout a).child.G (st.layout a).child.reader blk
        (OracleDenseAuditG3.listGrants (steps a)))
      (fun a => recutLayout st blk a (steps a)) (fun a => recutLayout_spec blk a (hch.record a))
    refine (SpecDep.of_spec hs).mono fun recut q ⟨hr', hq⟩ => ⟨?_, hr'⟩
    have h0 := recutLayout_cost_le hinp hdense hst 0 blk (hch.record 0) (hch.frag 0)
    have h1 := recutLayout_cost_le hinp hdense hst 1 blk (hch.record 1) (hch.frag 1)
    have hqR : (q : ℝ) ≤ ((∑ a : Fin 2, recutCost (st.layout a).child.G
        (st.layout a).child.reader blk (OracleDenseAuditG3.listGrants (steps a)) : ℕ) : ℝ) := by
      exact_mod_cast hq
    rw [Fin.sum_univ_two] at hqR
    push_cast at hqR
    rw [← hAdef] at h0 h1
    linarith
  refine hrecut.bind fun recut q₂ ⟨hq₂, hok⟩ => ?_
  refine (hR hk 0 (steps 0) (recut 0) (hch.record 0) (hok 0) (hnl 0)).bind
    fun o₂ q₃ ⟨hq₃, hs₃, hn₃⟩ => ?_
  cases o₂ with
  | some out =>
      refine .pure ⟨?_, hs₃ out rfl⟩
      push_cast
      linarith
  | none =>
  refine (hR hk 1 (steps 1) (recut 1) (hch.record 1) (hok 1) (hnl 1)).bind
    fun o₃ q₄ ⟨hq₄, hs₄, hn₄⟩ => ?_
  cases o₃ with
  | some out =>
      refine .pure ⟨?_, hs₄ out rfl⟩
      push_cast
      linarith
  | none =>
  have hkf : ∀ a, KeepFails V (postInp inp hk r pk) st a (steps a) (recut a) := fun a => by
    fin_cases a
    · exact hn₃ rfl
    · exact hn₄ rfl
  -- the hypotheses of the probe on the posted input
  obtain ⟨hsp1, hsp2, hsp3⟩ := OracleDenseF5ProbeBridge.v2_spare_hyp hinp hr.v2 hE.same
  have hPH : ProbeHyp C_w j₀ V (postInp inp hk r pk) st extP.ext blk (spareHost r.v2) steps
      recut :=
    { inp_valid := hP
      dense := hdense
      st_valid := st_valid_postInp hk hst
      ext_valid := hE.ext_valid
      free := hE.free
      spare_sub := hsp1
      spare_disj := hsp2
      spare_fit := hsp3
      record := fun a => layoutRecord_post hk (hch.record a)
      div_len := hch.Elen
      recut_ok := hok
      no_lift := hnl
      frag := fun a => OracleDenseFineRootTail.frag2_intactS hinp hdense hB hc hr hst hE.same
        hE.coarse hch a (hok a)
      keep_fails := hkf }
  refine (OracleDenseFinePrelim.specDep_and_leaves (runF5RecutProbe_spec hCw hPH)
    (leaves_probe _ st extP.ext (spareHost r.v2) steps recut)).map
    fun o q₅ ⟨⟨hq₅, hpost⟩, hleaf⟩ => ⟨?_, ?_⟩
  · have hq5 : (q₅ : ℝ) ≤ (5 / 64 : ℝ) * L := hq₅
    push_cast
    linarith
  · cases o with
    | inl out =>
        obtain ⟨D, i₁, i₂, rfl⟩ := hleaf _ rfl
        exact auditPost_disc_of_post hk hpost
    | inr res =>
        intro hk'
        exact postedProbe_valid hCw0 hinp hr hsite hreg hpk hk hE hch hok hnl hkf hpost

/-- **With a restoration within `1/64` of the level budget, the stage fits `8/64`.** -/
theorem postAuditAndProbe_spec8 (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hext : ∀ hk : 1 ≤ k, extP.Valid j₀ V inp hk r pk st)
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    {R : PostRestore n K k} (hR : ∀ hk : 1 ≤ k, R.Valid (1 / 64) C_w j₀ V inp blk hk r pk st) :
    SpecDep V (fun o q => (q : ℝ) ≤ (8 / 64) * levelWorkBudget C_w K inp.j ∧
      match o with
      | .inl out => AuditPost C_w V inp blk out
      | .inr pd => ∀ hk : 1 ≤ k, pd.Valid C_w j₀ V inp blk hk r pk st steps)
      (postAuditAndProbe inp r pk st extP blk steps R) :=
  (postAuditAndProbe_spec hCw hinp hdense hB hc hr hsite hreg hpk hext hch (by norm_num) hR).mono
    fun o q ⟨hq, h⟩ => ⟨by have e : (2 * (1 / 64 : ℝ) + 6 / 64) = 8 / 64 := by norm_num
                           rw [e] at hq; exact hq, h⟩

end AuditProbeRun

end LeanCubic.UpperBound.OracleDenseFineNeutralPost
