import LeanCubic.UpperBound.OracleDenseFineNeutralPay
import LeanCubic.UpperBound.OracleDenseCompCalExit
import LeanCubic.UpperBound.OracleDenseMaster

/-!
# The neutral dense level on the account of the reserve

`OracleDenseFineNeutralPay` leaves its two exits with packets, the failed-packet measurement and
the packet exit, waiting for two accounts from Section F.5: one on the reserve `C_0`
(`CalExitIn.Valid'`) and one on the remainder `pk.rem` (`PkExitIn.Valid`). We want both exits to
need only the first, since Section F.5 hands the account on `C_0` to every calibrated exit. We also
want the neutral stage, the two layouts and the audit to fit into one dense level within its
budget. This module does both, and it isolates what is still missing: the stopped matching's
shortfall on the posted table, which needs children that ran on the posted table.

## The protocol

1. *The stage* (`runDenseFineNeutralPay`, at most `31/64` of the level budget).
2. *The arm test* (Part 3). The stage has read both arms of every pair in every class, and the
   reference buyer values every arm at `F vW`. So an arm whose share misses `F` by `δt` in some row
   is a discrepancy with the reference buyer, without a query (`armTest`).
3. *The two layouts and the audit* (Part 5). Both layouts run their children with the refined
   block maps, and `runDenseF1Complete` audits the stopped pair on recut grants with the hand-off
   of the stage's outcome (`readyStep`, `runNeutralLevel`).
4. *The exits* (Parts 1 and 2). On the account `X` of the reserve, a failed packet is measured
   (`runMissExit`). With passed packets, we install the stopped matching `M`, hold the remainder
   whole and pay from it (`mkPkExitIn`, `neutralExit`).

## What the module proves

* *The account on the remainder* (Part 1). From the account on `C_0`, we build the account of the
  packet exit: the installed holdings as grants, the remainder held whole, and the whole graph
  kept, so that no rival needs a guard (`remAcct`, `mkPkExitIn`). The packets fill the reserve
  outside the remainder, so the installed holdings and the remainder partition the working slot
  (`pkPieces_of_cal`, `cover_instHold`). Every row receives at most its posted value, up to
  `k e_back c_a` and the parked packets, and the matched holder receives at least hers. So a posted
  shortfall `t₀ ≤ N^{-1000}` leaves a shortfall of at most `(t₀ + 2 k e_back + k q)` of the
  remainder, and `t₀ + 2 k e_back + k q ≤ N^{-22} ≤ a_j / k` (`inst_short`, `short_le_N22`). Thus
  `mkPkExitIn_valid` proves `PkExitIn.Valid` from the account on `C_0`, at most `793 m + 466`
  further pieces, a perfect matching and its posted shortfall.
* *The exits* (Part 2). On the account of the reserve, every exit of the stage meets `AuditPost`
  within `(5/64)` of the budget (`neutralExit_spec`), and the failed-packet measurement and the
  packet exit always return a verified outcome (`neutralExit_done`). The failed-packet exit needs
  nothing else (`neutralExit_miss_done`). The packet exit needs `NeutralExitHyp`.
* *The arm readings* (Part 3). A failed arm is a verified discrepancy (`armTest_post`). When every
  arm passes (`ArmsClose`), the two faces of every pair are within `2 δt σ_i(W)` (`face_close`).
  The witness of every pair then holds less than `2 δt / q` of the working slot in the reserve
  (`wit_share_lt`), so the packets matter only in this case. A row holding at least `16 δt / q`
  has bit `0` on every pair (`bit0_of_share`).
* *The gap of the posted table* (Part 4). A row with bit `0` sees every front posted at least
  `(α - κ) c_i` above `P_s` (`post_gain_bit0`), and under `ArmsClose` at most
  `2 δt σ_i(W) + (q/4 + κ) c_i` above it (`post_gain_le`).
* *The children* (Part 6). Every ready hand-off of the stage carries the children of
  `OracleDensePrelim.childInput`, so they satisfy the class-size invariant and
  `ActivePublicNotRetained` (`leaves_pay_child`).
* *The level* (Parts 5 and 7). The level meets `MasterPost` within `31/64 + 1/64 + 30/64` of its
  budget and the tail readings, when the child runner meets `MasterPost` at level `j + 1` and the
  hand-off of every ready outcome whose arms pass meets `HandOffSpec` (`runNeutralLevel_spec`).

## Where this departs from the prompt

* *No state carries the posted table.* The prompt asked to run the probe of `OracleDenseF5Probe`
  on a virtual posted state, whose children see the posted table. The probe needs
  `DenseAuditExtValid`, and its field `placedVal_eq` makes the children's tables encode the values
  of physical pieces. The posted value of a front, the larger of `v_i(P_s)` and
  `v_i(Q_s) + v_i(I_s)`, is realized by different pieces in rows with different bits, so no
  placement carries it. The installed layout does not carry the audit extension either, since a
  rival with the other bit loses `(α - κ) c_i` at a front, and `parent_table_ge` fails for it.
* *Children on the layout's own table do not give the posted shortfall.* By `post_gain_bit0`, a
  matching that the children chose on the layout's own table can miss the posted table by
  `(α - κ) c_i`, far above `N^{-1000}` of the remainder. So `NeutralExitHyp.posted` stays a
  hypothesis, and with it the completeness of the packet exit.
* *The magnitudes.* Under `ArmsClose` the posted table exceeds the layout's own table by up to
  `2 δt σ_i(W) + (q/4 + κ) c_i` per pair (the packet is worth about `y_s c_i`), not by
  `N^{-7999} σ_i(W)`.
* *The probe does not feed Section F.5 as it stands.* `RecutProbeRes.Valid` has the slack
  `ξ = N^{-40}` in its shortfall bound and the multiplier `N^4` in its witnesses, while
  `OracleDenseF5Recut.ProbeInput.Valid` asks for no slack and the multiplier `6400 (k + 4)`. So the
  hand-off on recut grants, i.e. the probe, Section F.5 and the account `X` that it hands to the
  calibrated exit, enters `runNeutralLevel_spec` through `HandOffSpec`. The refinement of the
  debits without the matched-entry error and the funded payments of Lemma D.1 and
  Proposition 3.3.4 belong to this hand-off and are not built here.

## What the module does not build

* An audit extension whose children ran on the posted table, and hence `NeutralExitHyp.posted`.
* The hand-off on recut grants for the neutral outcomes: the probe, Section F.5 with its payments,
  and the account on `C_0` at an unfunded small held chart.
-/


namespace LeanCubic.UpperBound.OracleDenseFineNeutralComplete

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

/-! ## Part 1: The account on the remainder

The packet exit pays from the remainder `pk.rem`, so it needs an account that holds the remainder
whole and grants the installed holdings. We build it from the account of the calibrated exit on the
reserve `C_0`, which Section F.5 provides. The packets fill `C_0` outside the remainder, so placing
them at their sites turns the decomposition of the working slot outside `C_0` into one outside the
remainder (`pkPieces_of_cal`). We keep the whole graph, so that no rival needs a guard, and the
shortfall of the installed matching comes from its shortfall on the posted table (`inst_short`). -/

section RemAcct

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (tailAccount tailAccount_valid plainSlot)

variable {n K k : ℕ}

/-- The data of the packet exit with the account of the calibrated exit in place of its own. -/
def pkPre (X : CalExitIn n K k) (M : Fin k ≃ Fin k) (t₀ : ℝ) : PkExitIn n K k :=
  ⟨X.dst, X.recut, X.Xe, M, X.acct, t₀⟩

variable (inp : EnclosedLevelInput n K k)

/-- **The account on the remainder**: the installed holdings, with the remainder held whole and the
whole graph kept. -/
noncomputable def remAcct (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (t₀ : ℝ) : EnclosedAccount k :=
  tailAccount (instHold inp hk r pk (pkPre X M t₀)) pk.rem inp.G M

/-- **The data of the packet exit**, built from the account on the reserve `C_0`. -/
noncomputable def mkPkExitIn (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (t₀ : ℝ) : PkExitIn n K k :=
  ⟨X.dst, X.recut, X.Xe, M, remAcct inp hk r pk X M t₀, t₀⟩

variable {inp}

/-- The installed holdings do not depend on the account. -/
lemma instHold_mkPkExitIn (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (t₀ : ℝ) : instHold inp hk r pk (mkPkExitIn inp hk r pk X M t₀) =
      instHold inp hk r pk (pkPre X M t₀) := rfl

end RemAcct

/-! ### The decomposition of the working slot outside the remainder -/

section Pieces

open OracleDenseC2Prelim

variable {k : ℕ}

/-- **Extra pieces on a decomposition.** If disjoint lists `extra t` fill a set `C` outside `O`,
adding them to the bases of a decomposition of `O` gives a decomposition of `O ∪ C`. -/
theorem piecesValid_add {ι : Type} [Fintype ι] {O C : Set ℝ} {base extra : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hP : OracleLastStep2.PiecesValid O base piece)
    (hd : ∀ t, OracleLastStep2.SlotsDisjoint (extra t))
    (hcross : Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (TK.slotListSet (extra t₁)) (TK.slotListSet (extra t₂)))
    (hsub : ∀ t, TK.slotListSet (extra t) ⊆ C) (hOC : Disjoint O C)
    (hcov : ⋃ t, TK.slotListSet (extra t) = C) :
    OracleLastStep2.PiecesValid (O ∪ C) (fun t => base t ++ extra t) piece := by
  have hbO : ∀ t, TK.slotListSet (base t) ⊆ O := fun t => by
    rw [← hP.cover]
    exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun t => TK.slotListSet (base t)) t) _
  have hpO : ∀ i, TK.slotListSet (piece i) ⊆ O := fun i => by
    rw [← hP.cover]
    exact Set.subset_union_of_subset_right
      (Set.subset_iUnion (fun i => TK.slotListSet (piece i)) i) _
  have hbe : ∀ t t', Disjoint (TK.slotListSet (base t)) (TK.slotListSet (extra t')) :=
    fun t t' => hOC.mono (hbO t) (hsub t')
  refine ⟨fun t => ?_, fun t₁ t₂ hne => ?_, hP.piece_disj, hP.piece_cross, fun t i => ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨hP.base_disj t, hd t, fun x hx y hy => ?_⟩
    exact (hbe t t).mono (OracleDenseC2Prelim.mem_slotListSet hx)
      (OracleDenseC2Prelim.mem_slotListSet hy)
  · simp only [TK.slotListSet_append, Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨hP.base_cross hne, (hbe t₂ t₁).symm⟩, ⟨hbe t₁ t₂, hcross hne⟩⟩
  · simp only [TK.slotListSet_append, Set.disjoint_union_left]
    exact ⟨hP.base_piece t i, (hOC.mono (hpO i) (hsub t)).symm⟩
  · rw [← hP.cover, ← hcov]
    ext z
    simp only [TK.slotListSet_append, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨t, hz | hz⟩ | ⟨i, hz⟩)
      · exact Or.inl (Or.inl ⟨t, hz⟩)
      · exact Or.inr ⟨t, hz⟩
      · exact Or.inl (Or.inr ⟨i, hz⟩)
    · rintro ((⟨t, hz⟩ | ⟨i, hz⟩) | ⟨t, hz⟩)
      · exact Or.inl ⟨t, Or.inl hz⟩
      · exact Or.inr ⟨i, hz⟩
      · exact Or.inl ⟨t, Or.inr hz⟩

end Pieces

section PkPieces

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- Distinct packets are disjoint. -/
lemma pk_disj (hpk : PkCut.Valid V inp r pk) {s s' : Fin r.v2.lay.S.numForeground}
    (h : s ≠ s') : Disjoint (pk.I s).toSet (pk.I s').toSet := by
  have := hpk.consec.pairwise_disjoint (show s.castSucc ≠ s'.castSucc from
    fun he => h (Fin.castSucc_injective _ he))
  simpa [pkSlots] using this

/-- A packet is disjoint from the remainder. -/
lemma pk_rem_disj (hpk : PkCut.Valid V inp r pk) (s : Fin r.v2.lay.S.numForeground) :
    Disjoint (pk.I s).toSet pk.rem.toSet := by
  have := hpk.consec.pairwise_disjoint (Fin.castSucc_ne_last s)
  simpa [pkSlots] using this

/-- A packet lies in the reserve. -/
lemma pk_sub_C0 (hpk : PkCut.Valid V inp r pk) (s : Fin r.v2.lay.S.numForeground) :
    (pk.I s).toSet ⊆ r.v2.lay.S.C0.toSet := by
  rw [← hpk.union]
  exact Set.subset_iUnion_of_subset s.castSucc (by simp [pkSlots])

/-- The packets fill the reserve outside the remainder. -/
lemma iUnion_pk (hpk : PkCut.Valid V inp r pk) :
    ⋃ s, (pk.I s).toSet = r.v2.lay.S.C0.toSet \ pk.rem.toSet := by
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hz
    exact ⟨pk_sub_C0 hpk s hs, fun hr => Set.disjoint_left.mp (pk_rem_disj hpk s) hs hr⟩
  · rintro ⟨hz, hnr⟩
    rw [← hpk.union] at hz
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hz
    induction t using Fin.lastCases with
    | last => simp [pkSlots] at ht; exact absurd ht hnr
    | cast s =>
        simp only [pkSlots, Fin.lastCases_castSucc] at ht
        exact Set.mem_iUnion.mpr ⟨s, ht⟩

variable (inp) in
/-- The set of the packets installed at title `l`. -/
lemma sls_pkAt (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (l : Fin k) :
    TK.slotListSet (pkAt inp hk r pk M l) =
      ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : pkSite inp hk r pk M s = l), (pk.I s).toSet := by
  classical
  ext z
  simp only [mem_sls, pkAt, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨T, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩
    exact ⟨pk.I s, ⟨s, hs, rfl⟩, hz⟩

/-- The packets of one title are disjoint. -/
lemma pkAt_disj (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (l : Fin k) :
    OracleLastStep2.SlotsDisjoint (pkAt inp hk r pk M l) := by
  classical
  unfold OracleLastStep2.SlotsDisjoint pkAt
  rw [List.pairwise_map]
  exact (Finset.nodup_toList _).pairwise_of_forall_ne fun s _ s' _ h => pk_disj hpk h

/-- **The packets with the pieces of the calibrated exit decompose the working slot outside the
remainder.** -/
theorem pkPieces_of_cal (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {X : CalExitIn n K k}
    (hX : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (M : Fin k ≃ Fin k) (t₀ : ℝ) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [pk.rem])
      (pkBase inp hk r pk (mkPkExitIn inp hk r pk X M t₀))
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
  classical
  have hW : r.v2.lay.S.C0.toSet ⊆ inp.W_slot.toSet := C0_sub_W hr.v2
  have hrem : pk.rem.toSet ⊆ r.v2.lay.S.C0.toSet := rem_sub_C0 hpk
  have hbase : pkBase inp hk r pk (mkPkExitIn inp hk r pk X M t₀) =
      fun t => calBase r X t ++ pkAt inp hk r pk M t := by
    funext t
    simp [pkBase, calBase, mkPkExitIn, List.append_assoc]
  have hset : inp.W_slot.toSet \ TK.slotListSet [pk.rem] =
      (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) ∪ (r.v2.lay.S.C0.toSet \ pk.rem.toSet) := by
    rw [TK.slotListSet_singleton]
    ext z
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hz, hnr⟩
      by_cases hc : z ∈ r.v2.lay.S.C0.toSet
      · exact Or.inr ⟨hc, hnr⟩
      · exact Or.inl ⟨hz, hc⟩
    · rintro (⟨hz, hc⟩ | ⟨hc, hnr⟩)
      · exact ⟨hz, fun h => hc (hrem h)⟩
      · exact ⟨hW hc, hnr⟩
  rw [hbase, hset]
  refine piecesValid_add hX (pkAt_disj hpk hk M) (fun t₁ t₂ hne => ?_) (fun t => ?_) ?_ ?_
  · dsimp only
    rw [sls_pkAt inp hk M, sls_pkAt inp hk M, Set.disjoint_iUnion₂_left]
    intro s hs
    rw [Set.disjoint_iUnion₂_right]
    intro s' hs'
    exact pk_disj hpk fun h => hne (by rw [← hs, ← hs', h])
  · rw [sls_pkAt inp hk M, ← iUnion_pk hpk]
    exact Set.iUnion₂_subset fun s _ => Set.subset_iUnion (fun s => (pk.I s).toSet) s
  · exact Set.disjoint_sdiff_left.mono_right Set.sdiff_subset
  · rw [← iUnion_pk hpk]
    ext z
    simp only [sls_pkAt inp hk M, Set.mem_iUnion]
    constructor
    · rintro ⟨t, s, -, hz⟩
      exact ⟨s, hz⟩
    · rintro ⟨s, hz⟩
      exact ⟨_, s, rfl, hz⟩

end PkPieces

/-! ### The account on the remainder is valid -/

section RemValid

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (tailAccount tailAccount_valid plainSlot)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground}

/-- **The installed holdings and the remainder partition the working slot.** -/
theorem cover_instHold (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {Y : PkExitIn n K k}
    (hP : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [pk.rem])
      (pkBase inp hk r pk Y)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])) :
    SlotCover inp.W_slot (instHold inp hk r pk Y) [pk.rem] := by
  have hcov := OracleLastStep2.ownedHold_cover hP (swapOwn r.v2.lay (flipE inp hk r pk Y.M))
  have hsubW : TK.slotListSet [pk.rem] ⊆ inp.W_slot.toSet := by
    rw [TK.slotListSet_singleton]; exact (rem_sub_C0 hpk).trans (C0_sub_W hr.v2)
  refine ⟨OracleLastStep2.ownedHold_disj hP _, List.pairwise_singleton _ _,
    OracleLastStep2.ownedHold_cross hP _, fun t => ?_, ?_⟩
  · have hsub : TK.slotListSet (instHold inp hk r pk Y t) ⊆
        inp.W_slot.toSet \ TK.slotListSet [pk.rem] := by
      rw [← hcov]
      exact Set.subset_iUnion (fun t => TK.slotListSet (OracleLastStep2.ownedHold
        (pkBase inp hk r pk Y)
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
        (swapOwn r.v2.lay (flipE inp hk r pk Y.M)) t)) t
    exact Set.disjoint_of_subset_left hsub Set.disjoint_sdiff_left
  · change (⋃ t, TK.slotListSet (OracleLastStep2.ownedHold (pkBase inp hk r pk Y)
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
        (swapOwn r.v2.lay (flipE inp hk r pk Y.M)) t)) ∪ TK.slotListSet [pk.rem] =
      inp.W_slot.toSet
    rw [hcov]
    exact Set.sdiff_union_of_subset hsubW

/-- The installed table minus the posted table is the difference of the pair contributions, for
any decomposition of the working slot outside the remainder. -/
lemma score_eq' (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) {Y : PkExitIn n K k}
    (hP : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [pk.rem])
      (pkBase inp hk r pk Y)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (a l : Fin k) :
    inp.score V (instHold inp hk r pk Y) a l - postTable inp V hk r pk Y a l =
      ∑ s, instC inp hk r pk Y.M s a l - ∑ s, postC inp hk r pk s a l := by
  unfold EnclosedLevelInput.score postTable
  rw [mval_instHold hr hk hsite hreg hpk hP a l]
  ring

/-- **The shortfall of the installed matching** on the installed table, from its shortfall `t₀` on
the posted table: at most `(t₀ + 2 k e_back + k q)` times the remainder. -/
theorem inst_short (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {Y : PkExitIn n K k}
    (hP : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [pk.rem])
      (pkBase inp hk r pk Y)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    {t₀ : ℝ} (hpost : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk Y) Y.M a ≤
      t₀ * inp.mval V a pk.rem.toSet)
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    inp.score V (instHold inp hk r pk Y) a l - inp.score V (instHold inp hk r pk Y) a (Y.M a) ≤
      (t₀ + 2 * (k * eBack k) + k * qS k) * inp.mval V a pk.rem.toSet := by
  classical
  obtain ⟨hb, hcb, hbc⟩ := rem_facts hinp hr hreg hpk a
  set bk := inp.mval V a pk.rem.toSet
  have hc := cR_nonneg' hinp hr a
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have hq := yp_pos hk 498
  -- the parked packets are worth at most `k q` of the remainder
  have hu : uR inp hk r pk Y.M a ≤ k * qS k * bk := by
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
    have h3 : ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 2) * cR r a ≤
        k * ((qS k / 2) * cR r a) := by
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
  -- every row receives at most its posted value, up to `k e_back c_a` and the depot
  have h1 : inp.score V (instHold inp hk r pk Y) a l ≤ postTable inp V hk r pk Y a l +
      k * eBack k * cR r a + (if depot₀ inp = l then uR inp hk r pk Y.M a else 0) := by
    have h := score_eq' hr hsite hreg hpk.toValid hk hP a l
    have hsum : ∑ s, instC inp hk r pk Y.M s a l ≤
        ∑ s, (postC inp hk r pk s a l + eBack k * cR r a + dshift inp hk r pk Y.M s a l) :=
      Finset.sum_le_sum fun s _ => inst_le_post hinp hr hk Y.M s hal
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dshift, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have he : 0 ≤ eBack k * cR r a := mul_nonneg (eBack_nonneg hk) hc
    have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r a) ≤ k * eBack k * cR r a := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
    linarith
  -- the matched holder receives at least her posted value
  have h2 : postTable inp V hk r pk Y a (Y.M a) +
      (if depot₀ inp = Y.M a then uR inp hk r pk Y.M a else 0) ≤
      inp.score V (instHold inp hk r pk Y) a (Y.M a) := by
    have e := score_eq' hr hsite hreg hpk.toValid hk hP a (Y.M a)
    have hsum : ∑ s, (postC inp hk r pk s a (Y.M a) + dshift inp hk r pk Y.M s a (Y.M a)) ≤
        ∑ s, instC inp hk r pk Y.M s a (Y.M a) :=
      Finset.sum_le_sum fun s _ => inst_ge_matched hk Y.M s a
    rw [Finset.sum_add_distrib, sum_dshift] at hsum
    linarith
  have h3 := BipOpenGraph.sub_le_rowShortfall (postTable inp V hk r pk Y) Y.M hal
  have h4 := hpost a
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

/-- `y(a + 1) ≤ y(a) / 1000`. -/
lemma yp_succ_le (hk : 1 ≤ k) (a : ℕ) : yp k (a + 1) ≤ yp k a / 1000 := by
  have h := kyp hk a
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := yp_pos hk (a + 1)
  nlinarith

/-- **The shortfall constant fits the division allowance**: `t₀ + 2 k e_back + k q ≤ N^{-22}` for
`t₀ ≤ N^{-1000}`. -/
lemma short_le_N22 (hk : 1 ≤ k) {t₀ : ℝ} (ht : t₀ ≤ yp k 1000) :
    t₀ + 2 * (k * eBack k) + k * qS k ≤ (N_prec k)⁻¹ ^ 22 := by
  have e22 : (N_prec k)⁻¹ ^ 22 = yp k 22 := by rw [OracleDenseC2Prelim.yp_def]
  rw [e22]
  have h1 : yp k 1000 ≤ yp k 22 / 1000 :=
    (yp_anti hk (show 23 ≤ 1000 by norm_num)).trans (yp_succ_le hk 22)
  have e2 : (k : ℝ) * eBack k = yp k 746 / 1000 := kyp hk 746
  have e3 : (k : ℝ) * qS k = yp k 497 / 1000 := kyp hk 497
  have h2 : yp k 746 ≤ yp k 22 := yp_anti hk (by norm_num)
  have h3 : yp k 497 ≤ yp k 22 := yp_anti hk (by norm_num)
  have hp := yp_pos hk 22
  rw [e2, e3]
  linarith

/-- **The account on the remainder is valid**, and every row's effective bank is its value of the
remainder. The whole graph is kept, so no rival needs a guard, and the shortfall of the installed
matching comes from its shortfall `t₀ ≤ N^{-1000}` on the posted table. -/
theorem remAcct_valid (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M)
    {t₀ : ℝ} (ht₀ : t₀ ≤ yp k 1000)
    (hpost : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk (mkPkExitIn inp hk r pk X M t₀))
      M a ≤ t₀ * inp.mval V a pk.rem.toSet) :
    (remAcct inp hk r pk X M t₀).Valid V inp ∧
      ∀ i, (remAcct inp hk r pk X M t₀).effVal V inp i = inp.mval V i pk.rem.toSet := by
  have hP := pkPieces_of_cal (j₀ := j₀) hr hpk.toValid hk
    (calPieces_of_acct hX.acct_valid.cover hX.acct_E hX.acct_grants) M t₀
  have hcov := cover_instHold hr hpk.toValid hk hP
  have hX22 := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  have hc := short_le_N22 hk ht₀
  refine tailAccount_valid hk hcov (subset_refl _) hM (fun i b hb hb' => absurd hb hb') ?_
  intro i l hl
  have h := inst_short hinp hr hsite hreg hpk hk hP hpost hl
  have hv : 0 ≤ inp.mval V i pk.rem.toSet := (V _).val_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (hc.trans hX22) hv)

/-- **The packet exit's data is valid**, given the account on the reserve `C_0`, at most
`793 m + 466` further pieces, a perfect matching `M` of the graph, and its shortfall
`t₀ ≤ N^{-1000}` on the posted table in units of the remainder. -/
theorem mkPkExitIn_valid (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r)
    (hXe : ∑ l, (X.Xe l).length ≤ 793 * GlobalComplexity.stockM K inp.j + 466)
    {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M) {t₀ : ℝ} (ht₀ : t₀ ≤ yp k 1000)
    (hpost : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk (mkPkExitIn inp hk r pk X M t₀))
      M a ≤ t₀ * inp.mval V a pk.rem.toSet) :
    (mkPkExitIn inp hk r pk X M t₀).Valid C_w j₀ V inp blk hk r pk := by
  obtain ⟨hval, heff⟩ := remAcct_valid hinp hr hsite hreg hpk hk hX hM ht₀ hpost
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

end RemValid

/-! ## Part 2: The exits of the neutral stage on the account of the reserve

With `mkPkExitIn`, both exits of the neutral stage need only the account on the reserve `C_0` that
Section F.5 hands to every calibrated exit. The failed-packet exit measures the misvalued packet on
it (`runMissExit`), and the packet exit installs the stopped matching and pays from the remainder
(`runPacketExit` on `mkPkExitIn`). The packet exit needs one fact beyond the account: the stopped
matching's shortfall on the posted table (`NeutralExitHyp`). -/

section Exits

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334 (PlOutcome)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ}

variable (inp : EnclosedLevelInput n K k) in
/-- The data of the packet exit of an outcome of the stage, built from the account on `C_0`. -/
noncomputable def pkY (hk : 1 ≤ k) : PayOutcome n K k → CalExitIn n K k → (Fin k ≃ Fin k) → ℝ →
    PkExitIn n K k
  | .packets r pk, X, M, t₀ => mkPkExitIn inp hk r pk X M t₀
  | _, X, M, t₀ => pkPre X M t₀

variable (inp : EnclosedLevelInput n K k) in
/-- **The exit of an outcome of the neutral stage** on the account `X` of the reserve, with the
stopped matching `M` and its posted shortfall `t₀`. -/
noncomputable def neutralExit (o : PayOutcome n K k) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (t₀ : ℝ) : RWTree n (PlOutcome k) :=
  if hk : 1 ≤ k then o.exitOf inp X (pkY inp hk o X M t₀) else .pure .declined

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **What the packet exit needs beyond the account on the reserve**: at most `793 m + 466`
further pieces, a perfect matching of the graph, and its shortfall `t₀ ≤ N^{-1000}` on the posted
table, in units of the remainder. -/
structure NeutralExitHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k)
    (M : Fin k ≃ Fin k) (t₀ : ℝ) : Prop where
  Xe_le : ∑ l, (X.Xe l).length ≤ 793 * GlobalComplexity.stockM K inp.j + 466
  matching : inp.G.IsPerfectMatching M
  t₀_le : t₀ ≤ yp k 1000
  posted : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk (mkPkExitIn inp hk r pk X M t₀))
    M a ≤ t₀ * inp.mval V a pk.rem.toSet

/-- The packet exit's data of a valid outcome with packets is valid. -/
lemma pkY_valid (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {o : PayOutcome n K k}
    (ho : o.Valid C_w j₀ V inp blk) {X : CalExitIn n K k} {M : Fin k ≃ Fin k} {t₀ : ℝ}
    (hX : ∀ r, o.ready? = some r → X.Valid' C_w j₀ V inp blk r)
    (hH : ∀ (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      o = .packets r pk → NeutralExitHyp V inp hk r pk X M t₀) :
    ∀ (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      o = .packets r pk → ∀ hk' : 1 ≤ k, (pkY inp hk o X M t₀).Valid C_w j₀ V inp blk hk' r pk := by
  intro r pk ho' hk'
  subst ho'
  obtain ⟨hr, hsite, hreg, hpk, -⟩ := ho
  have h := hH r pk rfl
  exact mkPkExitIn_valid hinp hr hsite hreg hpk hk (hX r rfl) h.Xe_le h.matching h.t₀_le h.posted

/-- **Every exit of the neutral stage meets the guarantee of the audit within `(5/64)` of the
budget**, given the account on the reserve and, with packets, `NeutralExitHyp`. -/
theorem neutralExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {o : PayOutcome n K k} (ho : o.Valid C_w j₀ V inp blk) {X : CalExitIn n K k}
    {M : Fin k ≃ Fin k} {t₀ : ℝ}
    (hX : ∀ r, o.ready? = some r → X.Valid' C_w j₀ V inp blk r)
    (hH : ∀ (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      o = .packets r pk → NeutralExitHyp V inp hk r pk X M t₀) :
    SpecDep V (ExitPost C_w V inp blk) (neutralExit inp o X M t₀) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold neutralExit
  rw [dite_eq_left hk]
  exact exitOf_pay_spec hCw hinp hdense hB hc ho hX (pkY_valid hinp hk ho hX (hH hk))

/-- **The failed-packet exit and the packet exit always return a verified outcome** with the
guarantee of the audit, given the account on the reserve and, with packets, `NeutralExitHyp`, at a
sparse root entrance or at an enclosed call with `ActivePublicNotRetained`. -/
theorem neutralExit_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {o : PayOutcome n K k} (ho : o.Valid C_w j₀ V inp blk) (hnd : ∀ out, o ≠ .done out)
    (hno : ∀ r, o ≠ .other r) {X : CalExitIn n K k} {M : Fin k ≃ Fin k} {t₀ : ℝ}
    (hX : ∀ r, o.ready? = some r → X.Valid' C_w j₀ V inp blk r)
    (hH : ∀ (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      o = .packets r pk → NeutralExitHyp V inp hk r pk X M t₀)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun p q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, p = .done out ∧ AuditPost C_w V inp blk out) (neutralExit inp o X M t₀) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold neutralExit
  rw [dite_eq_left hk]
  exact exitOf_pay_done hCw hinp hdense hB hc ho hnd hno hX
    (pkY_valid hinp hk ho hX (hH hk)) hcharge

/-- The failed-packet exit needs only the account on the reserve. -/
theorem neutralExit_miss_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground} {i : Fin k}
    {s : Fin r.v2.lay.S.numForeground} (ho : (PayOutcome.miss r pk i s).Valid C_w j₀ V inp blk)
    {X : CalExitIn n K k} (hX : X.Valid' C_w j₀ V inp blk r) (M : Fin k ≃ Fin k) (t₀ : ℝ)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun p q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, p = .done out ∧ AuditPost C_w V inp blk out)
      (neutralExit inp (.miss r pk i s) X M t₀) :=
  neutralExit_done hCw hinp hdense hB hc ho (fun _ h => by cases h) (fun _ h => by cases h)
    (fun r' h => by cases h; exact hX) (fun _ _ _ h => by cases h) hcharge

end Exits

/-! ## Part 3: The arm readings

The preliminary stage has read both arms of every pair in every class (`fgRead`), and the reference
buyer values every arm at exactly `F vW` (`hFgRef`). So an arm whose share misses `F` by `δt` in
some row is a free discrepancy with the reference buyer (`armTest`, `armTest_sem`). When no arm does
(`ArmsClose`), the two faces of every pair are within `2 δt σ_i(W)` in every row (`face_close`), and
the witness of every pair, whose score is at least `q`, has a reserve share below `2 δt / q`
(`wit_share_lt`), while every row whose share is at least `16 δt / q` has bit `0` on every pair
(`bit0_of_share`). This is the regime in which posting the packets matters. -/

section Arms

open OracleDenseC2Prelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ}

/-- Row `i`'s reading of arm `b` of pair `s`, recorded by the preliminary stage. -/
def armRead (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground)
    (b : Fin 2) : ℝ :=
  if b = 0 then (r.v2.fgRead i s).1 else (r.v2.fgRead i s).2

/-- Row `x.1`'s share of arm `x.2.2` of pair `x.2.1` misses `F` by at least `δt`. -/
def ArmBad (r : FinePrelimReady n K k) (x : Fin k × Fin r.v2.lay.S.numForeground × Fin 2) :
    Prop :=
  δt k ≤ |armRead r x.1 x.2.1 x.2.2 / r.v2.full.sv x.1 - OracleDenseAuditF5.Fm k|

/-- No arm misses `F` by `δt` in any row. -/
def ArmsClose (r : FinePrelimReady n K k) : Prop :=
  ∀ i s b, |armRead r i s b / r.v2.full.sv i - OracleDenseAuditF5.Fm k| < δt k

open Classical in
/-- **The arm test**, on the readings of the preliminary stage and without a query. -/
noncomputable def armTest (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    Option (EnclosedLevelOutcome k) :=
  if h : ∃ x, ArmBad r x then
    some (.discrepancy (atom r.v2.lay.S (.arm h.choose.2.1 h.choose.2.2)) h.choose.1 inp.r_ref)
  else none

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma armRead_eq (hr : r.Valid j₀ V inp) (i : Fin k) (s : Fin r.v2.lay.S.numForeground)
    (b : Fin 2) : armRead r i s b = inp.mval V i (atom r.v2.lay.S (.arm s b)).toSet := by
  unfold armRead
  rw [hr.v2.fgRead_eq]
  fin_cases b <;> simp [atom]

/-- The stock's reference value `F` is `F = N^{-3}`. -/
lemma v2_F' (hr : r.Valid j₀ V inp) : r.v2.P.F = OracleDenseAuditF5.Fm k := by
  unfold StockParams.F
  rw [hr.v2.P_k, OracleDenseC2Prelim.stockF_eq, AF5_Fm_eq]

/-- **The reference buyer's share of every arm is `F`.** -/
lemma arm_ref_share (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (s : Fin r.v2.lay.S.numForeground) (b : Fin 2) :
    inp.mval V inp.r_ref (atom r.v2.lay.S (.arm s b)).toSet /
      inp.mval V inp.r_ref inp.W_slot.toSet = OracleDenseAuditF5.Fm k := by
  obtain ⟨hL, hR⟩ := hr.v2.stock_valid.hFgRef s
  rw [hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq),
    v2_F' hr] at hL hR
  fin_cases b
  · simpa [atom] using hL
  · simpa [atom] using hR

/-- **A failed arm is a verified discrepancy** with the guarantee of the audit. -/
theorem armTest_post {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) {out : EnclosedLevelOutcome k}
    (h : armTest inp r = some out) : AuditPost C_w V inp blk out := by
  unfold armTest at h
  split_ifs at h with hb
  cases h
  have hx : ArmBad r hb.choose := hb.choose_spec
  refine ⟨⟨atom_sub hr.v2.stock_valid _, ?_⟩,
    denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk _ _ _, fun acct kind h => by cases h⟩
  rw [disc_thr_eq, arm_ref_share hinp hr, ← hr.v2.sv_eq, ← armRead_eq hr]
  exact hx

/-- **When the test passes, every arm is close to `F`.** -/
lemma armsClose_of_none (h : armTest inp r = none) : ArmsClose r := by
  unfold armTest at h
  split_ifs at h with hb
  intro i s b
  push Not at hb
  exact lt_of_not_ge (hb (i, s, b))

/-- The faces are the two arms, in the order of the orientation. -/
lemma face_reads (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    (vPR r i s = armRead r i s 0 ∧ vQR r i s = armRead r i s 1) ∨
      (vPR r i s = armRead r i s 1 ∧ vQR r i s = armRead r i s 0) := by
  unfold vPR vQR armRead
  split_ifs <;> simp_all

/-- **Under `ArmsClose`, the two faces of every pair are within `2 δt σ_i(W)`.** -/
lemma face_close (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hc : ArmsClose r) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) :
    |vPR r i s - vQR r i s| < 2 * δt k * r.v2.full.sv i := by
  have hsv := sv_pos hinp hr.v2.sv_eq i
  have h0 := hc i s 0
  have h1 := hc i s 1
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hsv, div_lt_iff₀ hsv] at h0 h1
  rcases face_reads r i s with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;> rw [hP, hQ, abs_lt] <;>
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- **Under `ArmsClose`, the witness of a pair holds a tiny reserve**: `q c_w < 2 δt σ_w(W)`, i.e.
its reserve share is below `2 δt / q`. -/
lemma wit_share_lt (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) (hb : ∀ i, 0 < r.v2.lay.S.bVal i) (hc : ArmsClose r)
    (s : Fin r.v2.lay.S.numForeground) :
    qS k * cR r (r.v2.lay.S.fgWitness s) <
      2 * δt k * r.v2.full.sv (r.v2.lay.S.fgWitness s) := by
  set w := r.v2.lay.S.fgWitness s
  have hq := q_le_zR_wit hinp hr hfine hb s
  have hcpos := cR_pos hinp hr hb w
  rw [zR_eq_vR, le_div_iff₀ hcpos] at hq
  have h := face_close hinp hr hc w s
  have := le_abs_self (vPR r w s - vQR r w s)
  linarith

/-- **Under `ArmsClose`, a row with reserve share at least `16 δt / q` has bit `0`** on every pair:
its score is below `q / 8 ≤ y_s`. -/
lemma bit0_of_share (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hc : ArmsClose r) {i : Fin k} (hi : 16 * δt k * r.v2.full.sv i ≤ qS k * cR r i)
    (s : Fin r.v2.lay.S.numForeground) : zR r s i < yR r s := by
  have hsv := sv_pos hinp hr.v2.sv_eq i
  have hδ := δt_pos hk
  have hq := yp_pos hk 498
  have hcpos : 0 < cR r i := by
    by_contra h
    push Not at h
    have : qS k * cR r i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le h
    have : 0 < 16 * δt k * r.v2.full.sv i := by positivity
    linarith
  have hy := (yR_spec (r := r) hk s).1
  have hcl := face_close hinp hr hc i s
  have h1 := le_abs_self (vPR r i s - vQR r i s)
  rw [zR_eq_vR, div_lt_iff₀ hcpos]
  have : 2 * δt k * r.v2.full.sv i ≤ qS k / 8 * cR r i := by linarith
  nlinarith

end Arms

/-! ## Part 4: Why the posted table needs the children

The packet exit asks for the stopped matching's shortfall on the posted table (`NeutralExitHyp`).
The posted value of a front exceeds the layout's own value `v_i(P_s)` by at least `(α - κ) c_i` in
every row whose bit is `0` (`post_gain_bit0`), and by at most `2 δt σ_i(W) + (q/4 + κ) c_i` under
`ArmsClose` (`post_gain_le`). So a matching that the children chose on the layout's own table can
miss the posted table by `(α - κ) c_i`, far above the allowance `N^{-1000}` of the remainder: the
posted shortfall needs children that ran on the posted table. -/

section Gap

open OracleDenseC2Prelim OracleDensePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **A row with bit `0` sees the front posted `(α - κ) c_i` above `P_s`.** -/
theorem post_gain_bit0 (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hb : ∀ i, 0 < r.v2.lay.S.bVal i) (hpk : pk.Valid V inp r) (hk : 1 ≤ k)
    (s : Fin r.v2.lay.S.numForeground) (i : Fin k) (hbit : zR r s i < yR r s) :
    (αN (qS k) k - κN (qS k) k) * cR r i ≤
      postFront (vPR r i s) (vQR r i s) (pk.vals i s) - vPR r i s := by
  have hc := cR_pos hinp hr hb i
  have hy := (yR_spec (r := r) hk s).2.2 i
  have hz : zR r s i ≤ yR r s - αN (qS k) k := by
    rw [abs_of_neg (by linarith)] at hy; linarith
  rw [zR_eq_vR, div_le_iff₀ hc] at hz
  have hv := (abs_le.mp (hpk.pass i s)).1
  have hmax := le_max_right (vPR r i s) (vQR r i s + pk.vals i s)
  unfold postFront
  nlinarith

/-- **Under `ArmsClose`, the front is posted at most `2 δt σ_i(W) + (q/4 + κ) c_i` above
`P_s`.** -/
theorem post_gain_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) (hc : ArmsClose r) (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    postFront (vPR r i s) (vQR r i s) (pk.vals i s) - vPR r i s ≤
      2 * δt k * r.v2.full.sv i + (qS k / 4 + κN (qS k) k) * cR r i := by
  have hcl := face_close hinp hr hc i s
  have hv := pk_le hk hpk i s (cR_nonneg' hinp hr i)
  have hv0 := vals_nonneg hpk.toValid i s
  have h1 := neg_abs_le (vPR r i s - vQR r i s)
  have hδ := (δt_pos hk).le
  have hsv := (sv_pos hinp hr.v2.sv_eq i).le
  unfold postFront
  rcases le_total (vPR r i s) (vQR r i s + pk.vals i s) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

end Gap

/-! ## Part 5: The neutral dense level

The level runs the neutral stage with the strict test (`runDenseFineNeutralPay`, `31/64` of the
budget), both layouts of a ready hand-off with the refined block maps (`1/64` plus the tail
readings), and the audit of the stopped pair on recut grants (`runDenseF1Complete` on
`readyHandOff`, `30/64`). Before the layouts, a ready hand-off runs the arm test of Part 3, so the
hand-off may assume `ArmsClose`. The remaining stages on the recut grants, i.e. the probe, Section F.5
and the exits of Part 2, are the hand-off `H o steps` of the stage's outcome `o`. Given
`HandOffSpec` for these hand-offs, the level meets `MasterPost` within the level budget
(`runNeutralLevel_spec`). -/

section Level

open OracleDenseLoop OracleDenseMaster OracleDenseCompCalExit OracleDenseF1Complete

variable {n K k : ℕ}

/-- The block map of the children of layout `a` of a ready hand-off. -/
noncomputable def childBlkR (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    {β : Type} (blk : Fin k → β) (a : Fin 2) : Fin k → β × Option (Fin n) :=
  refineBlk inp.G (r.v2.st.layout a).child.reader blk

/-- **The two layouts and the audit of a ready hand-off**, with the hand-off `ho` of the records. -/
noncomputable def afterReady {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (ho : (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k)) : RWTree n (EnclosedLevelOutcome k) :=
  (runOneLayoutLoop (rec (childBlkR inp r blk 0)) inp (r.v2.st.layout 0).child).bind fun L₀ =>
  (runOneLayoutLoop (rec (childBlkR inp r blk 1)) inp (r.v2.st.layout 1).child).bind fun L₁ =>
  runDenseF1Complete inp (readyHandOff r 0 (ho (pairSteps L₀ L₁))) blk (pairSteps L₀ L₁)

/-- **A ready hand-off**: the arm test without a query, then the two layouts and the audit. -/
noncomputable def readyStep {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (ho : (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k)) : RWTree n (EnclosedLevelOutcome k) :=
  match armTest inp r with
  | some out => .pure out
  | none => afterReady rec blk inp r ho

/-- **The neutral dense level** with the hand-offs `H` of the stage's outcomes. -/
noncomputable def runNeutralLevel {β : Type} [DecidableEq β]
    (H : PayOutcome n K k → (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k))
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runDenseFineNeutralPay inp).bind fun o =>
    match o with
    | .done out => .pure out
    | .packets r pk => readyStep rec blk inp r (H (.packets r pk))
    | .miss r pk i s => readyStep rec blk inp r (H (.miss r pk i s))
    | .other r => readyStep rec blk inp r (H (.other r))

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- **The two layouts and the audit of a ready hand-off** ask at most
`(31/64) levelWorkBudget C_w K j + 2 · 128^3` queries and return an outcome with the guarantee of
the audit, when the children meet `MasterPost` at level `j + 1` and the hand-off meets
`HandOffSpec`. -/
theorem afterReady_spec (hCf : C_w_f1c ≤ C_w) (hCw : 128 ^ 4 ≤ C_w) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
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
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (ho : (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
      RWTree n (EnclosedLevelOutcome k))
    (hho : ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
      HandOffSpec C_w V inp blk (readyHandOff r 0 (ho steps)) steps) :
    SpecDep V (fun out q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j + 2 * 128 ^ 3 ∧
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
  refine (runDenseF1CompleteV2_spec hCf hinp hdense hBmax hcontig hr 0 (ho (pairSteps L₀ L₁)) hch
    (hho _ hch)).mono ?_
  rintro out m₄ ⟨hm₄, hpost⟩
  refine ⟨?_, hpost⟩
  push_cast
  nlinarith

end Level

/-! ## Part 6: The children of the stage's ready hand-offs

Every ready hand-off of the stage carries the children of `OracleDensePrelimV2`: the level-`(j+1)`
entrances of `OracleDensePrelim.childInput` with the debit tables of `OracleDenseStockPrelim`. So
they satisfy the class-size invariant when the call does (`classSizeInv_child`), and their active
incidences avoid the retained components of level `j` (`activePublicNotRetained_childInput`). We
follow the stage's tree to every ready leaf (`leaves_pay_child`). -/

section Children

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)


variable {n K k : ℕ}

/-- The children of a ready hand-off of version 2 satisfy the loop invariant. -/
def ChildFactV2 (K : ℕ) : V2Outcome n K k → Prop
  | .ready r => ∀ a, OracleDenseMaster.LoopI K (r.st.layout a).child
  | .done _ => True

/-- The children of a ready hand-off of the stage satisfy the loop invariant. -/
def ChildFactF (K : ℕ) : FinePrelimOutcome n K k → Prop
  | .ready r => ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child
  | .done _ => True

/-- The children of the ready hand-off of an outcome satisfy the loop invariant. -/
def ChildFactN (K : ℕ) (o : NeutralOutcome n K k) : Prop :=
  ∀ r, o.ready? = some r → ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child

/-- The children of the ready hand-off of an outcome satisfy the loop invariant. -/
def ChildFactP (K : ℕ) (o : PayOutcome n K k) : Prop :=
  ∀ r, o.ready? = some r → ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

section Walk

variable (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
  (hcs : ClassSizeInv K inp)
include hinp hdense hcs

lemma leaves_afterTestsV2_child (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    Leaves (ChildFactV2 K) (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs
  · exact .pure trivial
  · refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => fun a => ⟨?_, ?_⟩
    · exact classSizeInv_of_reader_eq
        (inp := childInput inp sv (normTable inp sv) (optMatch inp (normTable inp sv))
          (subs inp sv) (atom S (.sp (wI a))) (vWs a)) (fun _ => rfl)
        (classSizeInv_child hinp hdense hcs sv _ _ _ _ _)
    · exact OracleEncBotFull.activePublicNotRetained_childInput hinp sv (normTable inp sv)
        (optMatch inp (normTable inp sv)) (subs inp sv) (atom S (.sp (wI a))) (vWs a)

lemma leaves_layoutStageV2_child (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) :
    Leaves (ChildFactV2 K) (layoutStageV2 inp hk sv S fg zc site) := by
  unfold layoutStageV2
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure trivial
  | none => exact (Leaves.triv _).bind fun _ _ =>
      leaves_afterTestsV2_child hinp hdense hcs hk sv S fg zc site _ _ _ _

lemma leaves_stockStageV2_child (rule : SiteRule n K k) (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    Leaves (ChildFactV2 K) (stockStageV2 inp rule hk sv) := by
  classical
  unfold stockStageV2
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure trivial
  | inr S =>
      show Leaves (ChildFactV2 K) (reserveStageV2 inp rule hk sv S)
      unfold reserveStageV2
      split_ifs
      · exact .pure trivial
      · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          leaves_layoutStageV2_child hinp hdense hcs hk sv S _ _ _

omit hinp hdense hcs in
lemma finePost_child {o : V2Outcome n K k} (h : ChildFactV2 K o) :
    ChildFactF K (finePost inp o) := by
  classical
  cases o with
  | done out => trivial
  | ready r =>
      unfold finePost
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact h

lemma leaves_prelim_child : Leaves (ChildFactF K) (runFineNeutralPrelim inp) := by
  classical
  unfold runFineNeutralPrelim
  split_ifs with hk
  · refine (Leaves.triv _).bind fun sv _ => ?_
    split_ifs
    · exact (leaves_stockStageV2_child hinp hdense hcs neutralSites hk sv).map
        fun o ho => finePost_child ho
    · exact (Leaves.triv _).map fun _ _ => trivial
  · exact .pure trivial

omit hinp hdense hcs in
lemma leaves_runPackets_child (r : FinePrelimReady n K k)
    (h : ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child) : Leaves (ChildFactN K) (runPackets inp r) := by
  classical
  unfold runPackets
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => ?_
  intro r' hr'
  split_ifs at hr' <;> (simp only [NeutralOutcome.ready?, Option.some.injEq,
    reduceCtorEq] at hr') <;> (subst hr'; exact h)

lemma leaves_neutral_child : Leaves (ChildFactN K) (runDenseFineNeutral inp) := by
  classical
  unfold runDenseFineNeutral
  refine (leaves_prelim_child hinp hdense hcs).bind fun o ho => ?_
  cases o with
  | done out => exact .pure fun r h => by cases h
  | ready r =>
      dsimp only
      split_ifs
      · exact leaves_runPackets_child r ho
      · exact .pure fun r' h => by cases h; exact ho

/-- **The children of every ready hand-off of the stage satisfy the loop invariant.** -/
lemma leaves_pay_child : Leaves (ChildFactP K) (runDenseFineNeutralPay inp) := by
  classical
  unfold runDenseFineNeutralPay
  refine (leaves_neutral_child hinp hdense hcs).map fun o ho => ?_
  intro r hr
  cases o with
  | done out => cases hr
  | packets r' pk =>
      simp only [strictPost] at hr
      split_ifs at hr <;> (cases hr; exact ho _ rfl)
  | whole r' f => cases hr; exact ho _ rfl
  | other r' => cases hr; exact ho _ rfl

end Walk

end Children

/-! ## Part 7: The neutral dense level meets `MasterPost` -/

section LevelSpec

open OracleDenseLoop OracleDenseMaster OracleDenseCompCalExit OracleDenseF1Complete

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
  {inp : EnclosedLevelInput n K k}

/-- The ready hand-off of a valid outcome of the stage is valid. -/
lemma ready_valid {β : Type} [DecidableEq β] {blk : Fin k → β} {o : PayOutcome n K k}
    (ho : o.Valid C_w j₀ V inp blk) {r : FinePrelimReady n K k} (h : o.ready? = some r) :
    r.Valid j₀ V inp := by
  cases o with
  | done out => cases h
  | packets r' pk => cases h; exact ho.1
  | miss r' pk i s => cases h; exact ho.1
  | other r' => cases h; exact ho.1

/-- **The neutral dense level meets `MasterPost`** within the level budget: `31/64` for the stage,
`1/64` and the tail readings for the two layouts, and `30/64` for the audit, when the call
satisfies the class-size invariant, the child runner meets `MasterPost` at level `j + 1`, and the
hand-off of every valid ready outcome whose arms pass the test meets `HandOffSpec` on the records
of its children. -/
theorem runNeutralLevel_spec (hCp : C_w_fine_prelim ≤ C_w) (hCf : C_w_f1c ≤ C_w)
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
    (hH : ∀ o : PayOutcome n K k, o.Valid C_w j₀ V inp blk → ∀ r, o.ready? = some r →
      ArmsClose r → ∀ steps, ChildrenOK C_w j₀ V inp blk r.v2.st steps →
        HandOffSpec C_w V inp blk (readyHandOff r 0 (H o steps)) steps) :
    SpecDep V (MasterPost C_w V inp blk) (runNeutralLevel H rec blk inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hfit : (2 : ℝ) * 128 ^ 3 ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by nlinarith
  have hafter : ∀ (o : PayOutcome n K k), o.Valid C_w j₀ V inp blk → ChildFactP K o →
      ∀ r, o.ready? = some r → ∀ m₁ : ℕ, (m₁ : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      SpecDep V (fun out q => MasterPost C_w V inp blk out (m₁ + q))
        (readyStep rec blk inp r (H o)) := by
    intro o ho hcf r hro m₁ hm₁
    have hr := ready_valid ho hro
    unfold readyStep
    rcases hat : armTest inp r with _ | out
    · refine (afterReady_spec hCf hCw rec hinp hdense blk hBb hb hcontig hrec hr (hcf r hro)
        (H o) (hH o ho r hro (armsClose_of_none hat))).mono ?_
      rintro out q ⟨hq, h1, h2, h3⟩
      refine ⟨⟨?_, h1⟩, h2, h3⟩
      push_cast
      linarith
    · obtain ⟨h1, h2, h3⟩ := armTest_post (C_w := C_w) hinp hr blk hat
      refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
      simp only [add_zero]
      linarith
  unfold runNeutralLevel
  refine (OracleDenseFinePrelim.specDep_and_leaves (runDenseFineNeutralPay_spec hCp hinp hdense blk hBmax hcontig)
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

end LevelSpec

end LeanCubic.UpperBound.OracleDenseFineNeutralComplete
