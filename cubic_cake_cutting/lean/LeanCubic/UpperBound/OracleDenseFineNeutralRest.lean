import LeanCubic.UpperBound.OracleDenseFineNeutralPass
import LeanCubic.UpperBound.OracleDenseSmallEPayExits

/-!
# Section F.5 on the awarded holdings of passed packets

`OracleDenseFineNeutralPass` builds the branch of passed packets in the neutral regime, and leaves
the stages after the children as an input (`PassStages.rest`). This module builds the last of
these stages: Section F.5 on the layouts that the children's matchings actually received, after
the posted audit and the probe. We want it to return a verified outcome with the guarantee of the
audit, or valid data for the unfunded exit of `OracleDenseFineNeutralPass`, within `(16/64)` of the
level budget (`runMultiReserveF5_spec`).

## The idea

Once layout `a` stops at the matching `M_a`, the holder of the front of a neutral pair takes `P_s`
alone or `Q_s ⊔ I_s`. The taken packets sit at their fronts, and the packets of the pairs without a
neutral back sit at the depot (`awHold_nb`). The paper keeps the untaken packets of the neutral pairs
in the reserve with the remainder (`remSlots_nb`). In the formalization this reserve is a list of up
to `m + 1` slots, and every account of Section F.5 would hold one slot for each of them. An account
returned at level `j` may hold at most `divSlotCap K j` slots, and `m` can exceed this cap by far
(`OracleDenseHandOff.divSlotCap_succ_le_stockM` gives `divSlotCap K (j + 1) ≤ m`, not the reverse).

Luckily, the packets are tiny. Each one is worth at most `q / 2` of `c_i`, with `q = N^{-498}`, so
all of them together are worth at most `k q / 2` of `c_i` (`untakenNb_le`). So we park every untaken
packet at the depot as well (`holdF5`), and keep only the remainder `pk.rem` in the reserve. Parking
raises every row's shortfall by at most the packets' value (`short_holdF5`). Together with the
packet error `2 k e_back` of the awarded holdings, this is at most `k q + 4 k e_back` of the
remainder (`pkt_le`), which the tolerance of Section F.5 absorbs, as it absorbs the packet error
of `OracleDenseF5Recut.ProbeInput`. With a reserve of one slot, Section F.5 of
`OracleDenseAuditF5` runs as it is.

## The protocol

1. *The readings.* Read both layouts' held charts and the remainder in every reader.
2. *Section F.5* (`OracleDenseAuditF5.runF5SettleOrDivide`, without a payment plan) on the data of
   the awarded holdings (`mkF5NB`). The retained layout `dst` holds the shell `T_dst` in its
   consecutive cut and the anchor host at the depot, and the source layout holds both whole at the
   depot, with the home backups of Lemma A.2.
3. *After close shares* (`smallEStageNB`), read the anchor `R` and decide. If every row values `R`
   below `N^{-83} c_i`, no demand is funded, and the stage hands the unfunded exit its data
   (`unfIn`). Otherwise some row's anchor holds at least `N^{-83} c_i`, and the funded exit pays
   (`FundedExit`, an input).

## What the module proves

* *The awarded holdings* (Part 1). With the held chart held, the awarded holdings and the reserve
  `remSlots_nb` partition the working slot (`awCoverNB`), and the reserve is worth between half of
  `c_i` and `c_i` (`remNB_facts`). Parking the untaken packets at the depot keeps a cover with the
  remainder alone (`holdF5_cover`).
* *The hypotheses of Section F.5* (Part 2). We record what the posted audit and the probe hand to
  this stage (`MultiF5Hyp`), and prove `OracleDenseAuditF5.F5Hyp` for the data of the awarded
  holdings (`mkF5NB_hyp`). The source layout pays for the swaps of its hosts with the stock's
  interchange error `5 e_0 c_i`, which its own slack absorbs (`swap_coef`).
* *Two outcomes cannot happen* (Part 3). Small crops give the bank bound of the source layout with
  small demands (`smallCrops_false`). Close shares on a held chart above `N^{-600}` of some account
  give every row half of this share, which is the bank bound of the retained layout with demands
  below `4 N^{-645}` of the chart (`sig_false`). Both contradict the failed restorations.
* *The unfunded exit* (Part 3). Its data are valid (`unfIn_valid`): the held chart is at most
  `N^{-600}` of every account, every account is at most `(3/2) c_i`, every demand is below
  `N^{-83} c_i / K_tax`, and the posted probe bounds the matching's shortfall.
* *The stage* (Part 3). `runMultiReserveF5_spec`: within `(16/64)` of the level budget, every
  outcome meets `PassOut.Valid`.

## Where this departs from the prompt

* *The reserve has one slot, the remainder* (see the idea). The stage with a reserve of several
  slots can be built and verified, but its accounts break the cap `divSlotCap K j` of
  `OracleDenseF1Complete.AuditPost`. The prompt's premise `m ≤ divSlotCap K (j + 1)` is false.
* *The failed restoration has the form of the bank bound* (`MultiF5Hyp.keepFails`), as in
  `OracleDenseF5Recut.ProbeInput.Valid.no_sig_keepFails`. The prompt's premise
  `listVal(remSlots_nb) ≤ 4 v^eff(E)` is too strong for a chart that keeps only `N^{-600}` of an
  account, so it could not rule out a significant chart.
* *The hand-over records the last child of each layout* (`MultiF5Hyp.last`): its held chart and its
  perfect matching. On the ready state these follow from `OracleDenseF5Recut.last_child_facts`,
  which needs the audit extension that the posted state does not have yet.
* *The arm test is not part of the hand-over.* The stage does not use it, and a structure field
  with its strict inequality against `δt k` makes the kernel recurse too deeply.
* *The unfunded test asks every row*: `R_a < N^{-83} c_a` for all `a`, which is exactly the field
  `UnfundedIn.Valid.unfunded`, so the test needs no attaining row.

## What the module does not build

* *The funded exit* (`FundedExit.Valid`): Lemma D.1 and Proposition 3.3.4 on the pool
  `[pk.rem, R]`, and the one-step extension of the anchor that the exchange needs.
  `OracleDenseFinePayExits` builds these payments on the intact grants of the probe's state, and
  its exits read the fragmentation of the intact layouts (`RunHyp`).
* *The fragmentation of the returned outcomes* (`NBFragOK`): the extended invariant for grants
  built on the awarded holdings, with the taken packets at their fronts, the flipped arms and the
  untaken packets at the depot.
* *The posted audit and the probe*, which hand this stage its inputs (`MultiF5Hyp`).
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralRest

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The awarded holdings, and the untaken packets at the depot

Once layout `a` stops at the matching `M_a`, the holder of the front of a neutral pair takes `P_s`
alone or `Q_s ⊔ I_s` (`OracleDenseFineNeutralPass.Taken`). We want the layout that the matching
received. The taken packets sit at their fronts, the packets of the pairs without a neutral back go
to the depot, and the untaken packets of the neutral pairs stay in the reserve with the remainder
(`remSlots_nb`). The held chart of the layout's last child stays held as well. We prove that these
holdings, the held chart and the reserve partition the working slot (`awCoverNB`), and that the
reserve is worth between half of `c_i` and `c_i` in every row (`remNB_facts`).

Section F.5 then wants a reserve of one slot, so we also park the untaken packets at the depot
(`holdF5`). This keeps a cover with the remainder alone (`holdF5_cover`), and raises every row's
shortfall by at most the value of these packets (`short_holdF5`), which is at most `k q / 2` of
`c_i` (`untakenNb_le`). -/

/-! ### Values of lists of slots -/

section ListVal

lemma listVal_nonneg' (v : CakeValuation) (L : List CakeSlot) : 0 ≤ listVal v L := by
  unfold listVal
  exact List.sum_nonneg fun x hx => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx
    exact v.val_nonneg _

lemma listVal_append (v : CakeValuation) (L₁ L₂ : List CakeSlot) :
    listVal v (L₁ ++ L₂) = listVal v L₁ + listVal v L₂ := by
  simp [listVal]

/-- The value of a disjoint list of slots is the value of its union. -/
lemma listVal_eq_val (v : CakeValuation) {L : List CakeSlot} (h : PwDisj L) :
    listVal v L = v.val (TK.slotListSet L) := by
  unfold listVal
  exact (TK.val_slotListSet_eq_sum v L h).symm

end ListVal

section AwardNB

open LeanCubic.UpperBound.OracleDensePrelimV2 (mem_sls)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

variable (inp) in
/-- The packets of the pairs without a neutral back. -/
noncomputable def nonNb (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) :
    List CakeSlot :=
  (Finset.univ.filter fun s => s ∉ nbR inp r).toList.map pk.I

open Classical in
variable (inp) in
/-- **The reserve of the awarded layout**: the untaken packets of the neutral pairs and the
remainder. -/
noncomputable def remSlots_nb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : List CakeSlot :=
  (Finset.univ.filter fun s => s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s).toList.map pk.I ++
    [pk.rem]

variable (inp) in
/-- **The awarded holdings**: the awarded holdings of `OracleDenseFineNeutralPass`, with the packets
of the pairs without a neutral back at the depot. -/
noncomputable def awHold_nb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k) :
    Fin k → List CakeSlot :=
  fun l => awHold inp hk r pk X M l ++ if l = depot₀ inp then nonNb inp r pk else []

variable (inp) in
/-- An account that the covers of `C0CoverP` do not read. -/
def dummyAcct : EnclosedAccount k := ⟨fun _ => [], [], inp.G, inp.M₀⟩

variable (inp) in
/-- Layout `a` with its recut grants `cg` and the further pieces `Xe`. -/
noncomputable def layX (a : Fin 2) (cg Xe : Fin k → List CakeSlot) : CalExitIn n K k :=
  ⟨a, cg, Xe, dummyAcct inp, 0⟩

/-- **Moving a list from one title to the remainder** keeps a cover. -/
theorem slotCover_moveFrom {W : CakeSlot} {g : Fin k → List CakeSlot} {A B : List CakeSlot}
    {l₀ : Fin k} (h : SlotCover W (fun l => g l ++ if l = l₀ then A else []) B) :
    SlotCover W g (A ++ B) := by
  have hA : PwDisj A := by
    have := h.grants_pw l₀
    rw [ite_eq_left rfl] at this
    exact (pwDisj_append_iff.mp this).2.1
  have hsub : ∀ l, TK.slotListSet (g l) ⊆
      TK.slotListSet (g l ++ if l = l₀ then A else []) := by
    intro l; rw [TK.slotListSet_append]; exact Set.subset_union_left
  have hAsub : TK.slotListSet A ⊆ TK.slotListSet (g l₀ ++ if l₀ = l₀ then A else []) := by
    rw [ite_eq_left rfl, TK.slotListSet_append]; exact Set.subset_union_right
  have hgA : Disjoint (TK.slotListSet (g l₀)) (TK.slotListSet A) := by
    have := h.grants_pw l₀
    rw [ite_eq_left rfl] at this
    exact (pwDisj_append_iff.mp this).2.2
  refine ⟨fun l => ?_, ?_, fun l₁ l₂ hne => (h.grants_disj hne).mono (hsub l₁) (hsub l₂),
    fun l => ?_, ?_⟩
  · have := h.grants_pw l
    exact (pwDisj_append_iff.mp this).1
  · refine pwDisj_append_iff.mpr ⟨hA, h.rest_pw, (h.grants_rest_disj l₀).mono_left hAsub⟩
  · rw [TK.slotListSet_append]
    refine Disjoint.union_right ?_ ((h.grants_rest_disj l).mono_left (hsub l))
    by_cases hl : l = l₀
    · subst hl; exact hgA
    · exact (h.grants_disj hl).mono (hsub l) hAsub
  · have hc := h.cover
    rw [TK.slotListSet_append, ← hc]
    have e : (⋃ l, TK.slotListSet (g l ++ if l = l₀ then A else [])) =
        (⋃ l, TK.slotListSet (g l)) ∪ TK.slotListSet A := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, TK.slotListSet_append]
      constructor
      · rintro ⟨l, hx | hx⟩
        · exact Or.inl ⟨l, hx⟩
        · by_cases hl : l = l₀
          · rw [ite_eq_left hl] at hx; exact Or.inr hx
          · rw [ite_eq_right hl] at hx; simp at hx
      · rintro (⟨l, hx⟩ | hx)
        · exact ⟨l, Or.inl hx⟩
        · exact ⟨l₀, Or.inr (by rw [ite_eq_left rfl]; exact hx)⟩
    rw [e, Set.union_assoc]

/-- The slots of a filtered list of packets. -/
lemma sls_filter_pk (p : Fin r.v2.lay.S.numForeground → Prop) [DecidablePred p] :
    TK.slotListSet ((Finset.univ.filter p).toList.map pk.I) =
      ⋃ (s : Fin r.v2.lay.S.numForeground) (_ : p s), (pk.I s).toSet := by
  ext z
  simp only [mem_sls, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨T, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩
    exact ⟨pk.I s, ⟨s, hs, rfl⟩, hz⟩

/-- **The untaken packets are the packets without a neutral back and the untaken neutral ones.** -/
lemma nonNb_remNB_facts (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    PwDisj (nonNb inp r pk ++ remSlots_nb inp hk r pk M) ∧
      TK.slotListSet (nonNb inp r pk ++ remSlots_nb inp hk r pk M) =
        TK.slotListSet (remSlots inp hk r pk M) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold nonNb remSlots_nb
    refine pwDisj_append_iff.mpr ⟨pk_list_disj hpk _, pwDisj_append_iff.mpr
      ⟨pk_list_disj hpk _, pwDisj_singleton _, ?_⟩, ?_⟩
    · rw [TK.slotListSet_singleton, sls_filter_pk]
      exact Set.disjoint_iUnion₂_left.mpr fun s _ => pk_rem_disj hpk s
    · rw [TK.slotListSet_append, TK.slotListSet_singleton, sls_filter_pk, sls_filter_pk]
      refine Disjoint.union_right ?_ (Set.disjoint_iUnion₂_left.mpr fun s _ => pk_rem_disj hpk s)
      refine Set.disjoint_iUnion₂_left.mpr fun s hs => Set.disjoint_iUnion₂_right.mpr fun t ht => ?_
      exact pk_disj hpk fun h => hs (h ▸ ht.1)
  · unfold nonNb remSlots_nb remSlots untaken
    simp only [TK.slotListSet_append, TK.slotListSet_singleton, sls_filter_pk]
    rw [← Set.union_assoc]
    congr 1
    ext z
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨s, hs, hz⟩ | ⟨s, hs, hz⟩)
      · exact ⟨s, fun ht => hs ht.1, hz⟩
      · exact ⟨s, hs.2, hz⟩
    · rintro ⟨s, hs, hz⟩
      by_cases hn : s ∈ nbR inp r
      · exact Or.inr ⟨s, ⟨hn, hs⟩, hz⟩
      · exact Or.inl ⟨s, hn, hz⟩

/-- The holdings of the layout with its held chart parked at the depot are those without it, plus
the held chart at the depot. -/
lemma awHold_park_perm (hk : 1 ≤ k) (a : Fin 2) (cg : Fin k → List CakeSlot)
    (E : List (TK.WeightedSlot (Fin k))) (M : Fin k ≃ Fin k) (l : Fin k) :
    (awHold inp hk r pk (layX inp a cg (parkE inp (fun _ => []) E)) M l).Perm
      (awHold inp hk r pk (layX inp a cg (fun _ => [])) M l ++
        if l = depot₀ inp then E.map TK.WeightedSlot.slot else []) := by
  unfold awHold OracleLastStep2.ownedHold awBase calBase parkE layX
  simp only [List.nil_append, List.append_nil]
  have e : (if depot₀ inp = l then E.map TK.WeightedSlot.slot else []) =
      (if l = depot₀ inp then E.map TK.WeightedSlot.slot else []) := by
    by_cases h : l = depot₀ inp
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [e]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-- **The awarded holdings, the held chart and the reserve partition the working slot.** -/
theorem awCoverNB (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    {a : Fin 2} {cg : Fin k → List CakeSlot} {E : List (TK.WeightedSlot (Fin k))}
    (hX : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet)
      (calBase r (layX inp a cg (parkE inp (fun _ => []) E)))
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (M : Fin k ≃ Fin k) :
    SlotCover inp.W_slot (awHold_nb inp hk r pk (layX inp a cg (fun _ => [])) M)
      (E.map TK.WeightedSlot.slot ++ remSlots_nb inp hk r pk M) := by
  have h0 := awCover hr hpk hk hX M
  have h1 : SlotCover inp.W_slot (fun l => awHold inp hk r pk (layX inp a cg (fun _ => [])) M l ++
      if l = depot₀ inp then E.map TK.WeightedSlot.slot else []) (remSlots inp hk r pk M) :=
    (OracleDenseG3F5Bridge.cover_perm (OracleDenseAuditG3.SetCover.ofSlotCover h0)
      (awHold_park_perm hk a cg E M)).toSlotCover
  have h2 := slotCover_moveFrom h1
  obtain ⟨hpw, hset⟩ := nonNb_remNB_facts hpk hk M
  have h3 : SlotCover inp.W_slot (awHold inp hk r pk (layX inp a cg (fun _ => [])) M)
      (nonNb inp r pk ++ (E.map TK.WeightedSlot.slot ++ remSlots_nb inp hk r pk M)) := by
    refine SlotCover.congr_rest h2 ?_ ?_
    · have hE : PwDisj (E.map TK.WeightedSlot.slot) := (pwDisj_append_iff.mp h2.rest_pw).1
      have hER : Disjoint (TK.slotListSet (E.map TK.WeightedSlot.slot))
          (TK.slotListSet (remSlots inp hk r pk M)) := (pwDisj_append_iff.mp h2.rest_pw).2.2
      have hn := pwDisj_append_iff.mp hpw
      refine pwDisj_append_iff.mpr ⟨hn.1, pwDisj_append_iff.mpr ⟨hE, hn.2.1, ?_⟩, ?_⟩
      · refine hER.mono_right ?_
        rw [← hset, TK.slotListSet_append]; exact Set.subset_union_right
      · rw [TK.slotListSet_append]
        refine Disjoint.union_right ?_ hn.2.2
        refine (hER.mono_right ?_).symm
        rw [← hset, TK.slotListSet_append]; exact Set.subset_union_left
    · rw [TK.slotListSet_append, TK.slotListSet_append, TK.slotListSet_append, ← hset,
        TK.slotListSet_append]
      ext z; simp only [Set.mem_union]; tauto
  exact OracleDenseSmallEPayExits.slotCover_moveTo (depot₀ inp) h3

/-- **The reserve of the awarded layout**: at most `m + 1` slots inside `C_0`, disjoint, and worth
between half of `c_a` and `c_a` in every row. -/
theorem remNB_facts (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    (remSlots_nb inp hk r pk M).length ≤ r.v2.lay.S.numForeground + 1 ∧
      PwDisj (remSlots_nb inp hk r pk M) ∧
      TK.slotListSet (remSlots_nb inp hk r pk M) ⊆ r.v2.lay.S.C0.toSet ∧
      ∀ a, inp.mval V a pk.rem.toSet ≤ listVal (V (inp.reader a)) (remSlots_nb inp hk r pk M) ∧
        cR r a ≤ 2 * listVal (V (inp.reader a)) (remSlots_nb inp hk r pk M) ∧
        listVal (V (inp.reader a)) (remSlots_nb inp hk r pk M) ≤ cR r a := by
  classical
  have hpw : PwDisj (remSlots_nb inp hk r pk M) :=
    (pwDisj_append_iff.mp (nonNb_remNB_facts hpk.toValid hk M).1).2.1
  have hsub : TK.slotListSet (remSlots_nb inp hk r pk M) ⊆ r.v2.lay.S.C0.toSet := by
    intro z hz
    obtain ⟨S, hS, hzS⟩ := mem_sls.mp hz
    unfold remSlots_nb at hS
    rcases List.mem_append.mp hS with hS | hS
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hS
      exact pk_sub_C0 hpk.toValid s hzS
    · rw [List.mem_singleton.mp hS] at hzS
      exact rem_sub_C0 hpk.toValid hzS
  refine ⟨?_, hpw, hsub, fun a => ?_⟩
  · unfold remSlots_nb
    simp only [List.length_append, List.length_map, Finset.length_toList, List.length_singleton]
    have := Finset.card_le_univ
      (Finset.univ.filter fun s => s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s)
    rw [Fintype.card_fin] at this
    omega
  · have h1 : inp.mval V a pk.rem.toSet ≤
        listVal (V (inp.reader a)) (remSlots_nb inp hk r pk M) := by
      unfold remSlots_nb
      rw [listVal_append]
      have e : listVal (V (inp.reader a)) [pk.rem] = inp.mval V a pk.rem.toSet := by
        simp [listVal, EnclosedLevelInput.mval]
      rw [e]
      have := listVal_nonneg' (V (inp.reader a)) ((Finset.univ.filter fun s =>
        s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s).toList.map pk.I)
      linarith
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
    have h3 : listVal (V (inp.reader a)) (remSlots_nb inp hk r pk M) ≤ cR r a := by
      rw [listVal_eq_val _ hpw, cR_eq hinp hr a]
      exact (V (inp.reader a)).val_mono hsub
    exact ⟨h1, by linarith, h3⟩

open Classical in
variable (inp) in
/-- The untaken packets of the neutral pairs. -/
noncomputable def untakenNb (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : List CakeSlot :=
  (Finset.univ.filter fun s => s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s).toList.map pk.I

lemma remSlots_nb_eq (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    remSlots_nb inp hk r pk M = untakenNb inp hk r pk M ++ [pk.rem] := rfl

variable (inp) in
/-- **The holdings of Section F.5**: the awarded holdings with every untaken packet at the depot.
Only the remainder `pk.rem` stays in the reserve. -/
noncomputable def holdF5 (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (X : CalExitIn n K k) (M : Fin k ≃ Fin k) :
    Fin k → List CakeSlot :=
  fun l => awHold_nb inp hk r pk X M l ++ if l = depot₀ inp then untakenNb inp hk r pk M else []

/-- **The holdings of Section F.5, the held chart and the remainder partition the working slot.** -/
theorem holdF5_cover (hk : 1 ≤ k) {X : CalExitIn n K k} {M : Fin k ≃ Fin k}
    {E : List (TK.WeightedSlot (Fin k))}
    (h : SlotCover inp.W_slot (awHold_nb inp hk r pk X M)
      (E.map TK.WeightedSlot.slot ++ remSlots_nb inp hk r pk M)) :
    SlotCover inp.W_slot (holdF5 inp hk r pk X M) (E.map TK.WeightedSlot.slot ++ [pk.rem]) := by
  rw [remSlots_nb_eq] at h
  have hpw := h.rest_pw
  have h1 : SlotCover inp.W_slot (awHold_nb inp hk r pk X M)
      (untakenNb inp hk r pk M ++ (E.map TK.WeightedSlot.slot ++ [pk.rem])) := by
    refine SlotCover.congr_rest h ?_ ?_
    · have hp : (E.map TK.WeightedSlot.slot ++ (untakenNb inp hk r pk M ++ [pk.rem])).Perm
          (untakenNb inp hk r pk M ++ (E.map TK.WeightedSlot.slot ++ [pk.rem])) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      exact (hp.pairwise_iff (fun {_ _} hd => Disjoint.symm hd)).mp hpw
    · simp only [TK.slotListSet_append]
      ext z; simp only [Set.mem_union]; tauto
  exact OracleDenseSmallEPayExits.slotCover_moveTo (depot₀ inp) h1

/-- Every row's score on the holdings of Section F.5 is its score on the awarded holdings, plus the
untaken packets at the depot. -/
lemma score_holdF5 (hk : 1 ≤ k) {X : CalExitIn n K k} {M : Fin k ≃ Fin k}
    {rest : List CakeSlot} (h : SlotCover inp.W_slot (holdF5 inp hk r pk X M) rest)
    (a l : Fin k) :
    inp.score V (holdF5 inp hk r pk X M) a l = inp.score V (awHold_nb inp hk r pk X M) a l +
      (if l = depot₀ inp then listVal (V (inp.reader a)) (untakenNb inp hk r pk M) else 0) := by
  have hpw := h.grants_pw l
  unfold holdF5 at hpw
  have hd := (pwDisj_append_iff.mp hpw).2.2
  unfold EnclosedLevelInput.score
  rw [show holdF5 inp hk r pk X M l = awHold_nb inp hk r pk X M l ++
    (if l = depot₀ inp then untakenNb inp hk r pk M else []) from rfl, mval_append a hd]
  by_cases hl : l = depot₀ inp
  · rw [ite_eq_left hl, ite_eq_left hl]
    have hu : PwDisj (untakenNb inp hk r pk M) := by
      have := (pwDisj_append_iff.mp hpw).2.1
      rwa [ite_eq_left hl] at this
    rw [listVal_eq_val _ hu]
    unfold EnclosedLevelInput.mval
    ring
  · rw [ite_eq_right hl, ite_eq_right hl]
    simp [EnclosedLevelInput.mval]

/-- **Parking the untaken packets at the depot** raises every row's shortfall by at most their
value. -/
theorem short_holdF5 (hk : 1 ≤ k) {X : CalExitIn n K k} {M : Fin k ≃ Fin k}
    {rest : List CakeSlot} (h : SlotCover inp.W_slot (holdF5 inp hk r pk X M) rest)
    (hM : inp.G.IsPerfectMatching M) (E : List (TK.WeightedSlot (Fin k))) (a : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp (holdF5 inp hk r pk X M) E) M a ≤
      inp.G.rowShortfall (effScoreOf V inp (awHold_nb inp hk r pk X M) E) M a +
        listVal (V (inp.reader a)) (untakenNb inp hk r pk M) := by
  refine OracleDenseCompCalExit.rowShortfall_le_of hM fun l hl => ?_
  have h1 := BipOpenGraph.sub_le_rowShortfall (effScoreOf V inp (awHold_nb inp hk r pk X M) E) M hl
  unfold effScoreOf at h1 ⊢
  rw [score_holdF5 hk h a l, score_holdF5 hk h a (M a)]
  have hP := listVal_nonneg' (V (inp.reader a)) (untakenNb inp hk r pk M)
  have h2 : (if l = depot₀ inp then listVal (V (inp.reader a)) (untakenNb inp hk r pk M) else 0) ≤
      listVal (V (inp.reader a)) (untakenNb inp hk r pk M) := by split_ifs <;> linarith
  have h3 : 0 ≤ (if M a = depot₀ inp then listVal (V (inp.reader a)) (untakenNb inp hk r pk M)
      else 0) := by split_ifs <;> linarith
  linarith

/-- **The packets are small**: all of them together are worth at most `k q / 2` of `c_a`, with
`q = N^{-498}`. -/
theorem untakenNb_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (a : Fin k) :
    listVal (V (inp.reader a)) (untakenNb inp hk r pk M) ≤
      (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) * cR r a := by
  classical
  have hc := cR_nonneg' hinp hr a
  have e : listVal (V (inp.reader a)) (untakenNb inp hk r pk M) =
      ∑ s ∈ Finset.univ.filter (fun s => s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s), pk.vals a s := by
    unfold untakenNb listVal
    rw [List.map_map, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (hpk.vals a s).symm
  rw [e]
  have h1 : ∑ s ∈ Finset.univ.filter (fun s => s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s),
      pk.vals a s ≤ ∑ s, pk.vals a s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun s _ _ => vals_nonneg hpk.toValid a s
  have h2 : ∀ s, pk.vals a s ≤ (yR r s + OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k) *
      cR r a := by
    intro s
    have := (abs_le.mp (hpk.pass a s)).2
    linarith
  have h3 : ∑ s, pk.vals a s ≤ ∑ s, (yR r s + OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k) *
      cR r a := Finset.sum_le_sum fun s _ => h2 s
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h3
  have hy := sum_yR_le hr hreg.1 hk
  have hκ := κN_le hk
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have hκ0 : 0 ≤ OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k :=
    (κN_pos (OracleDenseC2Prelim.yp_pos hk 498)).le
  have h4 : (r.v2.lay.S.numForeground : ℝ) * OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k ≤
      (k : ℝ) * (OracleDenseC2Prelim.qS k / 4) := by
    calc (r.v2.lay.S.numForeground : ℝ) * OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k
        ≤ (k : ℝ) * OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k :=
          mul_le_mul_of_nonneg_right hm hκ0
      _ ≤ (k : ℝ) * (OracleDenseC2Prelim.qS k / 4) :=
          mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg k)
  have h5 : (∑ s, yR r s + (r.v2.lay.S.numForeground : ℝ) *
      OracleDenseFineNeutral.κN (OracleDenseC2Prelim.qS k) k) * cR r a ≤
      (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) * cR r a := by
    apply mul_le_mul_of_nonneg_right _ hc
    linarith
  linarith

end AwardNB

/-! ## Part 2: The audit data on the awarded holdings

We build the data of `OracleDenseAuditF5` from the posted state after the children (`mkF5NB`). The
retained layout is `dst` and the source layout is the other one. In both, the holdings are those of
Part 1 for the stopped matching (`holdNB`), the held chart is the last child's, and the reserve is
the remainder `pk.rem`. As in `OracleDenseF5Recut.mkF5Data`, the retained layout holds the shell
`T_dst` in its consecutive cut and the anchor host at the depot, and the source layout holds both
whole at the depot, with the home backups that Lemma A.2 swaps. The packets and the arms never
touch the special slots, so the holdings keep these pieces where the layout placed them
(`mem_holdNB`). -/

section Data

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch shellByPos homeB)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (srcRestOf)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ}

variable (inp : EnclosedLevelInput n K k) in
/-- **The awarded holdings of layout `a`**, with its recut grants and its stopped matching: the
taken packets at their fronts, the packets of the pairs without a neutral back at the depot, and
the untaken packets of the neutral pairs in the reserve. -/
noncomputable def awNB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (a : Fin 2) : Fin k → List CakeSlot :=
  awHold_nb inp hk r pk (layX inp a (recut a) (fun _ => [])) (recMatch inp.M₀ (steps a))

variable (inp : EnclosedLevelInput n K k) in
/-- **The holdings of Section F.5 in layout `a`**: the awarded holdings with every untaken packet at
the depot. -/
noncomputable def holdNB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (a : Fin 2) : Fin k → List CakeSlot :=
  holdF5 inp hk r pk (layX inp a (recut a) (fun _ => [])) (recMatch inp.M₀ (steps a))

variable (inp : EnclosedLevelInput n K k) in
/-- The reserve of layout `a` after its stopped matching. -/
noncomputable def remNB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (steps : Fin 2 → List (ChildStep n K k))
    (a : Fin 2) : List CakeSlot :=
  remSlots_nb inp hk r pk (recMatch inp.M₀ (steps a))

open Classical in
variable (inp : EnclosedLevelInput n K k) in
/-- The base of the retained layout: its awarded holdings without the shell grant and, at the
depot, without the anchor host. -/
noncomputable def baseNB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (dst : Fin 2) (l : Fin k) : List CakeSlot :=
  if l = depot₀ inp then
    ((holdNB inp hk r pk steps recut dst l).erase ((r.v2.st.layout dst).shellGrants l)).erase
      r.v2.st.anchorHost
  else (holdNB inp hk r pk steps recut dst l).erase ((r.v2.st.layout dst).shellGrants l)

variable (inp : EnclosedLevelInput n K k) in
/-- **The audit data of Section F.5 on the awarded holdings**, with retained layout `dst`, the
recorded effective values `sR`, `sS` of the two held charts, and the demands `dem`. The reserve of
both layouts is the remainder `pk.rem`, and the reserve values `c_i^0` of Lemma C.4 are the values
`c_i` of `C_0`. -/
noncomputable def mkF5NB (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (dst : Fin 2)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst))
    (sR sS dem : Fin k → ℝ) : F5Data k where
  hk := hk
  titleOrder := shellTitle (depot₀ inp)
  shell := atom r.v2.lay.S (.sp (tI dst))
  shellGrants := shellByPos inp r.v2.st dst
  hPart := hP
  anchorHost := r.v2.st.anchorHost
  base := baseNB inp hk r pk steps recut dst
  E := recHeld (steps dst)
  sRec := sR
  C := some pk.rem
  M := recMatch inp.M₀ (steps dst)
  srcRest := srcRestOf r.v2.st.anchorHost (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0)
    (homeB r.v2 1) (depot₀ inp) (holdNB inp hk r pk steps recut dst.rev)
  srcE := recHeld (steps dst.rev)
  srcSRec := sS
  srcC := some pk.rem
  srcM := recMatch inp.M₀ (steps dst.rev)
  demand := dem
  Ktax := KtaxF k
  c0 := cR r

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- The pieces of the layout other than the arms stay in the awarded holdings. -/
lemma mem_holdNB {hk : 1 ≤ k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot} {a : Fin 2} {l : Fin k} {S : CakeSlot}
    (hS : S ∈ placedNoArms r.v2.lay a l) : S ∈ holdNB inp hk r pk steps recut a l := by
  unfold holdNB holdF5 awHold_nb awHold OracleLastStep2.ownedHold awBase calBase layX
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS))))

lemma mem_pNA_sg (L : LayV2 k P) (a : Fin 2) (t : Fin k) : L.sg a t ∈ placedNoArms L a t := by
  simp [placedNoArms]

lemma mem_pNA_home (L : LayV2 k P) (a : Fin 2) (t : Fin k) (b : Fin 2) :
    atom L.S (.home t b) ∈ placedNoArms L a t := by
  fin_cases b <;> simp [placedNoArms]

lemma mem_pNA_sp (L : LayV2 k P) (a : Fin 2) {t : Fin k} (ht : t = L.d) {i : Fin 8}
    (hi : i ∈ [wO a, tO a, 6, 2, 3, 7]) : atom L.S (.sp i) ∈ placedNoArms L a t := by
  subst ht
  unfold placedNoArms extraV2
  simp only [ite_true, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl ⟨.sp i, by simpa using hi, rfl⟩)

/-- The pieces that the source layout's swaps need lie in its awarded holdings. -/
lemma holdNB_swap_mem (hr : r.Valid j₀ V inp) {hk : 1 ≤ k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (src : Fin 2) :
    r.v2.st.anchorHost ∈ holdNB inp hk r pk steps recut src (depot₀ inp) ∧
    atom r.v2.lay.S (.sp (tI src.rev)) ∈ holdNB inp hk r pk steps recut src (depot₀ inp) ∧
    (∀ l, homeB r.v2 0 l ∈ holdNB inp hk r pk steps recut src l) ∧
    (∀ l, homeB r.v2 1 l ∈ holdNB inp hk r pk steps recut src l) := by
  have hd : depot₀ inp = r.v2.lay.d := hr.v2.lay_d.symm
  refine ⟨?_, ?_, fun l => mem_holdNB (mem_pNA_home _ src l 0),
    fun l => mem_holdNB (mem_pNA_home _ src l 1)⟩
  · rw [hr.v2.anchor]; exact mem_holdNB (mem_pNA_sp _ src hd (by simp))
  · rw [← OracleDenseC2Prelim.tO_eq]; exact mem_holdNB (mem_pNA_sp _ src hd (by simp))

/-- **The retained grants are the awarded holdings, reordered.** -/
lemma retGrantsNB_perm (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {hk : 1 ≤ k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot} (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst))
    (sR sS dem : Fin k → ℝ) (l : Fin k) :
    (holdNB inp hk r pk steps recut dst l).Perm
      ((mkF5NB inp hk r pk dst steps recut hP sR sS dem).retGrants
        (mkF5NB inp hk r pk dst steps recut hP sR sS dem).shellGrants
        [(mkF5NB inp hk r pk dst steps recut hP sR sS dem).anchorHost] l) := by
  classical
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem
  have hS : d.shellGrants (d.titleOrder.symm l) = (r.v2.st.layout dst).shellGrants l := by
    show shellByPos inp r.v2.st dst ((shellTitle (depot₀ inp)).symm l) = _
    unfold shellByPos; rw [Equiv.apply_symm_apply]
  have hz : (d.titleOrder.symm l).val = 0 ↔ l = depot₀ inp := by
    rw [d.pos_zero_iff]
    show l = shellTitle (depot₀ inp) ⟨0, hk⟩ ↔ _
    rw [shellTitle_zero hk]
  have hsg : ∀ l, (r.v2.st.layout dst).shellGrants l ∈ holdNB inp hk r pk steps recut dst l := by
    intro l
    rw [(hr.v2.shells dst).1]
    exact mem_holdNB (mem_pNA_sg _ dst l)
  obtain ⟨hAne⟩ : (∀ l, r.v2.st.anchorHost ≠ (r.v2.st.layout dst).shellGrants l) ∧ True :=
    ⟨(OracleDenseF5Recut.anchor_facts_v2 hinp hr.v2 dst).2, trivial⟩
  have hAd : r.v2.st.anchorHost ∈ holdNB inp hk r pk steps recut dst (depot₀ inp) := by
    have hd : depot₀ inp = r.v2.lay.d := hr.v2.lay_d.symm
    rw [hr.v2.anchor]; exact mem_holdNB (mem_pNA_sp _ dst hd (by simp))
  unfold F5Data.retGrants F5Data.shellPart
  rw [hS]
  change (holdNB inp hk r pk steps recut dst l).Perm
    (((r.v2.st.layout dst).shellGrants l ::
      if (d.titleOrder.symm l).val = 0 then [r.v2.st.anchorHost] else []) ++
      baseNB inp hk r pk steps recut dst l)
  unfold baseNB
  by_cases hl : l = depot₀ inp
  · have h0 : (d.titleOrder.symm l).val = 0 := hz.mpr hl
    rw [ite_eq_left h0, ite_eq_left hl]
    subst hl
    have h1 := List.perm_cons_erase (hsg (depot₀ inp))
    have hA1 : r.v2.st.anchorHost ∈ (holdNB inp hk r pk steps recut dst (depot₀ inp)).erase
        ((r.v2.st.layout dst).shellGrants (depot₀ inp)) :=
      (List.mem_erase_of_ne (hAne _)).mpr hAd
    have h2 := List.perm_cons_erase hA1
    have h3 := h1.trans (h2.cons _)
    simpa using h3
  · have h0 : ¬ (d.titleOrder.symm l).val = 0 := fun h => hl (hz.mp h)
    rw [ite_eq_right h0, ite_eq_right hl]
    simpa using List.perm_cons_erase (hsg l)

end Data

/-! ### What the posted audit and the probe hand over, and the hypotheses of the stage -/

section Hyp

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  homeB SignedRecutWit spareHost)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (srcRestOf SwapHyp swap_cover swap_shortfall_le
  cover_perm)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (ChildrenOK RecutOK NoLift)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol C_probe)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys SameRetained)

variable {n K k : ℕ}

/-- The demand of row `i` that Section F.5 funds: the larger of the compression error and the
transfer demand. -/
noncomputable def demNB (st : DensePrelimState n K k) (D_tr : Fin k → ℝ) (i : Fin k) : ℝ :=
  max (st.bErr i) (D_tr i)

/-- **What the posted audit and the probe hand to Section F.5 on the awarded holdings.**
1. The passed packets of the neutral stage.
2. The posted state `st` places the pieces of the ready hand-off, and its compression error is
   the fit error.
3. The children's records and recut grants, and the last child of each layout with its held chart
   and its perfect matching.
4. The cover of the working slot around `C_0` by the layout's pieces, the recut grants and the held
   chart parked at the depot.
5. The transfer demands, which fit the anchor, with their witnesses.
6. The posted probe: the stopped matching's shortfall on the posted table with the held chart held.
7. The shortfall of the stopped matching on the awarded holdings, which exceeds the posted one by
   the packet error `2 k e_back` of the reserve.
8. The failed restoration of both layouts, in the form of the bank bound
   (`OracleDenseF5Recut.ProbeInput.Valid.no_sig_keepFails`) with the reserve `remSlots_nb`. -/
structure MultiF5Hyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ)
    (wit : Fin k → Option (SignedRecutWit k)) : Prop where
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  pass : (PayOutcome.packets r pk).Valid C_w j₀ V inp blk
  same : SamePhys r.v2 st
  st_valid : st.Valid j₀ V inp
  bErr_eq : ∀ i, st.bErr i =
    (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  children : ChildrenOK C_w j₀ V inp blk st steps
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (recut a) ∧ NoLift V inp (steps a)
  last : ∀ a, ∃ t, (steps a).getLast? = some t ∧ HeldOK K inp.j (lastHeld t) ∧
    inp.G.IsPerfectMatching (lastMatch t)
  cover : ∀ a, C0CoverP C_w j₀ V inp blk r
    (layX inp a (recut a) (parkE inp (fun _ => []) (recHeld (steps a))))
  D_nonneg : ∀ i, 0 ≤ D_tr i
  D_fit : ∀ i, KtaxF k * D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < D_tr i → ∃ w, wit i = some w ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧
    w.Y.toSet ⊆ (spareHost r.v2 w.lay).toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    SameRetained inp i w.r_other ∧
    D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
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
  keepFails : ∀ a t, (steps a).getLast? = some t →
    (∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
      listVal (V (inp.reader i)) (remNB inp hk r pk steps a)) ≤
        TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ} {wit : Fin k → Option (SignedRecutWit k)}

lemma MultiF5Hyp.ready (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit) :
    r.Valid j₀ V inp := H.pass.1

lemma MultiF5Hyp.site (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit) :
    FineSiteFact inp (.ready r) := H.pass.2.1

lemma MultiF5Hyp.regime (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit) :
    RegimeR inp r := H.pass.2.2.1

lemma MultiF5Hyp.pk_valid (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit) :
    pk.Valid V inp r := H.pass.2.2.2.1

lemma MultiF5Hyp.bErr_nonneg (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
    (i : Fin k) : 0 ≤ st.bErr i := by
  rw [H.bErr_eq i]
  have h1 := (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b_nonneg
  have h2 := (OracleDenseF5Recut.v2_sv_pos H.inp_valid H.ready.v2 i).le
  exact mul_nonneg h1 h2

lemma MultiF5Hyp.dem_nonneg (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
    (i : Fin k) : 0 ≤ demNB st D_tr i := (H.D_nonneg i).trans (le_max_right _ _)

lemma MultiF5Hyp.dem_fit (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
    (i : Fin k) :
    KtaxF k * demNB st D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  unfold demNB
  rw [mul_max_of_nonneg _ _ hKpos.le]
  exact max_le (H.same.bErr_fit' H.ready.v2 i) (H.D_fit i)

/-- The facts of the last child of layout `a`: the covers of the awarded holdings and of the
holdings of Section F.5, the held chart and the matching. -/
lemma MultiF5Hyp.lastFacts (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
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

/-- The packet error against the anchor's tax: `k q + 4 k e_back ≤ (a_j / k) (θ / 4) / 2`. -/
lemma pkt_coef (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) :
    (k : ℝ) * OracleDenseC2Prelim.qS k + 4 * ((k : ℝ) * eBack k) ≤
      a_tol TK.A_trial k inp.j / k * (θf k / 4) / 2 := by
  have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rw [ypow_def] at ha
  have hq : OracleDenseC2Prelim.qS k = ypow k 498 := by
    unfold OracleDenseC2Prelim.qS; exact OracleDenseFineNeutralPass.yp_eq_ypow k 498
  have e : eBack k = ypow k 747 := OracleDenseFineNeutralPass.yp_eq_ypow k 747
  rw [hq, e]
  have hθ : θf k = ypow k 83 := rfl
  rw [hθ]
  have h747 : ypow k 747 ≤ ypow k 498 := ypow_anti hk (by norm_num)
  have e1 : ypow k 498 = ypow k 1 * (ypow k 22 * ypow k 83 * ypow k 392) := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl, ← ypow_add' k rfl]
  have hk1 : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have h392 : ypow k 392 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp22 := ypow_pos hk 22
  have hp83 := ypow_pos hk 83
  have hp392 := (ypow_pos hk 392).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) * ypow k 498 = 1 / 1000 * (ypow k 22 * ypow k 83 * ypow k 392) := by
    rw [e1, ← hk1]; ring
  have h2 : (k : ℝ) * ypow k 747 ≤ (k : ℝ) * ypow k 498 := mul_le_mul_of_nonneg_left h747 hk0
  have h3 : ypow k 22 * (ypow k 83 / 4) / 2 ≤ a_tol TK.A_trial k inp.j / k * (ypow k 83 / 4) / 2 := by
    have := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ ypow k 83 / 4 by positivity)
    linarith
  have hxy := mul_pos hp22 hp83
  nlinarith [mul_le_mul_of_nonneg_left h392 hxy.le]

/-- The interchange error of the source hosts against the source reserve. -/
lemma swap_coef (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) {c cR' : ℝ}
    (hc : cR' ≤ 2 * c) (hcR : 0 ≤ cR') :
    4 * (5 * r.v2.P.e0 r.v2.lay.S.kind * cR') ≤
      a_tol TK.A_trial k inp.j / k * (θf k / 4 * c) := by
  have he := OracleDenseSmallEPayExits.e0_le hr.v2 hk
  have he0 := StockParams.e0_nonneg r.v2.P r.v2.lay.S.kind
  have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rw [ypow_def] at ha
  have hθ : θf k = ypow k 83 := rfl
  have e : ypow k 498 = ypow k 22 * ypow k 83 * ypow k 393 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  have h393 : ypow k 393 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp22 := ypow_pos hk 22
  have hp83 := ypow_pos hk 83
  have hp393 := (ypow_pos hk 393).le
  have hc0 : 0 ≤ c := by linarith
  rw [hθ]
  have h1 : 20 * r.v2.P.e0 r.v2.lay.S.kind * cR' ≤ 40 * ypow k 498 * c := by nlinarith
  have h2 : 40 * ypow k 498 ≤ ypow k 22 * (ypow k 83 / 4) := by
    rw [e]; nlinarith [mul_pos hp22 hp83]
  have h3 : ypow k 22 * (ypow k 83 / 4) * c ≤
      a_tol TK.A_trial k inp.j / k * (ypow k 83 / 4) * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hc0
  nlinarith

/-- The reserve of an optional slot `some S` is `S`. -/
lemma optSet_some (S : CakeSlot) : optSet (some S) = S.toSet := by
  unfold optSet; exact TK.slotListSet_singleton S

/-- The packet error of layout `a`: the untaken packets at the depot and the posted packet error
`2 k e_back` of the reserve, at most `k q + 4 k e_back` of the remainder. -/
lemma pkt_le (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit) (a : Fin 2)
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

/-- **The data of Part 2 meet the hypotheses of `OracleDenseAuditF5`**, once the recorded effective
values of the held charts are exact. -/
theorem mkF5NB_hyp (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
    (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst))
    {sR sS : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev))) :
    F5Hyp V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨t, ht, -, hcovR, hheldR, hMR, hEt, hMt⟩ := H.lastFacts dst
  obtain ⟨u, hu, -, hcovS, hheldS, hMS, hEu, hMu⟩ := H.lastFacts dst.rev
  set dem := demNB st D_tr with hdem_def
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKpos, H.dem_nonneg, ?_, ?_,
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
    have hp := pkt_le H dst a
    rw [hMt] at hp
    have := OracleDenseF5ProbeBridge.short_ret_arith4 (b := st.bErr a) (D := D_tr a)
      (dem := dem a) hα h2 hev hc' (le_max_left _ _) (le_max_right _ _) (H.dem_nonneg a) hp hq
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
    have hp := pkt_le H dst.rev a
    have hbase := OracleDenseF5ProbeBridge.short_src_arith4 (b := st.bErr a) (D := D_tr a)
      (dem := dem a) (τ := lastTol K k inp.j u + xiTol k) hα h2 hev hc' (le_max_left _ _)
      (le_max_right _ _) (H.dem_nonneg a) hp hq (θf_pos hk).le hKt
    have hcR0 : 0 ≤ inp.mval V a r.v2.lay.S.C0.toSet := mval_nonneg a _
    have hcRe : cR r a = inp.mval V a r.v2.lay.S.C0.toSet := cR_eq hinp hr a
    have hsw' := swap_coef hinp hr hk (hcb a) (OracleDenseFineNeutralPay.cR_nonneg' hinp hr a)
    rw [hcRe] at hsw'
    have hθ0 : 0 ≤ θf k := (θf_pos hk).le
    have hKd : 0 ≤ KtaxF k * dem a := mul_nonneg hKpos.le (H.dem_nonneg a)
    have h3 : a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) ≤
        a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) +
          a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) := by
      have := mul_nonneg hα (mul_nonneg (by linarith : 0 ≤ θf k / 4) hKd)
      linarith
    nlinarith
  · intro a; exact hremv a
  · -- every demand fits the threshold `F / (100 k)`
    intro a
    have h := H.dem_fit a
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (hFW a) (by positivity) (by linarith)
    exact h.trans this
  · -- and the anchor host
    intro a
    have h := H.dem_fit a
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

end Hyp

/-! ## Part 3: The stage, its exits and its guarantee

The runner reads both held charts and the remainder, and runs Section F.5 of `OracleDenseAuditF5` on
the data of Part 2 without a payment plan (`runMultiReserveF5`). After close shares it reads the
anchor `R` and decides (`smallEStageNB`).

* A held chart that keeps more than `N^{-600}` of some row's account is impossible: the shares
  agree, so every row keeps half of this share, which is the bank bound of the retained layout with
  small demands, and the restoration of this layout failed (`sig_false`).
* If every row values `R` below `N^{-83} c_i`, no demand is funded, and the data of the unfunded
  exit of `OracleDenseFineNeutralPass` are valid (`unfIn_valid`): the held chart is small, the
  account is at most `(3/2) c_i`, and the posted probe of the layout bounds the matching's
  shortfall.
* Otherwise some row's anchor is worth at least `N^{-83} c_i`, and a funded exit pays (`FundedExit`,
  given).

Small crops cannot occur either: they give the bank bound of the source layout with small demands
(`smallCrops_false`). -/

section Runner

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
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

/-- **The funded exit**: it receives the data of Section F.5, the retained account after close
shares, the anchor `R` and the rows' readings of `R`. -/
structure FundedExit (n K k : ℕ) where
  run : F5Data k → EnclosedAccount k → CakeSlot → (Fin k → ℝ) → RWTree n (EnclosedLevelOutcome k)

/-- The tolerance of the probe on layout `a`: the last child's tolerance and the probe's slack. -/
noncomputable def tolNB (K k j : ℕ) (steps : List (ChildStep n K k)) : ℝ :=
  match steps.getLast? with
  | some t => lastTol K k j t + xiTol k
  | none => 0

variable (inp : EnclosedLevelInput n K k) in
/-- **The data of the unfunded exit**: layout `dst` with its recut grants, its held chart parked at
the depot and its stopped matching, the probe's tolerance, the compression error and the transfer
demand, and the rows' accounts `U`. -/
noncomputable def unfIn (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ) (dst : Fin 2) (U : Fin k → ℝ) :
    UnfundedIn n K k :=
  ⟨layX inp dst (recut dst) (parkE inp (fun _ => []) (recHeld (steps dst))), fun _ => [],
    recHeld (steps dst), recMatch inp.M₀ (steps dst), fun _ => tolNB K k inp.j (steps dst),
    st.bErr, D_tr, demNB st D_tr, U⟩

open Classical in
variable (inp : EnclosedLevelInput n K k) in
/-- **The stage after close shares**: rule out a significant held chart, take the unfunded exit
when every row values the anchor below `N^{-83} c_i`, and the funded exit otherwise. -/
noncomputable def smallEStageNB (r : FinePrelimReady n K k) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (dst : Fin 2) (d : F5Data k) (cV : Fin k → ℝ) (acct : EnclosedAccount k)
    (R : CakeSlot) (RV : Fin k → ℝ) (fx : FundedExit n K k) : RWTree n (PassOut n K k) :=
  if ∃ i, ypow k 600 * (d.sRec i + cV i + RV i) < d.sRec i then
    .pure (.done (.discrepancy inp.W_slot inp.r_ref inp.r_ref))
  else if ∀ a, RV a < ypow k 83 * cR r a then
    .pure (.unfunded (unfIn inp st steps recut D_tr dst fun a => d.sRec a + cV a + RV a))
  else (fx.run d acct R RV).map PassOut.done

open Classical in
variable (inp : EnclosedLevelInput n K k) in
/-- **Section F.5 on the awarded holdings with the reserve of the passed packets.** Read both
held charts and the remainder, run Section F.5 of `OracleDenseAuditF5` on the data of Part 2, and
after close shares read the anchor and decide. -/
noncomputable def runMultiReserveF5 (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (dst : Fin 2) (fx : FundedExit n K k) : RWTree n (PassOut n K k) :=
  if hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst) then
    (readRestore inp ((recHeld (steps dst)).map TK.WeightedSlot.slot) (some pk.rem)
        (fun _ => [])).bind fun oR =>
    (readRestore inp ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (some pk.rem)
        (fun _ => [])).bind fun oS =>
      (runF5SettleOrDivide inp (mkF5NB inp hk r pk dst steps recut hP
          (obsEV inp (recHeld (steps dst)) oR) (obsEV inp (recHeld (steps dst.rev)) oS)
          (demNB st D_tr)) (fun _ => none)).bind fun o =>
        match o with
        | .done out => .pure (.done out)
        | .smallCrops _ _ _ => .pure (.done (.discrepancy inp.W_slot inp.r_ref inp.r_ref))
        | .sharesClose acct _ _ R =>
            (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
              smallEStageNB inp r st steps recut D_tr dst
                (mkF5NB inp hk r pk dst steps recut hP (obsEV inp (recHeld (steps dst)) oR)
                  (obsEV inp (recHeld (steps dst.rev)) oS) (demNB st D_tr))
                (fun a => oR.fC (inp.reader a)) acct R (fun a => fR (inp.reader a)) fx
  else .pure (.done (.discrepancy inp.W_slot inp.r_ref inp.r_ref))

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ} {wit : Fin k → Option (SignedRecutWit k)}

/-- **What we ask of the funded exit**: on the data of Section F.5 with its hypotheses, after close
shares on a held chart of at most `N^{-600}` of every account and with some row valuing the anchor
at least at `N^{-83} c_i`, it returns an outcome with the guarantee of the audit within `(4/64)` of
the level budget. -/
def FundedExit.Valid (C_w : ℝ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ) (dst : Fin 2)
    (fx : FundedExit n K k) : Prop :=
  ∀ hP sR sS (acct : EnclosedAccount k) held C (R : CakeSlot) (RV : Fin k → ℝ),
    F5Hyp V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)) →
    F5Outcome.Sem C_w V inp (.sharesClose acct held C R) →
    F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr))
      (.sharesClose acct held C R) →
    (∀ a, RV a = inp.mval V a R.toSet) →
    (∀ i, TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) ≤
      ypow k 600 * acct.effVal V inp i) →
    (∃ a, ypow k 83 * cR r a ≤ RV a) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (fx.run (mkF5NB inp hk r pk dst steps recut hP sR sS
        (demNB st D_tr)) acct R RV)

/-- **The fragmentation of the stage's returned outcomes** (`OracleDenseF5Recut.F5FragOK` on the
awarded holdings). -/
def NBFragOK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (dst : Fin 2) : Prop :=
  ∀ hP (sR sS : Fin k → ℝ) out,
    F5DoneShape inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)) out →
    out.Sem C_w V inp → OracleDenseBlockPrelim.DenseOutFrag2 K inp.j inp.G inp.reader blk out

/-- `N^{-2000}` against the probe's demands: `2 (4 N^{-166}) / K_tax ≤ N^{-100}`. -/
lemma dem_coef (hk : 1 ≤ k) : 2 * (4 * ypow k 166) / KtaxF k ≤ ypow k 100 := by
  have h := OracleDenseF5Recut.small_coef hk
  have h2 : 0 ≤ (k : ℝ) * ypow k 498 * (4 * ypow k 166) := by
    have := ypow_pos hk 498; have := ypow_pos hk 166; positivity
  linarith

/-- **Small crops cannot follow failed restorations.** -/
theorem smallCrops_false (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
    (dst : Fin 2) {hP} {sR sS : Fin k → ℝ} {acct : EnclosedAccount k}
    {held crops : List (TK.WeightedSlot (Fin k))}
    (hx : F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr))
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
  refine H.keepFails dst.rev u hu (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · obtain ⟨-, hci, -⟩ := hf i
    have hci' : inp.mval V i pk.rem.toSet * Δ ≤ 2 * dStar k *
        TK.wslotEffVal (V (inp.reader i)) (lastHeld u) := by
      have : (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)).srcE = lastHeld u := hEu
      rw [this] at hci
      have e : inp.mval V i (optSet (some pk.rem)) = inp.mval V i pk.rem.toSet := by
        rw [optSet_some]
      have : inp.mval V i (optSet (mkF5NB inp hk r pk dst steps recut hP sR sS
          (demNB st D_tr)).srcC) = inp.mval V i pk.rem.toSet := e
      rw [this] at hci
      linarith
    have hrem := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps dst.rev))).2.2.2 i)
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk i
    have hcb' : cR r i ≤ 2 * (V (inp.reader i)).val pk.rem.toSet := hcb
    have hle : listVal (V (inp.reader i)) (remNB inp hk r pk steps dst.rev) ≤
        2 * (V (inp.reader i)).val pk.rem.toSet := by unfold remNB; linarith [hrem.2.2]
    exact OracleDenseG3F5Bridge.bank_smallCrops hheldS hk (V (inp.reader i)) hpw
      ((V (inp.reader i)).val_nonneg _) hle hci' hΔ
  · have := (hf i).1
    have e : (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)).srcE = lastHeld u := hEu
    rwa [e] at this
  · obtain ⟨hspos, -, hdi⟩ := hf i
    have e : (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)).srcE = lastHeld u := hEu
    rw [e] at hspos hdi
    have hdem0 := H.dem_nonneg i
    have hds := OracleDenseF5Recut.dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have := OracleDenseF5Recut.small_arith (p := 0) (q := 0) (c := 0) hspos.le hKpos
      (le_max_left (st.bErr i) (D_tr i)) (le_max_right (st.bErr i) (D_tr i)) (by simp) le_rfl
      (by have := ypow_pos hk 166; nlinarith) hds (by simpa using dem_coef hk)
    linarith

/-- **A significant held chart after close shares cannot follow failed restorations.** -/
theorem sig_false (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
    (dst : Fin 2) {hP} {sR sS : Fin k → ℝ} {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {R : CakeSlot}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr))
      (.sharesClose acct held C R))
    (hsig : ∃ i, ypow k 600 * acct.effVal V inp i < sR i) : False := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr) with hd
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
  refine H.keepFails dst t ht (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · -- the bank bound, with half the significance
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hrem0 := (V (inp.reader a)).val_nonneg pk.rem.toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ (recHeld (steps dst)) = _; rw [hEt]
    have hP84 := OracleDenseG3F5Bridge.held_effVal_ge hheldR (V (inp.reader a)) hpw
    rw [← hevE] at hP84
    have h996 : ypow k 996 ≤ ypow k 600 / 2 := by
      have e : ypow k 996 = ypow k 600 * ypow k 396 := ypow_add' k (by norm_num)
      have h1 : ypow k 396 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    have hsh := hshr a
    rw [hUeq] at hsh
    have hm0 : 0 ≤ 2 * inp.mval V a pk.rem.toSet := mul_nonneg (by norm_num) (mval_nonneg a _)
    have hsh2 : ypow k 600 / 2 * (ev a + 2 * inp.mval V a pk.rem.toSet +
        inp.mval V a (d.anchor xR).toSet) ≤ 2 * ev a := by
      nlinarith [mul_nonneg hp600.le (hev0 a), mul_nonneg hp600.le hR0]
    have hb := OracleDenseSmallEPay.bank_of_share hk h996 (hev0 a) hm0 hR0 hP84 hsh2
    have hrem := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps dst))).2.2.2 a)
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
    have h2000 := (ypow_pos hk 2000).le
    have hle : listVal (V (inp.reader a)) (remNB inp hk r pk steps dst) ≤
        2 * inp.mval V a pk.rem.toSet := by unfold remNB; linarith [hrem.2.2]
    rw [← hevE]
    have : ypow k 2000 * (inp.mval V a (TK.wslotSet (lastHeld t)) +
        listVal (V (inp.reader a)) (remNB inp hk r pk steps dst)) ≤
        ypow k 2000 * ((V (inp.reader a)).val (TK.wslotSet (lastHeld t)) +
          2 * inp.mval V a pk.rem.toSet) :=
      mul_le_mul_of_nonneg_left (by unfold EnclosedLevelInput.mval at hle ⊢; linarith) h2000
    linarith
  · have := hevpos a
    show 0 < TK.wslotEffVal _ (lastHeld t)
    rw [← hEt]; exact this
  · -- the demands are below `N^{-100}` of the chart
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hrem0 := (V (inp.reader a)).val_nonneg pk.rem.toSet
    have hKR : KtaxF k * demNB st D_tr a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have hdem0 := H.dem_nonneg a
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
    have hdemR : demNB st D_tr a ≤ ypow k 1245 * inp.mval V a (d.anchor xR).toSet := by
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
    have hdem : demNB st D_tr a ≤ (ypow k 100 * ypow k 545) * (2 * ev a) := by
      rw [e] at hdemR
      have := mul_le_mul_of_nonneg_left hRU hq
      nlinarith
    have hb := le_max_left (st.bErr a) (D_tr a)
    have hD := le_max_right (st.bErr a) (D_tr a)
    have h2 : st.bErr a + D_tr a ≤ 2 * demNB st D_tr a := by unfold demNB; linarith
    have h4 : 4 * ev a * (ypow k 100 * ypow k 545) ≤ ypow k 100 * ev a := by
      have := hev0 a
      nlinarith [mul_le_mul_of_nonneg_left h545 (mul_nonneg hp100.le this)]
    nlinarith

/-- The parked held chart counts its slots at the depot alone. -/
lemma sum_parkE_length (E : List (TK.WeightedSlot (Fin k))) :
    ∑ l, (parkE inp (fun _ => []) E l).length = E.length := by
  classical
  unfold parkE
  simp only [List.nil_append]
  rw [Finset.sum_congr rfl fun l _ => (show (if depot₀ inp = l then E.map TK.WeightedSlot.slot
    else []).length = if depot₀ inp = l then E.length else 0 by split_ifs <;> simp)]
  simp

/-- **The data of the unfunded exit are valid** once the held chart is at most `N^{-600}` of every
account, every account is the held chart, the remainder and the anchor, the anchor funds every
demand, and every row values the anchor below `N^{-83} c_i`. -/
theorem unfIn_valid (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit)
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
      have hRV : 0 ≤ RV a := le_trans (mul_nonneg (KtaxF_pos hk).le (H.dem_nonneg a)) (hRdem a)
      linarith
    have h1 : U a ≤ ypow k 600 * U a + cR r a + ypow k 83 * cR r a := by linarith
    have h2 : ypow k 600 * U a ≤ 1 / 1000 * U a := mul_le_mul_of_nonneg_right h600 hU0
    have h3 : ypow k 83 * cR r a ≤ 1 / 1000 * cR r a := mul_le_mul_of_nonneg_right h83 hc
    linarith

end Runner

/-! ### The guarantee of the stage -/

section Spec

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  SignedRecutWit F5DoneShape F5Extra C_w_f5_recut)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore readRestore_spec obsEV obsEV_eq
  restoreReadCost)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {D_tr : Fin k → ℝ}
  {wit : Fin k → Option (SignedRecutWit k)}

/-- **Section F.5 on the awarded holdings returns what the branch of passed packets needs.** For
`C_w ≥ C_w_f5_recut`, with the hand-over of the posted audit and the probe (`MultiF5Hyp`), a valid
funded exit, and the fragmentation of the stage's returned outcomes, `runMultiReserveF5` returns,
within `(16/64)` of the level budget, a verified outcome with the guarantee of the audit, or valid
data of the unfunded exit (`PassOut.Valid`). -/
theorem runMultiReserveF5_spec (hCw : C_w_f5_recut ≤ C_w)
    (H : MultiF5Hyp C_w j₀ V inp blk hk r pk st steps recut D_tr wit) (dst : Fin 2)
    {fx : FundedExit n K k} (hfx : fx.Valid C_w V inp blk hk r pk st steps recut D_tr dst)
    (hfrag : NBFragOK C_w V inp blk hk r pk st steps recut D_tr dst) :
    SpecDep V (fun o q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      o.Valid C_w j₀ V inp blk r pk) (runMultiReserveF5 inp hk r pk st steps recut D_tr dst fx) := by
  classical
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  have hCw0 : 0 ≤ C_w := le_trans OracleDenseF5Recut.C_w_f5_recut_pos.le hCw
  have hP := OracleDenseF5Recut.shellByPos_part hr.v2 hk dst
  unfold runMultiReserveF5
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  obtain ⟨t, ht, -, -, hheldR, -, hEt, -⟩ := H.lastFacts dst
  obtain ⟨u, hu, -, -, -, -, hEu, -⟩ := H.lastFacts dst.rev
  have hH₁ : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [hEt]
    exact OracleDenseF5Recut.lastHeld_length_le (H.children.Elen dst t (List.mem_of_getLast? ht))
  have hH₂ : (recHeld (steps dst.rev)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [hEu]
    exact OracleDenseF5Recut.lastHeld_length_le
      (H.children.Elen dst.rev u (List.mem_of_getLast? hu))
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
  have hcV : ∀ a, oR.fC (inp.reader a) = inp.mval V a pk.rem.toSet := by
    intro a; rw [hoR.2.1 a, optSet_some]
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr) with hd_def
  have hF : F5Hyp V inp d := mkF5NB_hyp H dst hP hsR hsS
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  have hboth := OracleDenseNarrowPay.spec_and
    (runF5SettleOrDivide_spec' C_w hCw0 hF hinp hdense hplan)
    (OracleDenseF5Recut.runF5_extra_spec hF hinp)
  refine (SpecDep.of_spec hboth).bind fun o m₃ ⟨⟨hosem, hoext⟩, hm₃⟩ => ?_
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have := OracleDenseF5Recut.f5Recut_cost_le hCw hinp hdense (by simpa using hH₁)
      (by simpa using hH₂) hm₁ hm₂ hm₃ h4 h5
    linarith
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hfrag hP sR sS out hoext hosem, fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (by simp) (by simp) acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false H dst hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hU : ∀ i, acct.effVal V inp i =
          d.sRec i + oR.fC (inp.reader i) + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hcV i]
        show _ + inp.mval V i (optSet (some pk.rem)) + _ = _
        rw [optSet_some]
      unfold smallEStageNB
      split_ifs with hsig hunf
      · -- a significant held chart cannot occur
        exfalso
        obtain ⟨i, hi⟩ := hsig
        exact sig_false H dst hsR hosem hext ⟨i, by rw [hU i]; exact hi⟩
      · -- no demand is funded: the unfunded exit
        push Not at hsig
        refine .pure ⟨?_, ?_⟩
        · have := hcost m₄ 0 hm₄ (by simp; positivity)
          simpa using this
        · refine unfIn_valid H dst (RV := fun a => fR (inp.reader a)) (fun i => ?_) (fun i => ?_)
            (fun i => ?_) hunf
          · exact le_trans (le_of_eq (hF.sRec i).symm) (hsig i)
          · show d.sRec i + oR.fC (inp.reader i) + fR (inp.reader i) = _
            rw [hF.sRec i, hcV i]
            rfl
          · show KtaxF k * demNB st D_tr i ≤ fR (inp.reader i)
            rw [hfR i]
            exact hRdem i
      · -- a funded demand: the funded exit
        push Not at hsig hunf
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) ≤
            ypow k 600 * acct.effVal V inp i := by
          intro i
          have := hsig i
          rw [hF.sRec i] at this
          rw [hU i, hF.sRec i]
          exact this
        refine SpecDep.map (hfx hP sR sS acct held C R (fun a => fR (inp.reader a)) hF hosem hext
          hfR hsmall hunf) fun out m₅ ⟨h5, hpost⟩ => ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

end Spec

end LeanCubic.UpperBound.OracleDenseFineNeutralRest
